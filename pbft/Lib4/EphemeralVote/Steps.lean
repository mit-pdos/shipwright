import Lib4.EphemeralVote.Invar
import Framework.Link.ParamsProof

open Runtime (NodeID Time Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace EphemeralRemoveNetwork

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
          (· ∈ EphemeralVoteImplementation.voterIDs voters)).card :=
  countGenMem size _

theorem checkCertificateVoterIDsIff (size : NodeID)
    (voters : List (NodeID × Signature)) :
    EphemeralVoteImplementation.checkCertificateVoterIDs size voters = true ↔
      ∀ i : Nat, i < voters.length → voters[i]!.1 < size := by
  induction voters with
  | nil => simp [EphemeralVoteImplementation.checkCertificateVoterIDs]
  | cons v vs ih =>
    rw [EphemeralVoteImplementation.checkCertificateVoterIDs]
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

section VerifyBelowSize
open EphemeralVoteImplementation

theorem processNewVoteHelper_verify_lt {LazySig : Type}
    (chk : EphemeralVoteAPI.CheckViewProofQ) (codec : Codec.Bytes Message)
    (node : Node LazySig) (v v' : Verifier) (hash : Runtime.Hasher)
    (evt : Runtime.Event)
    (hv : ∀ s d sig, s < node.params.size → v s d sig = v' s d sig) :
    processNewVoteHelper chk codec node v hash evt =
      processNewVoteHelper chk codec node v' hash evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | _ | _)
    · simp only [processNewVoteHelper, hm]
    · simp only [processNewVoteHelper, hm]
    · by_cases hs : src < node.params.size
      · simp only [processNewVoteHelper, hm, hv src data esigs[0]! hs]
      · have hs' : src ≥ node.params.size := Nat.le_of_not_lt hs
        simp only [processNewVoteHelper, hm, hs', ↓reduceIte, ite_self]
    · simp only [processNewVoteHelper, hm]
    · simp only [processNewVoteHelper, hm]

theorem processNewVoteHelper2_verify_lt {LazySig : Type}
    (unseal_ : PreprepareAPI.UnsealQ) (codec : Codec.Bytes Message)
    (node : Node LazySig) (v v' : Verifier) (evt : Runtime.Event)
    (hv : ∀ s d sig, s < node.params.size → v s d sig = v' s d sig) :
    processNewVoteHelper2 unseal_ codec node v evt =
      processNewVoteHelper2 unseal_ codec node v' evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | _ | _)
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm]
    · by_cases hs : src < node.params.size
      · simp only [processNewVoteHelper2, hm, hv src data esigs[0]! hs]
      · have hs' : src ≥ node.params.size := Nat.le_of_not_lt hs
        simp only [processNewVoteHelper2, hm, hs', ↓reduceIte, ite_self]
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm]

theorem verifyCertificate_verify_lt (codec : Codec.Bytes Message)
    (v v' : Verifier) (hash : Runtime.Hasher) (size : NodeID)
    (cert : Certificate)
    (hv : ∀ s d sig, s < size → v s d sig = v' s d sig) :
    verifyCertificate codec v hash size cert =
      verifyCertificate codec v' hash size cert := by
  by_cases hc : checkCertificateVoterIDs size cert.voters = true
  · have hlt := (checkCertificateVoterIDsIff size cert.voters).1 hc
    have : asyncVerifyCertificateSigs codec v hash cert =
        asyncVerifyCertificateSigs codec v' hash cert := by
      simp only [asyncVerifyCertificateSigs]
      congr 1; funext i
      have := hlt i i.2
      rw [getElem!_pos cert.voters i.1 i.2] at this
      exact hv _ _ _ this
    simp only [verifyCertificate, this]
  · simp only [Bool.not_eq_true] at hc
    simp only [verifyCertificate, hc, Bool.not_false, ↓reduceIte, ite_self]

theorem interfaceHelper_nodeVerify {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (node : Node LazySignature) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (sign : Runtime.Signer LazySignature)
    (evt : Runtime.Event) (hn : node.params.size ≤ honest.length) :
    interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.nodeVerify crypto honest signed, hash := crypto.hash },
          evt := evt } =
      interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed, hash := crypto.hash },
          evt := evt } := by
  have hv : ∀ s d sig, s < node.params.size →
      EnumeratedNetwork.nodeVerify crypto honest signed s d sig =
        EnumeratedNetwork.verify crypto honest signed s d sig :=
    fun s d sig hs => by
      rw [EnumeratedNetwork.nodeVerify_of_lt crypto honest signed
        (Nat.lt_of_lt_of_le hs hn)]
  have hc : checkCertificate codec node
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto honest signed, hash := crypto.hash },
        evt := evt } =
      checkCertificate codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed, hash := crypto.hash },
          evt := evt } := by
    funext cert
    simp only [checkCertificate, checkCertificateHelper,
      verifyCertificate_verify_lt codec _ _ _ _ _ hv]
  simp only [interfaceHelper, hc, checkEnterView, checkSendableMessage,
    processNewVote, processNewVoteHelper_verify_lt _ codec node _ _ _ _ hv,
    processNewVoteHelper2_verify_lt _ codec node _ _ _ hv]
  rfl

end VerifyBelowSize

abbrev SNode := EphemeralVoteImplementation.Node LazySignature

theorem stepsHandleActive {Env : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (hr : rt.ctx.retire () = false) :
    EphemeralVoteImplementation.handleHelper codec node rt =
      EphemeralVoteImplementation.handleActive codec node rt := by
  simp [EphemeralVoteImplementation.handleHelper, hr]

theorem stepsNextStateLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      let evt := EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
            EphemeralVoteAPI.Context Nonce)
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let procs := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                                                                               st.sched.signed time
      let input : Runtime.Input Buffer EphemeralVoteAPI.Context LazySignature :=
        { sys := procs, env := ∅, ctx := ctx, evt := evt }
      let r := handle st.nodes[dest]!.get! input
      { st with
        sched := EnumeratedNetwork.schedTransmit crypto
            addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest,
        nodes := st.nodes.set dest (some r.1) } := by
  rw [EnumeratedNetwork.nextState]
  split
  · contradiction
  simp only [Option.get_eq_get!]

theorem stepsAtNodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : EnumeratedNetwork.State SNode) (node : SNode) (time : Time) (env : Buffer)
    (ctx : EphemeralVoteAPI.Context) (evt : Runtime.Event)
    (hdir : node.params.dir.dir = (crypto.directory addr))
    (hsz : node.params.size = st.nodes.length) :
    Runtime.Input.atNodes node.params.dir
      ({ sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
           st.sched.signed time,
         env := env, ctx := ctx, evt := evt } :
        Runtime.Input Buffer EphemeralVoteAPI.Context LazySignature) =
      { sys := EnumeratedNetwork.nodeProcedures crypto node.params.dir
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed time,
        env := env, ctx := ctx, evt := evt } := by
  simp only [Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto _ _ _ _ hdir.symm (by
    rw [show node.params.dir.size = st.nodes.length from hsz]
    simp [EnumeratedNetwork.honestNodes])]

theorem stepsSchedTransmitPending {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (buf : Buffer) (src : Nat) :
    sched.pendingm ⊆ (EnumeratedNetwork.schedTransmit crypto addr sched buf src).pendingm := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> simp

theorem stepsNextStateCases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    let st' := EnumeratedNetwork.nextState crypto addr handle st tr
    (st' = st ∨ st' = { st with sched := EnumeratedNetwork.schedHandle st.sched tr } ∨
      st' = { st with sched := { st.sched with stable := true } } ∨
      st' = { st with sched := { st.sched with time := st.sched.time + 1 } } ∨
      ∃ dest ctx l, tr = .local_ dest ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
        st' = EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l)) := by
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
  · simp only [st', EnumeratedNetwork.nextState, hok, not_false_eq_true, ↓reduceDIte]
    split
    · right; left; rfl
    · right; left; rfl
    · left; rfl

theorem stepsNodesLength {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes.length = st.nodes.length := by
  rcases stepsNextStateCases crypto (addr := addr) handle st
      tr with h | h | h | h | ⟨dest, ctx, l, rfl, hok, h⟩
  all_goals rw [h]
  rw [stepsNextStateLocal crypto (addr := addr) handle st dest ctx l hok]
  simp

theorem stepsPendingRemoved {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent) (h1 : e ∈ st.sched.pendingm)
    (h2 : e ∉ (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm) :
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message) (proof : Option ViewProof)
    (val : Runtime.Message)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data proof))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1) (hvp : node.vproof.isSome = true)
    (hdata : codec.dec data = some (.rawDigest val))
    (hok : rt.sys.verify src data esigs[0]! () = true)
    (hnc : node.cert.isSome = false) :
    let vlist := if hd : data ∈ node.voters then node.voters.get data hd else []
    (EphemeralVoteImplementation.handleHelper codec node rt).1.voters =
      node.voters.insert data (vlist ++ [(src, esigs[0]!)]) ∧
    (EphemeralVoteImplementation.handleHelper codec node rt).1.votes =
      node.votes.insert src (data, esigs[0]!) := by
  rw [stepsHandleActive codec node rt hr]
  intro vlist
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt hok
  subst hevt
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  simp only [EphemeralVoteImplementation.handleActive, hdec, hnv, hsz', hlen,
    hvp, hdata, hok, hnc, Bool.false_eq_true, ↓reduceIte]
  have hvn : node.vproof.isNone = false := by cases h : node.vproof <;> simp_all
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hvn, Bool.false_and,
    Bool.false_eq_true, RuntimeLibrary.futureTrue, Bool.and_self,
    Bool.and_false]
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

theorem stepsInv (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h : Codec.Invertible codec) (m : EphemeralVoteImplementation.Message) :
    codec.dec (codec.enc m) = some m := by
  simpa [Codec.invertibleFor] using h m

theorem stepsVoterPartitionAt (n : Nat)
    (voters : List (NodeID × Signature)) (i : Nat) (h : i < n) :
    (voterPartition n voters)[i]! =
      decide (i ∈ EphemeralVoteImplementation.voterIDs voters) := by
  rw [getElem!_pos _ i (by simp [voterPartition]; exact h)]
  simp [voterPartition]

theorem stepsVoterIDsAppend (voters : List (NodeID × Signature))
    (src : NodeID) (sig : Signature) :
    src ∈ EphemeralVoteImplementation.voterIDs (voters ++ [(src, sig)]) := by
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
  refine ⟨voters.length, by simp, ?_⟩
  rw [getElem!_pos _ _ (by simp)]
  simp

theorem stepsSeqHonestAt {T : Type} (nodes : List (Option T)) (i : Nat)
    (h : i < nodes.length) :
    (AbstractEphemeralVote.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i
      (by simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]; exact h)]
  simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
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

theorem stepsReceivePendingVoteCore {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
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
    (h14 : st.nodes[id]!.get!.cert.isSome = false) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      let st' := EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr
      let node' := st'.nodes[dest]!.get!
      let data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[lsrc]!.get!.send.get!
      let hpart := AbstractEphemeralVote.seqHonest st.nodes
      let voters' :=
          if h : data ∈ node'.voters then node'.voters.get data h else []
      let vpart' := voterPartition st'.nodes.length voters'
      let hvpart' := Partition.and_ hpart vpart'
      let nhvpart' := Partition.compl_ hvpart' hpart
      lsrc < nhvpart'.length ∧ ¬ nhvpart'[lsrc]! = true
    | _ => False := by
  match tr, hret, h6 with
  | .local_ dest ctx (.message created lsrc msg presigs), hret, ⟨hid, hsrc, hmsg, hcr, hps⟩ =>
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
  set data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get! with hdata
  obtain ⟨proof, hdecm⟩ : ∃ proof, codec.dec evt.msg =
      some (.vote src data proof) := by
    rcases hmsgeq with h | ⟨-, h⟩
    · exact ⟨none, by rw [h]; exact stepsInv codec h1 _⟩
    · exact ⟨_, by rw [h]; exact stepsInv codec h1 _⟩
  have hdecd : codec.dec data = some (.rawDigest (EphemeralVoteAPI.valDigest
      crypto.hash st.nodes[src]!.get!.send.get!)) :=
    stepsInv codec h1 _
  have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ id ctx
      (.message evt.created src evt.msg presigs) :
        EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) := ⟨h7, h8, trivial⟩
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
  simp only [EphemeralVoteImplementation.program,
      EphemeralVoteImplementation.handle]
  have hnv : src ∉ node.votes := h13
  have hsz : src < node.params.size := by rw [hidinv.2.1]; exact h10
  have hvp : node.vproof.isSome = true := h9
  rw
    [(stepsHandleVoteAccept codec node _ evt.msg _ src data proof _ rfl hr hdecm
    hnv hsz rfl hvp hdecd ?_ h14).1]
  · rw [← hdata, Dafny.Map.get?_insert, Option.getD_some]
    have hl : (AbstractEphemeralVote.seqHonest st.nodes).length =
        (voterPartition st.nodes.length
          ((if hd : data ∈ node.voters then node.voters.get data hd else []) ++
            [(src, (EnumeratedNetwork.signMessages crypto [p] src)[0]!)])).length := by
      simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
          voterPartition]
    have hsl : src < (AbstractEphemeralVote.seqHonest st.nodes).length := by
      simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes] using h10
    obtain ⟨hlt, heq⟩ := stepsNhvpartAt _ _ hl src hsl
    refine ⟨hlt, ?_⟩
    rw [heq, stepsSeqHonestAt _ _ h10, stepsVoterPartitionAt _ _ _ h10, h11]
    simp [stepsVoterIDsAppend]
  · have henv := hsrcinv.2.2.2.2.2.1 h12
    rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ hidinv.2.2.2.2.2.2.2.2.2 hidinv.2.1]
    simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeVerify_eq_true_iff,
      EnumeratedNetwork.verify, hsm, decide_eq_true_eq]
    refine ⟨by simpa [EnumeratedNetwork.honestNodes] using h10, ⟨p.2, ?_⟩,
      fun _ => henv⟩
    simp

theorem receive_pending_vote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr
      evt ∉ pendingVotesBetween codec st'.sched.pendingm id src)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      id = dest ∧
      src = lsrc ∧

      (let st' := EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr
      let node' := st'.nodes[dest]!.get!
      let data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[lsrc]!.get!.send.get!
      let hpart := AbstractEphemeralVote.seqHonest st.nodes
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
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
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
        by rw [hrem]⟩ h7 h8 h9 h10 h11 h12 h13 h14⟩
    | _ => exact hrem.elim

theorem receive_pending_vote_alternate {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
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
    (h14 : st.nodes[id]!.get!.cert.isSome = false) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      let st' := EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr
      let node' := st'.nodes[dest]!.get!
      let data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[lsrc]!.get!.send.get!
      let hpart := AbstractEphemeralVote.seqHonest st.nodes
      let voters' :=
          if h : data ∈ node'.voters then node'.voters.get data h else []
      let vpart' := voterPartition st'.nodes.length voters'
      let hvpart' := Partition.and_ hpart vpart'
      let nhvpart' := Partition.compl_ hvpart' hpart
      lsrc < nhvpart'.length ∧ ¬ nhvpart'[lsrc]! = true
    | _ => False :=
  stepsReceivePendingVoteCore crypto (addr := addr) codec st tr evt id src h1 hret h2 h3
    hpv h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

theorem stepsMinMem (xs : Finset Nat) (h : xs.card > 0) :
    Set_.min_ xs ∈ xs ∧ ∀ y ∈ xs, Set_.min_ xs ≤ y := by
  have hM := Set_.min_spec xs
  simp only [show ¬ xs.card = 0 by omega, ↓reduceIte, Set_.boundedLess,
    decide_eq_true_eq] at hM
  exact hM

def StepsVoteShape {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : SNode) (src : NodeID) (e : EnumeratedNetwork.MessageEvent) : Prop :=
  let data := EphemeralVoteImplementation.voteData crypto.hash codec node.send.get!
  e.sigs = [data] ∧
  (e.msg = codec.enc (.vote src data none) ∨
    (node.vproof.isSome = true ∧ e.msg = codec.enc
        (.vote src data (some node.vproof.get!.1))))

theorem stepsFirstPendingVoteEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (nodes : List (Option SNode)) (dest src : NodeID)
    (h1 : src < nodes.length) (h2 : nodes[src]!.isSome = true)
    (h3 : nodes[src]!.get!.send.isSome = true)
    (h4 : (pendingVotesBetween codec pendingm dest src).card > 0)
    (h5 : ∀ e ∈ pendingVotesBetween codec pendingm dest src,
      StepsVoteShape crypto codec nodes[src]!.get! src e) :
    ∃ e, firstPendingVoteBetween crypto codec pendingm nodes dest src = some e ∧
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

theorem stepsHandleRetry {Env : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature) (r : NodeID)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.retry r))
    (hvp : node.vproof.isSome = true) (hsd : node.send.isSome = true) :
    EphemeralVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env r
        (codec.enc (.vote node.params.id (EphemeralVoteImplementation.voteData rt.sys.hash codec node.send.get!)
          (some node.vproof.get!.1)))
        [rt.sys.sign (EphemeralVoteImplementation.voteData rt.sys.hash codec node.send.get!)]) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp [EphemeralVoteImplementation.handleActive, hdec, hvp, hsd]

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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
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
    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes id src).isSome =
        true := by
  match tr, hret, h6 with
  | .local_ dest ctx (.message created lsrc msg presigs), hret, ⟨hid, hsrc, hmsg, hcr, hps⟩ =>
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
  set data := EphemeralVoteImplementation.voteData crypto.hash codec node.send.get! with hdata
  have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ src ctx
      (.message evt.created id evt.msg presigs) :
        EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :=
          ⟨h10, h11, trivial⟩
  have hst := stepsNextStateLocal (addr := addr) crypto
    ((EphemeralVoteImplementation.program).handle codec) st src ctx _ hok
  simp only [EphemeralVoteImplementation.program,
      EphemeralVoteImplementation.handle] at hst
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ hsrcinv.2.2.2.2.2.2.2.2.2
    hsrcinv.2.1] at hst
  rw [stepsHandleRetry codec node _ evt.msg _ id rfl hr
    (by rw [hmsgeq]; exact stepsInv codec h1 _) hvp h12] at hst
  simp only [st', EphemeralVoteImplementation.program]
  rw [hst]
  have hnodes' : st.nodes.set src (some node) = st.nodes :=
      stepsSetSelf _ _ h10 h11
  have hpid : node.params.id = src := hsrcinv.2.2.1
  have hidl : id < node.params.dir.size := by
    rw [show node.params.dir.size = st.nodes.length from hsrcinv.2.1]; exact h7
  simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeTransmit, hidl, ↓reduceIte,
    EnumeratedNetwork.transmit, EnumeratedNetwork.sign,
    EnumeratedNetwork.schedTransmit,
    EnumeratedNetwork.schedHandle, hstable, ↓reduceIte, hnodes', hpid, ← hdata]
  simp only [Finset.empty_union,
    EnumeratedNetwork.transmitMessages_address! crypto _ _ hsrcinv.2.2.2.2.2.2.2.2.2.symm hidl]
  have hshape : ∀ e ∈ pendingVotesBetween codec (st.sched.pendingm \
      {⟨evt.created, src, id, evt.msg, EnumeratedNetwork.presigsMessages presigs⟩} ∪
      {⟨st.sched.time, id, src,
          codec.enc (.vote src data (some node.vproof.get!.1)), [data]⟩})
      id src, StepsVoteShape crypto codec st.nodes[src]!.get! src e := by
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
      {⟨evt.created, src, id, evt.msg, EnumeratedNetwork.presigsMessages presigs⟩} ∪
      {⟨st.sched.time, id, src,
          codec.enc (.vote src data (some node.vproof.get!.1)), [data]⟩})
      id src).card > 0 := by
    apply Finset.card_pos.2
    refine ⟨⟨st.sched.time, id, src,
      codec.enc (.vote src data (some node.vproof.get!.1)), [data]⟩, ?_⟩
    simp [pendingVotesBetween, stepsInv codec h1]
  obtain ⟨e, he, -, -⟩ :=
      stepsFirstPendingVoteEq crypto codec _ st.nodes id src h10 h11 h12 hpos hshape
  rw [he]; rfl

theorem receive_pending_retry {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr
      evt ∉ pendingRetriesBetween codec st'.sched.pendingm src id)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes) :
    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes id src).isSome =
        true := by
  have h5' := h5
  simp only [pendingRetriesBetween, Finset.mem_filter] at h5' h6
  obtain ⟨hin, hes, hed, hdec, hretry⟩ := h5'
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.pendingm :=
    fun h => h6 ⟨h, hes, hed, hdec, hretry⟩
  have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr evt hin hout
  have halt :=
      stepsReceivePendingRetryCore crypto (addr := addr) codec st tr evt id src h1 hret
      h2 h3 hpv h4 h5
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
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
    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes id src).isSome =
        true :=
  stepsReceivePendingRetryCore crypto (addr := addr) codec st tr evt id src h1 hret h2 h3
    hpv h4 h5 h6 h7 h8 h10 h11 h12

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

theorem stepsFirstPendingVoteMem {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingVoteBetween crypto codec pendingm nodes dest src = some e) :
    e ∈ pendingVotesBetween codec pendingm dest src := by
  simp only [firstPendingVoteBetween] at h
  split_ifs at h <;> (cases h; assumption)

theorem stepsFirstPendingRetryMem
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingRetryBetween codec pendingm nodes dest src = some e) :
    e ∈ pendingRetriesBetween codec pendingm dest src := by
  simp only [firstPendingRetryBetween] at h
  split_ifs at h
  cases h; assumption

theorem stepsInterpLen {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) :
    (ProofBuilder.interpretNodes (interpretNode crypto) codec params st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem stepsInterpAt {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (i : Nat) (h : i < st.nodes.length) :
    (ProofBuilder.interpretNodes (interpretNode crypto) codec params st)[i]! =
      st.nodes[i]!.map (interpretNodeHelper crypto codec st i) := by
  rw [getElem!_pos _ i (by rw [stepsInterpLen]; exact h),
      getElem!_pos st.nodes i h]
  simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
  cases st.nodes[i] <;> rfl

theorem stepsCertNoneOfRecv {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (i : Nat) (h : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome = true)
    (hrecv : (ProofBuilder.interpretNodes (interpretNode crypto) codec params
      st)[i]!.get!.recv.isNone = true) :
    st.nodes[i]!.get!.cert.isSome = false := by
  rw [stepsInterpAt _ _ _ _ _ h] at hrecv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  rw [hn] at hrecv ⊢
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hrecv
  simp only [Option.get!_some]
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  simp [hc] at hrecv

theorem stepsFirstPendingRetryEq
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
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

theorem sendOf_held {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : Nat)
    (hsig : SignedEnvelopesInvar crypto codec st)
    (hid : id < st.nodes.length) (hs : st.nodes[id]!.isSome = true) :
    sendOf crypto codec st id st.nodes[id]!.get! = st.nodes[id]!.get!.send := by
  unfold sendOf
  split
  · rfl
  next hn =>
    cases hch : chooseVote crypto codec (signedBy st id) id with
    | none =>
       simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hn; rw [hn]
    | some v =>
      exfalso
      have hm := (mem_signedBy st id _).1 ((chooseVote_spec crypto codec _ id).2 v hch)
      have := (hsig _ ⟨hm.1, hid, hs⟩).1
      exact hn this

theorem unanimousSend_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (h3 : SignedEnvelopesInvar crypto codec st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    AbstractEphemeralVote.UnanimousSend ast.nodes
      (AbstractEphemeralVote.computeSend ast.nodes)
    →
    st.nodes[id]!.get!.send = AbstractEphemeralVote.computeSend ast.nodes := by
  intro ast hu
  have hso := sendOf_held crypto codec st id h3 h1 h2
  have := (AbstractEphemeralVote.unanimousSend_iff _ _).1 hu id ⟨by simp
                                                                     only [ast,
                                                                     ProofBuilder.interpretStateExtra]; rw [stepsInterpLen]; exact h1,
    by simp only [ast, ProofBuilder.interpretStateExtra]; rw
                    [stepsInterpAt _ _ _ _ _ h1]; simpa using h2⟩
  simp only [ast, ProofBuilder.interpretStateExtra] at this ⊢
  rw [stepsInterpAt _ _ _ _ _ h1] at this
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h2
  rw [hn] at this hso ⊢
  simp only [Option.get!_some] at hso
  simpa [interpretNodeHelper, hso] using this

theorem stepsMissingVoter {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : NodeID)
    (h2 : Invar crypto addr codec cparams st)
    (hsigned : SignedEnvelopesInvar crypto codec st)
    (hcq : CertQuorumInvar crypto codec st)
    (hid : id < st.nodes.length) (hids : st.nodes[id]!.isSome = true)
    (hcert : st.nodes[id]!.get!.cert.isSome = false)
    (hsend : (AbstractEphemeralVote.computeSend
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)).isSome =
        true) (huna : AbstractEphemeralVote.UnanimousSend
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)
      (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st))) :
    ∃ src, src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.send.isSome = true ∧
        src ∉ st.nodes[id]!.get!.votes := by
  obtain ⟨hnodes, -, -, hsuper⟩ := h2
  have hrecv : ¬ ((ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
      st)[id]!.get!.recv.isSome = true) := by
    rw [stepsInterpAt _ _ _ _ _ hid]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hids
    rw [hn] at hcert ⊢
    simp only [Option.get!_some] at hcert
    simp [interpretNodeHelper, hcert]
  have hidsend := unanimousSend_at crypto codec cparams st id hid hids hsigned
    (by simpa only [ProofBuilder.interpretStateExtra] using huna)
  simp only [ProofBuilder.interpretStateExtra] at hidsend
  have hur := unanimous_received crypto (addr := addr) codec cparams st id
    (EphemeralVoteImplementation.voteData crypto.hash codec
      (AbstractEphemeralVote.computeSend
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)).get!)
        ⟨hid, hids⟩
    (hnodes id ⟨hid, hids⟩) hsuper (hcq id ⟨hid, hids⟩)
    (by
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hsend
      rw [hv0, Option.get!_some,
        preimage_send _ _ _ v0 (hnodes id ⟨hid, hids⟩).2.2.2.2.2.2.2.2.1
          (by rw [hidsend, hv0])]
      rfl)
  simp only [ProofBuilder.interpretStateExtra] at hur
  obtain ⟨-, -, hleft⟩ := hur
  have hleft' := mt hleft hrecv
  generalize hS : AbstractEphemeralVote.computeSend
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st) =
      send0 at hsend huna hleft'
  generalize hV :
      (if h : EphemeralVoteImplementation.voteData crypto.hash codec send0.get! ∈ st.nodes[id]!.get!.voters then
    st.nodes[id]!.get!.voters.get (EphemeralVoteImplementation.voteData crypto.hash codec send0.get!) h else []) =
        voters at hleft'
  have hlt :
      Partition.count (Partition.and_ (AbstractEphemeralVote.seqHonest st.nodes)
      (voterPartition st.nodes.length voters)) <
      Partition.count (AbstractEphemeralVote.seqHonest st.nodes) := by
    split at hleft' <;> omega
  have hlen : (AbstractEphemeralVote.seqHonest st.nodes).length =
      (voterPartition st.nodes.length voters).length := by
    simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes, voterPartition]
  obtain ⟨hsl, hsv⟩ := stepsWitnessPartition _ _ hlen hlt
  set src := SeqUtil.find
    (Partition.compl_ (Partition.and_ (AbstractEphemeralVote.seqHonest
    st.nodes) (voterPartition st.nodes.length voters))
      (AbstractEphemeralVote.seqHonest st.nodes))
  have hsrc : src < st.nodes.length := by
    have := (Partition.compl_spec _ _).1 (Partition.and_sub _ _ hlen).1
    rw [this]
        at hsl; simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]
            using hsl
  have hhs := stepsDecomposePartition src _ _ hlen ⟨hsl, hsv⟩
  rw [stepsSeqHonestAt _ _ hsrc] at hhs
  obtain ⟨-, hat⟩ := stepsNhvpartAt _ _ hlen src
      (by simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes])
  rw [hat, stepsSeqHonestAt _ _ hsrc, stepsVoterPartitionAt _ _ _ hsrc, hhs]
      at hsv
  simp only [Bool.true_and, Bool.and_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hsv
  have hsrcsend : st.nodes[src]!.get!.send = send0 := by
    have := (AbstractEphemeralVote.unanimousSend_iff _ _).1 huna src
        ⟨by rw [stepsInterpLen]; exact hsrc, by
      rw [stepsInterpAt _ _ _ _ _ hsrc]; simpa using hhs⟩
    rw [stepsInterpAt _ _ _ _ _ hsrc] at this
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hhs
    have hso := sendOf_held crypto codec st src hsigned hsrc hhs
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
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hvids'
  obtain ⟨i, hi, hie⟩ := hvids'
  have hver := (hvinv i hi).1
  rw [hie] at hver
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
  have henv := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hsrc, by
    rw [getElem!_pos _ src (by simpa [EnumeratedNetwork.honestNodes] using hsrc)]
    simpa [EnumeratedNetwork.honestNodes, getElem!_pos st.nodes src hsrc] using hhs⟩
  have hd' := (hsigned ⟨src, data'⟩ ⟨henv, hsrc, hhs⟩).2
  simp only at hd'
  rw [hsrcsend] at hd'
  have hdm : EphemeralVoteImplementation.voteData crypto.hash codec send0.get! ∈ st.nodes[id]!.get!.voters := by
    rw [← hd']; exact hvm
  simp only [hdm, ↓reduceDIte] at hV
  rw [Dafny.Map.get_eq_get!, ← hd'] at hV
  rw [← hV] at hsv
  exact hsv hvids

theorem stepsHonestDeadlinePositive {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id src : NodeID)
    (h2 : Invar crypto addr codec cparams st) (hpv : PendingVotesInvar crypto codec st)
    (hlive : AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm)
    (hspi : SendProofInvar st.nodes)
    (hid : id < st.nodes.length) (hids : st.nodes[id]!.isSome = true)
    (hsrc : src < st.nodes.length) (hsrcs : st.nodes[src]!.isSome = true)
    (hsend : st.nodes[src]!.get!.send.isSome = true)
    (hnv : src ∉ st.nodes[id]!.get!.votes)
    (hnc : st.nodes[id]!.get!.cert.isSome = false) :
    honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm st.nodes
      id src ≠ 0 := by
  have hpmi : PendingMessagesInvar codec st := h2.2.2.1
  have hvp := hspi src ⟨hsrc, hsrcs⟩ hsend
  have hl := hlive src id ⟨hsrc, hsrcs, hid, hids, hsend, hvp⟩
  simp only [honestDeadlineBetween, hnv, hnc, Bool.false_eq_true, or_self,
    and_false, ↓reduceIte]
  split_ifs with hA hB
  · simp
  · simp
  · exfalso
    rcases hl with hl | hl | hl | hl
    · obtain ⟨e, he, -⟩ :=
        stepsFirstPendingVoteEq crypto codec _ st.nodes id src hsrc hsrcs hsend hl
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
    · exact hnv hl
    · rw [hnc] at hl; exact Bool.false_ne_true hl

theorem honest_deadline_nonzero {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (src : NodeID) (dest : NodeID)
    (h1 : AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm)
    (h2 : Invar crypto addr codec cparams st) (h3 : src < st.nodes.length)
    (h4 : dest < st.nodes.length) :
    let htime := honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm
      st.nodes dest src
    htime ≠ 0
    →
    st.sched.time ≤ htime ∧
    htime ≤ st.sched.time + st.sched.delay + st.sched.delay + 2 := by
  intro htime hne
  have hpmi : PendingMessagesInvar codec st := h2.2.2.1
  simp only [htime, honestDeadlineBetween] at hne ⊢
  split_ifs at hne ⊢ with hA hB hC
  · exact absurd rfl hne
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hB
    have hm := stepsFirstPendingVoteMem crypto codec _ _ _ _ e he
    simp only [pendingVotesBetween, Finset.mem_filter] at hm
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

theorem interpretDeadline_bounded {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (interpretDeadline crypto codec cparams st).isSome = true) :
    st.sched.time ≤ (interpretDeadline crypto codec cparams st).get! ∧
    (interpretDeadline crypto codec cparams st).get! ≤
      st.sched.time + st.sched.delay + st.sched.delay + 2 := by
  simp only [interpretDeadline] at h3 ⊢
  split_ifs at h3 ⊢ with hA hB hC
  all_goals try (simp at h3; done)
  obtain ⟨⟨hlive, hsig, hpv⟩, hsend, huna⟩ := hC
  simp only [AbstractEphemeralVote.allDelivered_iff, not_forall] at hB
  obtain ⟨id, ⟨hidl, hids⟩, hrecv⟩ := hB
  rw [stepsInterpLen] at hidl
  rw [stepsInterpAt _ _ _ _ _ hidl] at hids hrecv
  have hids' : st.nodes[id]!.isSome = true := by simpa using hids
  have hcert : st.nodes[id]!.get!.cert.isSome = false := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hids'
    rw [hn] at hrecv ⊢
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hrecv
    simp only [Option.get!_some]
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    simp [hc] at hrecv
  obtain ⟨src, hsrc, hsrcs, hssend, hnv⟩ :=
    stepsMissingVoter crypto (addr := addr) codec cparams st id h2 hsig
      hA.2.2.2 hidl hids'
      hcert hsend huna
  have hpos := stepsHonestDeadlinePositive crypto (addr := addr) codec cparams st id src h2 hpv
    hlive hA.1 hidl hids' hsrc hsrcs hssend hnv hcert
  have hmem : honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm
      st.nodes id src ∈
      honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes := by
    rw [honestDeadlineSet]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
    exact ⟨(src, id), ⟨⟨hsrc, hidl⟩, hsrcs, hids'⟩, rfl⟩
  have hcard :
      (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes).card >
      0 := Finset.card_pos.2 ⟨_, hmem⟩
  have hM := Set_.max_spec
      (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes)
  simp only
    [show ¬ (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm
      st.nodes).card = 0
    by omega, ↓reduceIte, Set_.boundedMore, decide_eq_true_eq] at hM
  obtain ⟨hMm, hMb⟩ := hM
  have hle := hMb _ hmem
  have hMm' := hMm
  rw [honestDeadlineSet] at hMm'
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hMm'
  obtain ⟨⟨psrc, pdest⟩, ⟨⟨hps, hpd⟩, -, -⟩, hpe⟩ := hMm'
  have hnz := honest_deadline_nonzero crypto (addr := addr) codec cparams st psrc pdest
      hlive h2 hps hpd
  have hpe' : honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm
      st.nodes pdest psrc = Set_.max_
        (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes) :=
        hpe
  have hgoal : Set_.max_
      (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes) ≠
      0 := by
    have := Nat.pos_of_ne_zero hpos
    omega
  simp only at hnz
  rw [hpe'] at hnz
  simp only [Option.get!_some]
  exact hnz hgoal

theorem invInitNodeAt (cparams : List (Option EphemeralVoteAPI.Parameters))
    (nodes : List (Option (EphemeralVoteImplementation.Node LazySignature)))
    (h : nodes = EnumeratedNetwork.initNodes
      (EphemeralVoteImplementation.program (Env := Buffer)
      (LazySig := LazySignature)).init cparams) (i : Nat) :
    nodes.length = cparams.length ∧
    nodes[i]!.isSome = cparams[i]!.isSome ∧
    (nodes[i]!.isSome = true → nodes[i]!.get! = EphemeralVoteImplementation.init
        cparams[i]!.get!) := by
  subst h
  refine ⟨by simp [EnumeratedNetwork.initNodes], ?_⟩
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    cases cparams[i] <;> simp [EphemeralVoteImplementation.program]
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    exact ⟨rfl, fun h => absurd h (by decide)⟩

def ParamsFull (params : List (Option EphemeralVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.ParamsOkFull
    EphemeralVoteAPI.Parameters.size EphemeralVoteAPI.Parameters.id
    (fun p q => p.toPublicParameters = q.toPublicParameters) params

theorem ParamsFull.of_agree {params : List (Option EphemeralVoteAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters) params)
    (hI : EphemeralVoteImplementation.implParamsOk params) :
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : ParamsFull cparams)
    (h3 : ProofBuilder.Params.DirectoryAt EphemeralVoteAPI.Parameters.dir
      (crypto.directory addr) cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      (interpretExtra crypto) (interpretNode crypto)
      (LeafInvar crypto addr) EphemeralVoteImplementation.program
        AbstractEphemeralVote.TickOk
      (ProofBuilder.PublicInit (S := AbstractEphemeralVote.sig
          (Codec.Bytes EphemeralVoteImplementation.Message →
            AbstractEphemeralVote.PrivateCall Private) Private
          EphemeralVoteImplementation.Message) cparams
        (AbstractEphemeralVote.Init (Private := Private))) st := by
  constructor
  · rintro ⟨⟨hinv, -⟩, -⟩
    simp only [AbstractEphemeralVote.TickOk, AbstractEphemeralVote.TickOkHelper,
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
    have hhon : AbstractEphemeralVote.seqHonest st.nodes =
        EnumeratedNetwork.honestNodes cparams := by
      apply List.ext_getElem
      · simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
            EnumeratedNetwork.honestNodes, hlen]
      · intro i h h'
        have hi : i < st.nodes.length := by
          simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes] using h
        have := hS i
        rw [getElem!_pos _ i hi, getElem!_pos _ i (by omega)] at this
        simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
            EnumeratedNetwork.honestNodes] using this
    have hsup' : Quorum.supermajority st.nodes.length
        (Partition.count (AbstractEphemeralVote.seqHonest st.nodes)) =
          true := by
      rw [hhon]
      have : (EnumeratedNetwork.honestNodes cparams).length = st.nodes.length := by
        simp [EnumeratedNetwork.honestNodes, EnumeratedNetwork.honestNodes, hlen]
      rw [← this]; exact hsup
    have hview : (interpretParams st.nodes).view = cparams[id0]!.get!.view := by
      have hs0 : st.nodes[id0]!.isSome = true := by rw [hS]; exact hid0s
      set f := SeqUtil.find (AbstractEphemeralVote.seqHonest st.nodes) with hf
      have hsl : (AbstractEphemeralVote.seqHonest st.nodes).length =
          st.nodes.length := by
        simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]
      have hfl : f ≤ id0 := by
        apply SeqUtil.find_le_of_getElem! _ _ (by omega)
        rw [getElem!_pos _ id0 (by omega)]
        have := hs0
        rw [getElem!_pos _ id0 (by omega)] at this
        simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes] using this
      have hfs : st.nodes[f]!.isSome = true := by
        have := (SeqUtil.find_spec (AbstractEphemeralVote.seqHonest st.nodes)).2
            (by omega)
        rw [getElem!_pos _ f (by omega)]
        simp only [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
            List.getElem_map] at this
        exact this
      simp only [interpretParams, ← hf]
      rw [ite_eq_left ⟨by omega, hfs⟩, hN f hfs]
      have := (hpinit.get f ⟨by omega, by rw [← hS]; exact hfs⟩).1
      exact congrArg EphemeralVoteAPI.PublicParameters.view this
    have hinv : Invar crypto addr codec cparams st := by
      refine ⟨?_, ?_, ?_, hsup'⟩
      · intro id ⟨hid, hids⟩
        have hp := hpinit.get id ⟨by omega, by rw [← hS]; exact hids⟩
        rw [hN id hids]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [EphemeralVoteImplementation.init]; rw [hview]
          exact congrArg EphemeralVoteAPI.PublicParameters.view hp.1
        · simp only [EphemeralVoteImplementation.init]; rw [hp.2.1, hlen]
        · exact hp.2.2
        · intro _ data hd; exact absurd hd (Dafny.Map.not_mem_empty _)
        · intro hc; simp [EphemeralVoteImplementation.init] at hc
        · intro hs; simp [EphemeralVoteImplementation.init] at hs
        · intro src hsrc; exact absurd hsrc (Dafny.Map.not_mem_empty _)
        · intro data hd; exact absurd hd (Dafny.Map.not_mem_empty _)
        · exact EphemeralVoteImplementation.init_digOk _ _ _
        · simp only [EphemeralVoteImplementation.init]
          exact h3 id _ (honestNode_iff_get!.2
            ⟨by omega, by rw [← hS]; exact hids, rfl⟩)
      · intro env ⟨henv, _⟩
        have := hsched.2.1
        rw [Finset.card_eq_zero] at this
        rw [this] at henv; simp at henv
      · intro evt hevt
        have := hsched.2.2.1
        rw [Finset.card_eq_zero] at this
        rw [this] at hevt; simp at hevt
    have hsend : ∀ i : Nat, st.nodes[i]!.isSome = true →
        st.nodes[i]!.get!.send = none := by intro i hi; rw [hN i hi]; rfl
    have hspi : SendProofInvar st.nodes := by
      intro i ⟨_, hi⟩ hs; rw [hsend i hi] at hs; simp at hs
    have hiss : ∀ i : Nat,
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]!.isSome
        = st.nodes[i]!.isSome := fun i => (interp_nodesAt crypto codec cparams st i).1
    have hsig0 : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsched.2.1
    have hpend0 : st.sched.pendingm = ∅ := Finset.card_eq_zero.1 hsched.2.2.1
    have hch : ∀ i : Nat, chooseVote crypto codec (signedBy st i) i = none := by
      intro i
      simp [chooseVote, signedBy, hsig0]
    have hget : ∀ i : Nat, st.nodes[i]!.isSome = true →
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]!.get! =
          { vproof := none, send := none, recv := none, retired := false } := by
      intro i hi
      rw [(interp_nodesAt crypto codec cparams st i).2 hi, hN i hi]
      simp [interpretNodeHelper, sendOf, RetiredOf, hch,
          EphemeralVoteImplementation.init]
    have hsvi : SignedVotesInvar st := by
      intro e1 e2 ⟨h, _⟩; rw [hsig0] at h; simp at h
    refine ⟨⟨hinv, hspi, hsvi, fun i _ hr => absurd hr.2 (by rw [hch]; simp),
      fun i ⟨_, hi⟩ data hd => by
        rw [hN i hi] at hd; exact absurd hd (Dafny.Map.not_mem_empty _)⟩,
      ?_, ?_⟩
    · intro i p hp
      have hp1 := (hpinit.get i ⟨hp.lt, hp.isSome⟩).1
      rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at hp1
      exact (EphemeralVoteAPI.PublicParameters.ext (by
        rw [congrArg EphemeralVoteAPI.PublicParameters.view hp1];
            exact hview.symm))
    simp only [AbstractEphemeralVote.Init, AbstractEphemeralVote.initNodes_iff,
        ProofBuilder.interpretStateExtra, interpretExtra]
    refine ⟨?_, ?_, ?_⟩
    · intro i ⟨_, hi⟩
      rw [hiss] at hi
      rw [hget i hi]
      simp
    · simp only [decide_eq_true_eq]
      refine ⟨fun src dest ⟨_, hs, _, _, hss, _⟩ => ?_, fun e ⟨h, _⟩ => ?_,
        fun e ⟨h, _⟩ => ?_⟩
      · rw [hsend src hs] at hss; simp at hss
      · rw [hsig0] at h; simp at h
      · rw [hpend0] at h; simp at h
    · simp only [interpretDeadline]
      split_ifs with hA hB hC
      all_goals first
        | rfl
        | (exfalso
           obtain ⟨_, hc, _⟩ := hC
           simp only [AbstractEphemeralVote.computeSend_eq] at hc
           split_ifs at hc with hcc
           · rw [hiss] at hcc
             rw [hget _ hcc.2] at hc
             simp at hc
           · simp at hc)

noncomputable def stepsInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    Runtime.Input Buffer EphemeralVoteAPI.Context LazySignature :=
  { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
    env := ∅, ctx := ctx,
    evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce) }

theorem stepsNextLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { st with
        sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (handle st.nodes[dest]!.get! (stepsInput crypto st dest ctx l)).2
            dest,
        nodes := st.nodes.set dest (some
              (handle st.nodes[dest]!.get! (stepsInput crypto st dest ctx l)).1)
            } :=
  stepsNextStateLocal crypto (addr := addr) handle st dest ctx l hok

theorem stepsNodeAt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat) :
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
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes[i]!.isSome =
      st.nodes[i]!.isSome := by
  rcases stepsNodeAt crypto (addr := addr) handle st tr i with h | ⟨ctx, l, rfl, hok, -, h⟩
  · rw [h]
  · rw [h, hok.2.1]; rfl

theorem stepsSchedDelay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.delay = st.sched.delay ∧
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.signed ⊇ st.sched.signed := by
  have hsh : ∀ (s : EnumeratedNetwork.Schedule)
      (t : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce),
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
    (handle : EnumeratedNetwork.Handler SNode EphemeralVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent)
    (h1 : e ∈ (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm)
    (h2 : e ∉ st.sched.pendingm) : e.created = st.sched.time ∧
    ∃ ctx l, tr = .local_ e.src ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
      ∃ tx ∈ (handle st.nodes[e.src]!.get!
            (stepsInput crypto st e.src ctx l)).2,
        ((crypto.directory addr).keyOfAddress? tx.dest).bind crypto.members.rank? =
          some e.dest ∧ tx.msg = e.msg ∧ tx.sigs = e.sigs := by
  have hsp : ∀ (s : EnumeratedNetwork.Schedule)
      (t : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce),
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

theorem stepsHandleFacts
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context
        LazySignature) (hr : rt.ctx.retire () = false) :
    let r := EphemeralVoteImplementation.handleHelper codec node rt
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
      hr with ⟨hv, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, hv, -⟩
  · rw [hv]; exact hk
  · rw [hv, Dafny.Map.mem_insert]; exact Or.inr hk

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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature)
    (data : Runtime.Message) (hr : rt.ctx.retire () = false) :
    let r := EphemeralVoteImplementation.handleHelper codec node rt
    (r.1.voters.get? data).getD [] = (node.voters.get? data).getD [] ∨
      ∃ x, (r.1.voters.get? data).getD [] =
        (node.voters.get? data).getD [] ++ [x] := by
  intro r
  rcases handle_votes codec node rt
      hr with ⟨-, hv, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hv, -⟩
  · left; rw [hv]
  · rw [hv, stepsDiteGet]; exact stepsInsertVoters _ _ _ _

theorem stepsHandleEq (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : SNode)
    (rt : Runtime.Input Buffer EphemeralVoteAPI.Context LazySignature) :
    (EphemeralVoteImplementation.program).handle codec node rt =
      EphemeralVoteImplementation.handleHelper codec node
        (rt.atNodes node.params.dir) := rfl

theorem stepsNodeFacts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat)
    (hr : ∀ ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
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

theorem stepsFirstVoteCreated {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingVoteBetween crypto codec pendingm nodes dest src = some e) :
    e.created = Set_.min_
      (messageEventCreatedSet (pendingVotesBetween codec pendingm dest src)) :=
      by
  simp only [firstPendingVoteBetween] at h
  split_ifs at h <;> (cases h; rfl)

theorem stepsFirstRetryCreated
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List (Option SNode))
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

theorem stepsCreatedMono (A B : Finset EnumeratedNetwork.MessageEvent) (h1 : A ⊆ B)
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (st' : EphemeralNetwork.State) (dest src : NodeID)
    (data : Runtime.Message) (hlen : st'.nodes.length = st.nodes.length)
    (hsrc : src < st.nodes.length) (hsrcs : st.nodes[src]!.isSome = true)
    (hinv : NodeInvar crypto addr codec st' dest st'.nodes[dest]!.get!)
    (h : ¬ (Partition.compl_
      (Partition.and_ (AbstractEphemeralVote.seqHonest st.nodes)
      (voterPartition st'.nodes.length
        (if h : data ∈ st'.nodes[dest]!.get!.voters then st'.nodes[dest]!.get!.voters.get data h
          else []))) (AbstractEphemeralVote.seqHonest st.nodes))[src]! = true) :
    src ∈ st'.nodes[dest]!.get!.votes := by
  rw [stepsDiteGet] at h
  have hl : (AbstractEphemeralVote.seqHonest st.nodes).length =
      (voterPartition st'.nodes.length
        ((st'.nodes[dest]!.get!.voters.get? data).getD [])).length := by
    simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
        voterPartition, hlen]
  obtain ⟨-, hat⟩ := stepsNhvpartAt _ _ hl src
      (by simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes])
  rw [hat, stepsSeqHonestAt _ _ hsrc, hsrcs,
    stepsVoterPartitionAt _ _ _ (by rw [hlen]; exact hsrc)] at h
  simp only [Bool.true_and, Bool.and_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not] at h
  have hd : data ∈ st'.nodes[dest]!.get!.voters := by
    by_contra hd
    rw [(Dafny.Map.get?_eq_none_iff _ _).2 hd] at h
    simp [EphemeralVoteImplementation.voterIDs] at h
  have hc := (hinv.2.2.2.2.2.2.2.1 data hd).1
  rw [Dafny.Map.get_eq_get? _ _ hd] at h
  simp only [Option.getD_some] at h
  have := hc (by rw [← Dafny.Map.get_eq_get! _ _ hd]; exact h)
  simpa using this

theorem stepsConsumedVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent) (dest src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ d _ _ => d = dest | .global _ => False)))
    (h2 : Invar crypto addr codec cparams st)
    (h2' : Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr))
    (hspi : SendProofInvar st.nodes) (hpv : PendingVotesInvar crypto codec st)
    (he : e ∈ pendingVotesBetween codec st.sched.pendingm dest src)
    (hout : e ∉ (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.pendingm)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true)
    (hdv : st.nodes[dest]!.get!.vproof.isSome = true)
    (hs : src < st.nodes.length) (hss : st.nodes[src]!.isSome = true)
    (hssend : st.nodes[src]!.get!.send.isSome = true)
    (hnv : src ∉ st.nodes[dest]!.get!.votes)
    (hnc : st.nodes[dest]!.get!.cert.isSome = false) :
    src ∈ (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[dest]!.get!.votes := by
  have hrv :=
    receive_pending_vote crypto (addr := addr) codec cparams st tr e dest src h1 hret h2.1
    h2.2.2.1 hpv hspi he
    (by
      intro _ hm
      simp only [pendingVotesBetween, Finset.mem_filter] at hm
      exact hout hm.1) hd hds hdv hs hss hssend hnv hnc
  have hlen := stepsNodesLength (addr := addr) crypto
      ((EphemeralVoteImplementation.program).handle codec) st tr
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

theorem stepsNotRetiringAt {Nonce : Type} (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hnr : ∀ i ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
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
    have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ d ctx l :
        EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :=
      ⟨hd, hds, by cases l <;> simp_all⟩
    have := hnr d ctx l rfl hok
    rw [hr] at this; exact absurd this (by simp)

theorem stepsRetireFalse {Nonce : Type} (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (id : Nat)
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

theorem stepsPairDecreases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (dest src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h2' : Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr))
    (hlive : AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm)
    (hspi : SendProofInvar st.nodes) (hpv : PendingVotesInvar crypto codec st)
    (hpv' : PendingVotesInvar crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr))
    (hnr : ∀ i ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false)
    (hsendall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send.isSome = true)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true)
    (hs : src < st.nodes.length) (hss : st.nodes[src]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    honestDeadlineBetween crypto codec st'.sched.delay st'.sched.pendingm
      st'.nodes dest src ≤
      honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm
        st.nodes dest src := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((EphemeralVoteImplementation.program).handle codec)
      st tr
  have hds' : st'.nodes[dest]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hds
  have hss' : st'.nodes[src]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hss
  have hdelay : st'.sched.delay = st.sched.delay :=
    (stepsSchedDelay crypto (addr := addr) ((EphemeralVoteImplementation.program).handle codec)
        st tr).1
  have hdf := stepsNodeFacts (addr := addr) crypto codec st tr dest (hnr dest)
  have hsf := stepsNodeFacts (addr := addr) crypto codec st tr src (hnr src)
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
  have hrw' : honestDeadlineBetween crypto codec st'.sched.delay st'.sched.pendingm
      st'.nodes dest src =
      (let evt := firstPendingVoteBetween crypto codec st'.sched.pendingm
          st'.nodes dest src
       if evt.isSome then evt.get!.created + st'.sched.delay + 1
       else
        let evt1 :=
            firstPendingRetryBetween codec st'.sched.pendingm st'.nodes src dest
        if evt1.isSome then evt1.get!.created + st'.sched.delay +
                             st'.sched.delay + 2 else 0) := by
    simp only [honestDeadlineBetween, hv', and_false, ↓reduceIte]
  have hrw : honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm
      st.nodes dest src =
      (let evt := firstPendingVoteBetween crypto codec st.sched.pendingm
          st.nodes dest src
       if evt.isSome then evt.get!.created + st.sched.delay + 1
       else
        let evt1 :=
            firstPendingRetryBetween codec st.sched.pendingm st.nodes src dest
        if evt1.isSome then evt1.get!.created + st.sched.delay +
                             st.sched.delay + 2 else 0) := by
    simp only [honestDeadlineBetween, hv, hc, Bool.false_eq_true, or_self,
      and_false, ↓reduceIte]
  rw [hrw', hrw, hdelay]
  simp only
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
      hd hds hdv hs hss hssend hv hc))
  by_cases h0' :
      (firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes dest
      src).isSome = true
  · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 h0'
    rw [ite_eq_left h0', he', Option.get!_some]
    have he'c := stepsFirstVoteCreated crypto codec _ _ _ _ e' he'
    have he'm := stepsFirstPendingVoteMem crypto codec _ _ _ _ e' he'
    by_cases h0 : (firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes dest
        src).isSome = true
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h0
      rw [ite_eq_left h0, he, Option.get!_some]
      have hem := stepsFirstPendingVoteMem crypto codec _ _ _ _ e he
      have := stepsCreatedMin _ e (hstay e hem)
      rw [← he'c] at this
      unfold Time at *
      omega
    · rw [ite_eq_right h0]
      have hz := no_firstPendingVoteBetween crypto codec st dest src h1 hpmi hpv
        (by simpa using h0) ⟨hs, hss, hssend⟩ hsv ⟨hd, hds⟩
      have hnew : e' ∉ st.sched.pendingm := by
        intro hm
        have : e' ∈ pendingVotesBetween codec st.sched.pendingm dest src := by
          simp only [pendingVotesBetween, Finset.mem_filter]
              at he'm ⊢; exact ⟨hm, he'm.2⟩
        rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
      have hcr := (stepsNewPending crypto (addr := addr) _ st tr e'
          (Finset.mem_filter.1 he'm).1 hnew).1
      by_cases h1r :
          (firstPendingRetryBetween codec st.sched.pendingm st.nodes src
          dest).isSome = true
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h1r
        rw [ite_eq_left h1r, hr, Option.get!_some]
        have hrm := stepsFirstPendingRetryMem codec _ _ _ _ r hr
        simp only [pendingRetriesBetween, Finset.mem_filter] at hrm
        obtain ⟨-, hc, hb, -⟩ := hpmi r hrm.1
        have := hb (by rw [hrm.2.2.1]; exact hs)
        unfold Time at *
        omega
      · exfalso
        have hz1 := no_firstPendingRetryBetween crypto codec st src dest h1 hpmi hpv
          (by simpa using h1r) ⟨hd, hds⟩
        rcases hlive src dest ⟨hs, hss, hd, hds, hssend, hsv⟩ with h | h | h | h
        · omega
        · omega
        · exact hv h
        · rw [hc] at h; exact Bool.false_ne_true h
  · rw [ite_eq_right h0']
    by_cases h1r' :
        (firstPendingRetryBetween codec st'.sched.pendingm st'.nodes src
        dest).isSome = true
    · obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 h1r'
      rw [ite_eq_left h1r', hr', Option.get!_some]
      have hr'c := stepsFirstRetryCreated codec _ _ _ _ r' hr'
      have hz' := no_firstPendingVoteBetween crypto codec st' dest src h1 hpmi' hpv'
        (by simpa using h0') ⟨by rw [hlen]; exact hs, hss', hssend'⟩ hsv'
          ⟨by rw [hlen]; exact hd, hds'⟩
      have h0 : ¬ (firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes dest
          src).isSome = true := by
        intro h0
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h0
        have := hstay e (stepsFirstPendingVoteMem crypto codec _ _ _ _ e he)
        rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
      rw [ite_eq_right h0]
      have hsub : pendingRetriesBetween codec st.sched.pendingm src dest ⊆
          pendingRetriesBetween codec st'.sched.pendingm src dest := by
        intro x hx
        by_contra hxo
        exact h0'
          (receive_pending_retry crypto (addr := addr) codec cparams st tr x dest src h1
          (stepsNotRetiringAt st tr hnr src hs hss) h2.1 hpmi hpv hspi hx
          (by intro _ hm; exact hxo hm) hd hds hdv hs hss hssend hv)
      have hz := no_firstPendingVoteBetween crypto codec st dest src h1 hpmi hpv
        (by simpa using h0) ⟨hs, hss, hssend⟩ hsv ⟨hd, hds⟩
      have hpos :
          (pendingRetriesBetween codec st.sched.pendingm src dest).card >
          0 := by
        rcases hlive src dest ⟨hs, hss, hd, hds, hssend, hsv⟩ with h | h | h | h
        · omega
        · exact h
        · exact absurd h hv
        · rw [hc] at h; exact absurd h Bool.false_ne_true
      obtain ⟨r, hr, -, hrc⟩ :=
        stepsFirstPendingRetryEq codec _ st.nodes src dest hpos
        (by
          intro e he
          simp only [pendingRetriesBetween, Finset.mem_filter] at he
          obtain ⟨hmem, hes, -, -, hev⟩ := he
          obtain ⟨-, -, -, hpm⟩ := hpmi e hmem
          rw [hes] at hpm
          obtain ⟨-, -, hpr⟩ := hpm ⟨hd, hds⟩
          exact hpr hev)
      rw [ite_eq_left (by rw [hr]; rfl), hr, Option.get!_some]
      have := stepsCreatedMono _ _ hsub hpos
      rw [← hrc, ← hr'c] at this
      unfold Time at *
      omega
    · rw [ite_eq_right h1r']; exact Nat.zero_le _

theorem stepsSendAll {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (hsig : SignedEnvelopesInvar crypto codec st)
    (hsend : (AbstractEphemeralVote.computeSend
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)).isSome =
        true) (huna : AbstractEphemeralVote.UnanimousSend
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)
      (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st))) :
    ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send = AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st) ∧
      st.nodes[i]!.get!.send.isSome = true := by
  intro i hi his
  have := (AbstractEphemeralVote.unanimousSend_iff _ _).1 huna i
      ⟨by rw [stepsInterpLen]; exact hi, by
    rw [stepsInterpAt _ _ _ _ _ hi]; simpa using his⟩
  rw [stepsInterpAt _ _ _ _ _ hi] at this
  have hso := sendOf_held crypto codec st i hsig hi his
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 his
  rw [hn] at this hso ⊢
  simp only [Option.get!_some] at hso
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper, hso]
      at this ⊢
  exact ⟨this, by rw [this]; exact hsend⟩

theorem interpretDeadline_decreases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (interpretDeadline crypto codec cparams st).isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    (interpretDeadline crypto codec cparams st').isSome = true ∧
    Invar crypto addr codec cparams st'
    →
    (interpretDeadline crypto codec cparams st').get! ≤
      (interpretDeadline crypto codec cparams st).get! := by
  intro st' ⟨hsome', hinv'⟩
  have hnr : ∀ i ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
    intro i ctx l htr hok
    cases hc : ctx.retire ()
    · rfl
    · exfalso
      subst htr
      have :=
        retiring_deadline_none crypto (addr := addr) codec cparams st (.local_ i ctx l) h1 h2
        ⟨hc, by cases l <;> simp_all [EnumeratedNetwork.TransitionOk]⟩ ⟨hok.1, hok.2.1⟩
      rw [Option.isNone_iff_eq_none] at this
      simp only [st'] at hsome'
      rw [this] at hsome'; simp at hsome'
  simp only [interpretDeadline] at h3 hsome' ⊢
  split_ifs at h3 hsome' ⊢
  all_goals try (simp at h3; done)
  all_goals try (simp at hsome'; done)
  have hA : CtxOk crypto codec st := by assumption
  obtain ⟨⟨-, -, hpv'⟩, -, -⟩ : StableOk crypto codec st' ∧
      (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st')).isSome =
          true ∧
      AbstractEphemeralVote.UnanimousSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st')
        (AbstractEphemeralVote.computeSend
          (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st')) := by
            assumption
  obtain ⟨⟨hlive, hsig, hpv⟩, hsend, huna⟩ : StableOk crypto codec st ∧
      (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)).isSome =
          true ∧
      AbstractEphemeralVote.UnanimousSend
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)
        (AbstractEphemeralVote.computeSend
          (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)) := by
            assumption
  simp only [Option.get!_some]
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((EphemeralVoteImplementation.program).handle codec)
      st tr
  have hdelay : st'.sched.delay = st.sched.delay :=
    (stepsSchedDelay crypto (addr := addr) ((EphemeralVoteImplementation.program).handle codec)
        st tr).1
  have hsendall := stepsSendAll crypto codec cparams st hsig hsend huna
  by_cases hc : (honestDeadlineSet crypto codec st'.sched.delay st'.sched.pendingm
      st'.nodes).card = 0
  · have hM := Set_.max_spec
        (honestDeadlineSet crypto codec st'.sched.delay st'.sched.pendingm st'.nodes)
    simp only [hc, ↓reduceIte] at hM
    rw [hM]; exact Nat.zero_le _
  have hM := Set_.max_spec
      (honestDeadlineSet crypto codec st'.sched.delay st'.sched.pendingm st'.nodes)
  simp only [hc, ↓reduceIte] at hM
  have hMm := hM.1
  rw [honestDeadlineSet] at hMm
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hMm
  obtain ⟨⟨psrc, pdest⟩, ⟨⟨hps, hpd⟩, hpss, hpds⟩, hpe⟩ := hMm
  simp only at hps hpd hpss hpds hpe
  rw [hlen] at hps hpd
  have hpss0 : st.nodes[psrc]!.isSome = true := by
    have := stepsIsSomeAt (addr := addr) crypto
        ((EphemeralVoteImplementation.program).handle codec) st tr psrc
    rw [← this]; exact hpss
  have hpds0 : st.nodes[pdest]!.isSome = true := by
    have := stepsIsSomeAt (addr := addr) crypto
        ((EphemeralVoteImplementation.program).handle codec) st tr pdest
    rw [← this]; exact hpds
  have hle := stepsPairDecreases crypto (addr := addr) codec cparams st tr pdest psrc h1 h2
    hinv' hlive hA.1
    hpv hpv' hnr (fun i hi his => (hsendall i hi his).2) hpd hpds0 hps hpss0
  simp only at hle
  have hmem : honestDeadlineBetween crypto codec st.sched.delay st.sched.pendingm
      st.nodes pdest psrc ∈
      honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes := by
    rw [honestDeadlineSet]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
    exact ⟨(psrc, pdest), ⟨⟨hps, hpd⟩, hpss0, hpds0⟩, rfl⟩
  have hcard :
      (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes).card >
      0 := Finset.card_pos.2 ⟨_, hmem⟩
  have hM0 := Set_.max_spec
      (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes)
  simp only
    [show ¬ (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm
      st.nodes).card = 0
    by omega, ↓reduceIte, Set_.boundedMore, decide_eq_true_eq] at hM0
  have h4 := hM0.2 _ hmem
  have hpe' : honestDeadlineBetween crypto codec st'.sched.delay st'.sched.pendingm
      st'.nodes pdest psrc = Set_.max_
        (honestDeadlineSet crypto codec st'.sched.delay st'.sched.pendingm
          st'.nodes) := hpe
  rw [← hpe']
  exact le_trans hle h4

def ExCAgree (nodes : List (Option SNode))
    (P P' : Finset EnumeratedNetwork.MessageEvent) : Prop :=
  ∀ e : EnumeratedNetwork.MessageEvent, e.dest < nodes.length →
    nodes[e.dest]!.isSome = true → (e ∈ P ↔ e ∈ P')

theorem exCVotesEq (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (nodes : List (Option SNode)) (P P' : Finset EnumeratedNetwork.MessageEvent)
    (hag : ExCAgree nodes P P') (d s : Nat) (hd : d < nodes.length)
    (hds : nodes[d]!.isSome = true) :
    pendingVotesBetween codec P d s = pendingVotesBetween codec P' d s ∧
    pendingRetriesBetween codec P d s = pendingRetriesBetween codec P' d s := by
  constructor
  · ext e
    simp only [pendingVotesBetween, Finset.mem_filter]
    constructor
    · rintro ⟨h, h2⟩; exact
          ⟨(hag e (by rw [h2.2.1]; exact hd) (by rw [h2.2.1]; exact hds)).1 h,
          h2⟩
    · rintro ⟨h, h2⟩; exact
          ⟨(hag e (by rw [h2.2.1]; exact hd) (by rw [h2.2.1]; exact hds)).2 h,
          h2⟩
  · ext e
    simp only [pendingRetriesBetween, Finset.mem_filter]
    constructor
    · rintro ⟨h, h2⟩; exact
          ⟨(hag e (by rw [h2.2.1]; exact hd) (by rw [h2.2.1]; exact hds)).1 h,
          h2⟩
    · rintro ⟨h, h2⟩; exact
          ⟨(hag e (by rw [h2.2.1]; exact hd) (by rw [h2.2.1]; exact hds)).2 h,
          h2⟩

theorem exCLiveEq {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (nodes : List (Option SNode)) (P P' : Finset EnumeratedNetwork.MessageEvent)
    (hag : ExCAgree nodes P P') : AllHonestNodesTransmissionLive crypto codec nodes P ↔
      AllHonestNodesTransmissionLive crypto codec nodes P' := by
  have key : ∀ s d, TransmissionLive crypto codec nodes P s d ↔
      TransmissionLive crypto codec nodes P' s d := by
    intro s d
    simp only [TransmissionLive]
    constructor
    · intro h hh
      have e1 := (exCVotesEq codec nodes P P' hag d s hh.2.2.1 hh.2.2.2.1).1
      have e2 := (exCVotesEq codec nodes P P' hag s d hh.1 hh.2.1).2
      rw [← e1, ← e2]; exact h hh
    · intro h hh
      have e1 := (exCVotesEq codec nodes P P' hag d s hh.2.2.1 hh.2.2.2.1).1
      have e2 := (exCVotesEq codec nodes P P' hag s d hh.1 hh.2.1).2
      rw [e1, e2]; exact h hh
  simp only [AllHonestNodesTransmissionLive]
  exact ⟨fun h s d => (key s d).1 (h s d), fun h s d => (key s d).2 (h s d)⟩

theorem exCDeadlineSetEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (delay : Nat) (nodes : List (Option SNode))
    (P P' : Finset EnumeratedNetwork.MessageEvent) (hag : ExCAgree nodes P P') :
    honestDeadlineSet crypto codec delay P nodes =
      honestDeadlineSet crypto codec delay P' nodes := by
  simp only [honestDeadlineSet]
  apply Finset.image_congr
  intro p hp
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have e1 := (exCVotesEq codec nodes P P' hag p.2 p.1 h2 h4).1
  have e2 := (exCVotesEq codec nodes P P' hag p.1 p.2 h1 h3).2
  simp only [honestDeadlineBetween, firstPendingVoteBetween,
      firstPendingRetryBetween, e1, e2]

theorem exCInterpNodesEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st st' : EphemeralNetwork.State)
    (h : st'.nodes = st.nodes) (hs : st'.sched.signed = st.sched.signed) :
    ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st' =
      ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st := by
  rcases st with ⟨s, n⟩; rcases st' with ⟨s', n'⟩
  simp only at h hs; subst h
  simp only [ProofBuilder.interpretNodes, interpretNode,
    interpretNodeHelper, sendOf, RetiredOf, signedBy, hs]

theorem exCPendingVotesEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st st' : EphemeralNetwork.State) (hn : st'.nodes = st.nodes)
    (hag : ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm) :
    PendingVotesInvar crypto codec st' ↔ PendingVotesInvar crypto codec st := by
  have key : ∀ evt, PendingVoteInvar crypto codec st' evt ↔
      PendingVoteInvar crypto codec st evt := by
    intro evt
    simp only [PendingVoteInvar, hn]
    constructor
    · rintro h ⟨hin, a, b, c, d, e⟩; exact h
          ⟨(hag evt c d).1 hin, a, b, c, d, e⟩
    · rintro h ⟨hin, a, b, c, d, e⟩; exact h
          ⟨(hag evt c d).2 hin, a, b, c, d, e⟩
  exact ⟨fun h evt => (key evt).1 (h evt), fun h evt => (key evt).2 (h evt)⟩

theorem exCExtraEq {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st st' : EphemeralNetwork.State)
    (hn : st'.nodes = st.nodes) (hd : st'.sched.delay = st.sched.delay)
    (hs : st'.sched.signed = st.sched.signed)
    (hag : ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm) :
    interpretExtra crypto codec cparams st' = interpretExtra crypto codec cparams st := by
  have hl := exCLiveEq crypto codec st.nodes _ _ hag
  have hset := exCDeadlineSetEq crypto codec st.sched.delay st.nodes _ _ hag
  have hin := exCInterpNodesEq crypto codec cparams st st' hn hs
  have hpv := exCPendingVotesEq crypto codec st st' hn hag
  have hso : StableOk crypto codec st' ↔ StableOk crypto codec st := by
    simp only [StableOk, SignedEnvelopesInvar, SignedEnvelopeInvar, hn, hs]
    rw [hl, hpv]
  have hsv : SignedVotesInvar st' ↔ SignedVotesInvar st := by
    simp only [SignedVotesInvar, SignedVoteInvar, hn, hs]
  have hctx : CtxOk crypto codec st' ↔ CtxOk crypto codec st := by
    simp only [CtxOk, hsv, RetiredReset, RetiredResetAt, RetiredOf,
        signedBy, hn, hs, CertQuorumInvar, CertQuorumInvarAt]
  simp only [interpretExtra, interpretPrivate, interpretDeadline, hn, hd, hs,
    hin, hset, hso, hctx]

theorem exCAgreeRefl (nodes : List (Option SNode))
    (P : Finset EnumeratedNetwork.MessageEvent) :
    ExCAgree nodes P P := fun _ _ _ => Iff.rfl

theorem exCQuietStep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h : match tr with
      | .local_ dest _ _ =>
          ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
      | .global _ => True) :
    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    st'.nodes = st.nodes ∧ st'.sched.delay = st.sched.delay ∧
      st'.sched.signed = st.sched.signed ∧
        ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm := by
  intro st'
  rcases nextState_step crypto (addr := addr) codec st
      tr with ⟨hn, hs⟩ | ⟨dest, ctx, l, rfl, hd, hds, -, -⟩
  · refine ⟨hn, ?_⟩
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp only [st', hs] <;> (try split_ifs) <;>
        (refine ⟨?_, ?_, ?_⟩ <;> first | trivial | exact exCAgreeRefl _ _)
    · cases l with
      | interrupt => simp only [st', hs];
                                  (refine ⟨?_, ?_, ?_⟩ <;> first
                                    | trivial | exact exCAgreeRefl _ _)
      | timeout t =>
        simp only [st', hs, EnumeratedNetwork.schedHandle]
        split_ifs <;>
            (refine ⟨?_, ?_, ?_⟩ <;>
              first | trivial | exact exCAgreeRefl _ _)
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data none))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1) (hvp : node.vproof = none)
    (hk : (rt.ctx.hold () && EphemeralVoteImplementation.earlyKeep codec node
      src data esigs[0]! rt.sys.verify) = false) :
    EphemeralVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env src (codec.enc (.retry node.params.id))
          []) := by
  rw [stepsHandleActive codec node rt hr]
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  rw [active_early codec node rt hevt hdec hnv hsz' (by simp [hlen])
    (by simp [hvp])]
  simp only [hk, Bool.false_eq_true, ↓reduceIte]

theorem exCHandleEarlyKeep {Env : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data none))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1) (hvp : node.vproof = none)
    (hk : (rt.ctx.hold () && EphemeralVoteImplementation.earlyKeep codec node
      src data esigs[0]! rt.sys.verify) = true) :
    src ∈ (EphemeralVoteImplementation.handleHelper codec node rt).1.votes := by
  rw [stepsHandleActive codec node rt hr]
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  rw [active_early codec node rt hevt hdec hnv hsz' (by simp [hlen])
    (by simp [hvp])]
  rw [ite_eq_left hk]
  simp [Dafny.Map.mem_insert]

theorem exCHandleAcceptProof {Env : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message) (pf : ViewProof)
    (val : Runtime.Message) (hevt : rt.evt = .message emsg esigs)
    (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data (some pf)))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1)
    (hvp : node.vproof = none) (hdata : codec.dec data = some (.rawDigest val))
    (hok : rt.sys.verify src data esigs[0]! () = true)
    (hun : (rt.ctx.unseal_ pf ()).isSome = true)
    (hnc : node.cert.isSome = false) :
    src ∈ (EphemeralVoteImplementation.handleHelper codec node rt).1.votes ∨
    ∃ n', EphemeralVoteImplementation.handleHelper codec node rt =
      (n', rt.sys.transmit rt.env src (codec.enc (.retry node.params.id))
          []) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt hok hun
  subst hevt
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  simp only [EphemeralVoteImplementation.handleActive, hdec, hnv, hsz', hlen,
    hvp, hdata, hok, hnc, Bool.false_eq_true, ↓reduceIte]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.isNone_none,
    Option.isNone_some, Bool.and_false, Bool.false_eq_true, Option.isSome_none,
      RuntimeLibrary.futureOptionBool,
    Option.get!_some, hun, Bool.and_self]
  repeat' split
  all_goals first
    | (left; simp [Dafny.Map.mem_insert]; done)
    | (right; exact ⟨_, rfl⟩)

theorem exCHandleNoProof {Env : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data none))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1) (hvp : node.vproof = none) :
    src ∈ (EphemeralVoteImplementation.handleHelper codec node rt).1.votes ∨
    EphemeralVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env src (codec.enc (.retry node.params.id))
          []) := by
  by_cases hk : (rt.ctx.hold () && EphemeralVoteImplementation.earlyKeep codec
      node src data esigs[0]! rt.sys.verify) = true
  · left
    exact exCHandleEarlyKeep codec node rt emsg esigs src data hevt hr hdec hnv
      hsz hlen hvp hk
  · right
    exact exCHandleRetryReply codec node rt emsg esigs src data hevt hr hdec hnv
      hsz hlen hvp (by simpa using hk)

theorem exCNoProofVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (dest : Nat) (ctx : EphemeralVoteAPI.Context) (created : Nat) (s : Nat)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (e : EnumeratedNetwork.MessageEvent)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar crypto codec st)
    (hr : ctx.retire () = false)
    (he : e ∈ pendingVotesBetween codec st.sched.pendingm dest s)
    (hee : e = ⟨created, dest, s, msg, EnumeratedNetwork.presigsMessages presigs⟩)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true)
    (hdv : st.nodes[dest]!.get!.vproof = none)
    (hs : s < st.nodes.length) (hss : st.nodes[s]!.isSome = true)
    (hssend : st.nodes[s]!.get!.send.isSome = true)
    (hnv : s ∉ st.nodes[dest]!.get!.votes)
    (hnc : st.nodes[dest]!.get!.cert.isSome = false)
    (hstable : st.sched.stable = true)
    (hvc : st.nodes[s]!.get!.vproof.isSome = true →
      (ctx.unseal_ st.nodes[s]!.get!.vproof.get!.1 ()).isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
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
  set data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[s]!.get!.send.get! with hdata
  have hmsg : msg = e.msg := by rw [hee]
  have hps : EnumeratedNetwork.presigsMessages presigs = e.sigs := by rw [hee]
  have hdecd : codec.dec data = some (.rawDigest (EphemeralVoteAPI.valDigest
      crypto.hash st.nodes[s]!.get!.send.get!)) :=
    stepsInv codec h1 _
  have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx
      (.message created s msg presigs) :
        EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) := ⟨hd, hds, trivial⟩
  have hst := stepsNextStateLocal (addr := addr) crypto
    ((EphemeralVoteImplementation.program).handle codec) st dest ctx _ hok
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
  simp only [EphemeralVoteImplementation.program,
      EphemeralVoteImplementation.handle] at hst
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ hdinv.2.2.2.2.2.2.2.2.2
    hdinv.2.1] at hst
  have hsl : s < (EnumeratedNetwork.honestNodes st.nodes).length := by
    simpa [EnumeratedNetwork.honestNodes] using hs
  have hsd : s < node.params.dir.size := hsz
  have hfin : ∀ n', EphemeralVoteImplementation.handleHelper codec node
      { sys := EnumeratedNetwork.nodeProcedures crypto node.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx (.message created s msg [p])
              : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) } =
      (n', EnumeratedNetwork.nodeTransmit node.params.dir ∅ s
        (codec.enc (.retry node.params.id)) []) →
      (pendingRetriesBetween codec st'.sched.pendingm s dest).card > 0 := by
    intro n' hretry
    rw [hretry] at hst
    simp only [st', EphemeralVoteImplementation.program]
    rw [hst]
    simp only [EnumeratedNetwork.nodeTransmit, hsd, EnumeratedNetwork.transmit,
      EnumeratedNetwork.schedTransmit,
      EnumeratedNetwork.schedHandle,
      hstable, ↓reduceIte, Finset.empty_union,
      EnumeratedNetwork.transmitMessages_address! crypto _ _ hdinv.2.2.2.2.2.2.2.2.2.symm hsd]
    apply Finset.card_pos.2
    refine ⟨⟨st.sched.time, s, dest, codec.enc (.retry node.params.id), []⟩, ?_⟩
    simp [pendingRetriesBetween, stepsInv codec h1, hdinv.2.2.1]
  rcases hmsgeq with hm | ⟨hsv, hm⟩
  ·
    have hdecm : codec.dec msg = some (.vote s data none) := by
      rw [hmsg, hm]; exact stepsInv codec h1 _
    rcases exCHandleNoProof codec node
        { sys := EnumeratedNetwork.nodeProcedures crypto node.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx (.message created s msg [p])
              : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) }
        msg _ s data rfl hr hdecm hnv hsz (by simp [hsm]) hdv with
      hkeep | hretry
    · left
      simp only [st', EphemeralVoteImplementation.program]
      rw [hst, stepsSetGet _ _ _ hd]
      exact hkeep
    · right; exact hfin _ hretry
  ·
    have hdecm : codec.dec msg =
        some (.vote s data (some st.nodes[s]!.get!.vproof.get!.1)) := by
      rw [hmsg, hm]; exact stepsInv codec h1 _
    rcases exCHandleAcceptProof codec node
        { sys := EnumeratedNetwork.nodeProcedures crypto node.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx (.message created s msg [p])
              : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) }
        msg _ s data _ _ rfl hr hdecm hnv
      hsz (by simp [hsm]) hdv hdecd
      (by
        have henv := hsrcinv.2.2.2.2.2.1 hssend
        simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeVerify_eq_true_iff,
          EnumeratedNetwork.verify, hsm, decide_eq_true_eq]
        refine ⟨hsl, ⟨p.2, ?_⟩, fun _ => henv⟩
        simp)
      (hvc hsv) hnc with hkeep | ⟨n', hretry⟩
    · left
      simp only [st', EphemeralVoteImplementation.program]
      rw [hst, stepsSetGet _ _ _ hd]
      exact hkeep
    · right; exact hfin n' hretry

theorem exCLive {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hspi : SendProofInvar st.nodes) (hpv : PendingVotesInvar crypto codec st)
    (hnr : ∀ i ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false)
    (hlive : AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm)
    (hmsg : ∀ dest ctx created src msg presigs,
      tr = .local_ dest ctx (.message created src msg presigs) →
      dest < st.nodes.length → st.nodes[dest]!.isSome = true →
      src < st.nodes.length → st.nodes[src]!.isSome = true →
      st.nodes[src]!.get!.send.isSome = true →
      st.sched.stable = true ∧ (st.nodes[src]!.get!.vproof.isSome = true →
        (ctx.unseal_ st.nodes[src]!.get!.vproof.get!.1 ()).isSome = true))
    (hint : ∀ dest ctx val proof, tr = .local_ dest ctx .interrupt →
      dest < st.nodes.length → st.nodes[dest]!.isSome = true →
      ctx.interrupt () = .send val proof → st.sched.stable = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    AllHonestNodesTransmissionLive crypto codec st'.nodes st'.sched.pendingm := by
  intro st' s d hh
  obtain ⟨hs', hss', hd', hds', hsend', hvp'⟩ := hh
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hs : s < st.nodes.length := by rw [← hlen]; exact hs'
  have hd : d < st.nodes.length := by rw [← hlen]; exact hd'
  have hss : st.nodes[s]!.isSome =
      true := by rw [← next_is_some crypto (addr := addr) codec st tr]; exact hss'
  have hds : st.nodes[d]!.isSome =
      true := by rw [← next_is_some crypto (addr := addr) codec st tr]; exact hds'
  have hdf := stepsNodeFacts (addr := addr) crypto codec st tr d (hnr d)
  by_cases hsend0 : st.nodes[s]!.get!.send.isSome = true
  · have hv0 := hspi s ⟨hs, hss⟩ hsend0
    by_cases hdc : st.nodes[d]!.get!.cert.isSome = true
    · right; right; right
      have hce := hdf.2.2.2.2.1 hdc
      simp only [st'] at hce ⊢
      rw [hce]; exact hdc
    have hdc' : st.nodes[d]!.get!.cert.isSome = false := by simpa using hdc
    rcases hlive s d ⟨hs, hss, hd, hds, hsend0, hv0⟩ with ha | hb | hc | hcc
    · obtain ⟨e, he⟩ := Finset.card_pos.1 ha
      have he2 := (Finset.mem_filter.1 he).2
      have hin := (Finset.mem_filter.1 he).1
      by_cases hin' : e ∈ st'.sched.pendingm
      · left
        exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨hin', he2⟩⟩
      by_cases hnv : s ∈ st.nodes[d]!.get!.votes
      · right; right; left; exact hdf.1 _ hnv
      have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr e hin hin'
      rcases tr with g | ⟨dest, ctx, l⟩
      · exact hrem.elim
      cases l with
      | message created lsrc msg presigs =>
        simp only at hrem
        have hls : lsrc = s := by rw [← he2.1, hrem]
        have hdd : dest = d := by rw [← he2.2.1, hrem]
        subst hls hdd
        by_cases hdv : st.nodes[dest]!.get!.vproof.isSome = true
        · right; right; left
          exact stepsConsumedVote crypto (addr := addr) codec cparams st _ e dest lsrc h1
            (stepsNotRetiringAt st _ hnr dest hd hds) h2
            (reachable_invar crypto (addr := addr) codec cparams st _ h1 h2 hcs) hspi hpv he hin'
              hd hds hdv hs hss
            hsend0 hnv hdc'
        · obtain ⟨hstab, hvc⟩ :=
              hmsg dest ctx created lsrc msg presigs rfl hd hds hs hss hsend0
          have hdv' : st.nodes[dest]!.get!.vproof = none := by simpa using hdv
          rcases exCNoProofVote crypto (addr := addr) codec st dest ctx created lsrc msg
            presigs e h1 h2.1
            h2.2.2.1 hpv (hnr dest ctx _ rfl ⟨hd, hds, trivial⟩) he hrem hd
              hds hdv' hs hss
            hsend0 hnv hdc' hstab hvc with h | h
          · right; right; left; exact h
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
          (stepsNotRetiringAt st _ hnr s hs hss) h2.1 h2.2.2.1 hpv hspi hr (by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [← hr2.1, hrem]
            · rw [← hr2.2.1, hrem]
            · rw [hrem]
            · rw [hrem]
            · rw [hrem]) hd hds hs hss hsend0
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hfirst
        left
        exact Finset.card_pos.2 ⟨e, stepsFirstPendingVoteMem crypto codec _ _ _ _ e he⟩
      | timeout _ => exact hrem.elim
      | interrupt => exact hrem.elim
    · right; right; left; exact hdf.1 _ hc
    · exact absurd hcc hdc
  ·
    left
    have hsend'0 : st'.nodes[s]!.get!.send.isSome = true := hsend'
    rcases nextNode_at crypto (addr := addr) codec st tr s with h | ⟨ctx, l, htr, -, -, -, h⟩
    · exfalso; rw [h] at hsend'0; exact hsend0 hsend'0
    set rt := stepRt crypto st tr s ctx with hrt
    have hn0 : st.nodes[s]!.get!.send = none := by simpa using hsend0
    have hns : (EphemeralVoteImplementation.handleHelper codec st.nodes[s]!.get!
        rt).1.send.isSome = true := by
      rw [h] at hsend'0; simpa using hsend'0
    obtain ⟨hevt, val, proof, hintr, -, -⟩ := handle_new_send codec _ rt hn0 hns
    obtain ⟨-, hsg, he, hctx, hev⟩ := stepRt_facts crypto st tr s ctx
    have hsinv := h2.1 s ⟨hs, hss⟩
    have ht := (stepRt_node crypto (addr := addr) st tr s ctx hsinv.2.2.2.2.2.2.2.2.2
      hsinv.2.1).1
    subst htr
    cases l with
    | message => rw [hev] at hevt; simp [EnumeratedNetwork.transitionEvent] at hevt
    | timeout => rw [hev] at hevt; simp [EnumeratedNetwork.transitionEvent] at hevt
    | interrupt =>
      rw [hctx] at hintr
      have hstab := hint s ctx val proof rfl hs hss hintr
      have hdsz : d < st.nodes[s]!.get!.params.size := by
        rw [(h2.1 s ⟨hs, hss⟩).2.1]; exact hd
      have htx := handle_new_send_tx codec _ rt
        (hintStep_of crypto hcs rfl hs hss) ht le_rfl hsg he hn0 hns
        d hdsz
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
          (EphemeralVoteImplementation.voteData rt.sys.hash codec
            (EphemeralVoteImplementation.handleHelper codec
            st.nodes[s]!.get! rt).1.send.get!) none),
          [EphemeralVoteImplementation.voteData rt.sys.hash codec
            (EphemeralVoteImplementation.handleHelper codec
            st.nodes[s]!.get! rt).1.send.get!]⟩, ?_⟩
        simp only [pendingVotesBetween, Finset.mem_filter, stepsInv codec h1,
          Option.isSome_some, Option.get!_some, and_true]
        simp only [st']
        rw [hsch]
        simp only [EnumeratedNetwork.schedTransmit, EnumeratedNetwork.schedHandle,
          hstab, ↓reduceIte,
          Finset.mem_union, EnumeratedNetwork.mem_transmitMessages]
        right
        exact ⟨_, htx, d, EnumeratedNetwork.resolve_address! crypto _ _
          hsinv.2.2.2.2.2.2.2.2.2.symm hdsz, rfl⟩

theorem exCNextLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    let tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce :=
      .local_ dest ctx l
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra =
      AbstractEphemeralVote.nextBaseHelper (validator crypto codec)
        crypto codec ast
        { base := tr, abs := interpretTransition crypto addr codec
            cparams st tr } := by
  intro tr ast ftr atr
  have hf : ftr = tr := by simp [ftr, tr, NetworkAbstraction.filterTransition]
  simp only [ProofBuilder.next, atr, hf, tr]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

theorem exCNextGlobal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (g : EnumeratedNetwork.GlobalTransition) :
    let tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce := .global g
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra = ast.extra := by
  intro tr ast ftr atr
  obtain ⟨g', hg⟩ : ∃ g', ftr = .global g' := by
    simp only [ftr, tr, NetworkAbstraction.filterTransition]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  simp only [ProofBuilder.next, atr, hg]
  cases g' <;> simp only <;> (try split_ifs) <;> rfl

theorem exCInterpFields {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State)
    (i : Nat) (hi : i < st.nodes.length) (his : st.nodes[i]!.isSome = true) :
    i < (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length ∧
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]!.isSome =
      true ∧
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]!.get!.send =
      sendOf crypto codec st i st.nodes[i]!.get! ∧
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
      st)[i]!.get!.vproof = st.nodes[i]!.get!.vproof := by
  refine ⟨by rw [interp_nodes_length]; exact hi, by rw [(interp_nodesAt crypto codec
                                                     cparams st i).1]; exact
                                                     his,
    ?_, ?_⟩
  · rw [(interp_nodesAt crypto codec cparams st i).2 his]; rfl
  · rw [(interp_nodesAt crypto codec cparams st i).2 his]; rfl

theorem exCPerturb {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralVote.ExtraTransition Private)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    ((∃ created src msg presigs, l = .message created src msg presigs ∧
        src < st.nodes.length ∧
        st.nodes[src]!.isSome = true ∧ st.nodes[src]!.get!.send.isSome = true) ∨
      (l = .interrupt ∧ ∃ v p, ctx.interrupt () = .send v p)) →
    AbstractEphemeralVote.PerturbProtocolStable ast
      { base := .local_ dest ctx l, abs := abs } := by
  intro ast h
  have hdf := exCInterpFields crypto codec cparams st dest hd hds
  simp only [ast, ProofBuilder.interpretStateExtra,
      AbstractEphemeralVote.perturbProtocolStable_iff]
  refine ⟨hdf.1, hdf.2.1, ?_⟩
  rcases h with ⟨created, src, msg, presigs, rfl, hs, hss, hsend⟩
                 | ⟨rfl, v, p, hp⟩
  · left
    have hsf := exCInterpFields crypto codec cparams st src hs hss
    exact ⟨hsf.1,
        hsf.2.1, by rw [hsf.2.2.1]; unfold sendOf; rw
                     [ite_eq_left hsend]; exact hsend⟩
  · right
    refine ⟨trivial, ?_⟩
    rw [hp]; trivial

theorem contextStep_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (h : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st (.local_ dest ctx l),
        abs := interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l) }) :
    AbstractEphemeralVote.ContextStepOk crypto.hash
      (interpretNode crypto codec cparams st dest st.nodes[dest]!.get!)
      { base := .local_ dest ctx l,
        abs := interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l) } ∧
    AbstractEphemeralVote.ValidContext
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st).nodes ctx := by
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  unfold AbstractEphemeralVote.ContextStep at h
  simp only [hf] at h
  refine h _ (honestNode_iff_get!.2 ⟨?_, ?_, ?_⟩)
  · show dest <
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length
    rw [interp_nodes_length]; exact hd
  · show (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
        st)[dest]!.isSome = true
    rw [(interp_nodesAt crypto codec cparams st dest).1]; exact hs
  · show (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
        st)[dest]!.get! = _
    rw [(interp_nodesAt crypto codec cparams st dest).2 hs]; rfl

theorem sendCtxStep_of_contextStep {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    SendCtxStep crypto.hash st tr := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  · cases l with
    | interrupt =>
      intro hd hs hr
      exact (contextStep_at crypto (addr := addr) codec cparams st dest ctx
        .interrupt hd hs h).1.1 ⟨trivial, hr⟩
    | timeout _ => trivial
    | message _ _ _ _ => trivial

theorem exCProtocolStable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st) (hcs : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'

    ast'.extra.pstable = (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra.pstable := by
  intro ast ftr atr st' ast'
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [exCNextGlobal]
    obtain ⟨q1, q2, q3, q4⟩ := exCQuietStep crypto (addr := addr) codec st (.global g) trivial
    have := exCExtraEq crypto codec cparams st st' q1 q2 q3 q4
    show (interpretExtra crypto codec cparams st').pstable =
        (interpretExtra crypto codec cparams st).pstable
    rw [this]
  rw [exCNextLocal]
  have hlen := interp_nodes_length crypto codec cparams st
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · have hv' : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
      refine ⟨?_, ?_⟩
      · show dest <
            (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length
        rw [hlen]; exact hv.1
      · show (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
            st)[dest]!.isSome = true
        rw [(interp_nodesAt crypto codec cparams st dest).1]; exact hv.2
    simp only [ast] at hv'
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractEphemeralVote.nextExtra]
    have key : SendProofInvar st.nodes →
        AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm →
        PendingVotesInvar crypto codec st → ¬ CRetiring st (.local_ dest ctx l) →
        ((st.sched.stable = true ∧ AbstractEphemeralVote.ValidContext
          ast.nodes ctx) ∨
          ¬ AbstractEphemeralVote.PerturbProtocolStable ast
            { base := .local_ dest ctx l,
              abs := interpretTransition crypto addr codec cparams st
                (.local_ dest ctx l) }) →
        AllHonestNodesTransmissionLive crypto codec st'.nodes st'.sched.pendingm := by
      intro hspi hlive hpv hncr hcase
      simp only [ast, ProofBuilder.interpretStateExtra] at hcase
      apply exCLive crypto (addr := addr) codec cparams st (.local_ dest ctx l)
        (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st _ hcs) h1 h2 hspi hpv
        (fun i => not_retiringStep st _ hncr i) hlive
      · intro dest' ctx' created src msg presigs htr hd hds hs hss hsend
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        rcases hcase with ⟨hstab, hvc⟩ | hnp
        · refine ⟨hstab, fun hv => ?_⟩
          have hsf := exCInterpFields crypto codec cparams st src hs hss
          have := (AbstractEphemeralVote.validContext_iff _ _).1 hvc src
              ⟨hsf.1, hsf.2.1⟩
          simp only [AbstractEphemeralVote.ValidContextAt, hsf.2.2.2] at this
          exact this hv
        · exact absurd (exCPerturb crypto codec cparams st dest ctx _ _ hd hds
            (Or.inl ⟨created, src, msg, presigs, rfl, hs, hss, hsend⟩)) hnp
      · intro dest' ctx' val proof htr hd hds hint
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        rcases hcase with ⟨hstab, -⟩ | hnp
        · exact hstab
        · exact absurd (exCPerturb crypto codec cparams st dest ctx _ _ hd hds
            (Or.inr ⟨rfl, val, proof, hint⟩)) hnp
    simp only [ast', ProofBuilder.interpretStateExtra, interpretExtra,
        interpretTransition]
    by_cases hL : StableOk crypto codec st'
    · have hL'' : decide (ProtocolStable crypto addr codec st (.local_ dest ctx l)) =
          true := decide_eq_true hL
      have hL0 : decide (StableOk crypto codec st') = true := decide_eq_true hL
      simp only [hL0, hL'', Bool.or_true, ite_self]
    · have hL'' : decide (ProtocolStable crypto addr codec st (.local_ dest ctx l)) =
          false := decide_eq_false hL
      have hL0 : decide (StableOk crypto codec st') = false := decide_eq_false hL
      simp only [hL0, hL'', Bool.or_false]
      split
      next hc =>
        rw [eq_comm, Bool.eq_false_iff]
        intro hAB
        apply hL
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] at hAB hc
        have hnret := hc
        have hncr : ¬ CRetiring st (.local_ dest ctx l) := fun h => hnret (by
          obtain ⟨hr, ht⟩ := h
          simp only [AbstractEphemeralVote.Retiring]
          exact ⟨hr, by cases l <;> simp_all⟩)
        have mk : StableOk crypto codec st →
            AllHonestNodesTransmissionLive crypto codec st'.nodes
            st'.sched.pendingm → StableOk crypto codec st' := fun hP hl' =>
          ⟨hl', reachable_signedEnvelopesInvar crypto (addr := addr) codec cparams st _ h1
            h2 hP.2.1 hncr (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st _ hcs),
            fun evt => reachable_pendingVoteInvar crypto (addr := addr) codec st _ evt h1 h2.1
              (hP.2.2 evt) hncr
              (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st _ hcs)⟩
        rcases hAB with (⟨hP, hS⟩ | ⟨hP, hQ⟩)
        · exact mk hP (key hcx.1 hP.1 hP.2.2 hncr
              (Or.inl ⟨hS, (contextStep_at crypto (addr := addr) codec cparams st dest ctx l
                hv.1 hv.2 hcs).2⟩))
        · exact mk hP (key hcx.1 hP.1 hP.2.2 hncr (Or.inr hQ))
      · rfl
  · have hv' :
        ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
      intro h; apply hv
      refine ⟨?_, ?_⟩
      · have := h.1
        change dest <
            (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length
            at this
        rw [hlen] at this; exact this
      · have := h.2
        change (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
          st)[dest]!.isSome = true at this
        rw [(interp_nodesAt crypto codec cparams st dest).1] at this; exact this
    simp only [ast] at hv'
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv',
        not_false_eq_true, ↓reduceIte]
    obtain ⟨q1, q2, q3, q4⟩ :=
        exCQuietStep crypto (addr := addr) codec st (.local_ dest ctx l) hv
    have := exCExtraEq crypto codec cparams st st' q1 q2 q3 q4
    show (interpretExtra crypto codec cparams st').pstable =
        (interpretExtra crypto codec cparams st).pstable
    rw [this]

theorem reachable_extra_nextProtocolStable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st) (hcs : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'

    ast'.extra.pstable = (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra.pstable :=
  exCProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hcx hcs

theorem digestOf_inj {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h : Codec.Invertible codec) {a b : Runtime.Message}
    (he : EphemeralVoteImplementation.digestOf crypto.hash codec a =
      EphemeralVoteImplementation.digestOf crypto.hash codec b) : a = b := by
  have := congrArg codec.dec he
  simp only [EphemeralVoteImplementation.digestOf, stepsInv codec h,
    Option.some.injEq, EphemeralVoteImplementation.Message.rawDigest.injEq]
    at this
  exact EphemeralVoteImplementation.digestKey_inj (fun _ _ e => crypto.hash_injective e) this

theorem digestOf_inj' {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h : Codec.Invertible codec) {v : ViewValue} {b : Runtime.Message}
    (he : EphemeralVoteImplementation.voteData crypto.hash codec v =
      EphemeralVoteImplementation.digestOf crypto.hash codec b) :
    codec.enc (.rawVote v) = b :=
  digestOf_inj crypto codec h
    ((EphemeralVoteImplementation.voteData_eq_digestOf (stepsInv codec h) v).symm.trans he)

def AllVotersVerified {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (cert : EphemeralVoteImplementation.Certificate) : Prop :=
  let honest := EnumeratedNetwork.honestNodes st.nodes
  let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
  ∀ i : Nat, i < cert.voters.length →
    verify cert.voters[i]!.1
      (EphemeralVoteImplementation.digestOf crypto.hash codec cert.votedata)
      cert.voters[i]!.2 () = true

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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (cert : EphemeralVoteImplementation.Certificate)
    (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (hsv : SignedVotesInvar st)
    (h4 : AllVotersVerified crypto codec st cert) (i : Nat) (hi : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome = true)
    (hv : i ∈ EphemeralVoteImplementation.voterIDs cert.voters) :
    (sendOf crypto codec st i st.nodes[i]!.get!).isSome = true ∧
    codec.dec cert.votedata =
      some (.rawVote (sendOf crypto codec st i st.nodes[i]!.get!).get!) := by
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hv
  obtain ⟨k, hk, hki⟩ := hv
  have hver := h4 k hk
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq, hki] at hver
  have hhon : (EnumeratedNetwork.honestNodes st.nodes)[i]! = true := by
    rw [← convert_seqHonest st.nodes i hi, stepsSeqHonestAt st.nodes i hi, hs]
  have hmem := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hi, hhon⟩
  obtain ⟨hsend, hmsg⟩ :=
    signed_sendOf crypto (addr := addr) codec st
      ⟨i, EphemeralVoteImplementation.digestOf crypto.hash codec cert.votedata⟩
      h1 h2.1 h2.2.1 hsv hmem ⟨hi, hs⟩
  refine ⟨hsend, ?_⟩
  simp only at hmsg
  rw [← digestOf_inj' crypto codec h1 hmsg.symm]
  exact stepsInv codec h1 _

theorem ndDSendsAt {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (i : Nat) (hi : i < st.nodes.length) : (AbstractEphemeralVote.nodesSends
        (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st))[i]! =
      if st.nodes[i]!.isSome =
        true then sendOf crypto codec st i st.nodes[i]!.get! else none := by
  rw [nodesSends_at _ i (by rw [interp_nodes_length]; exact hi)]
  have h := interp_nodesAt crypto codec cparams st i
  rw [h.1]
  split
  · rename_i hs; rw [h.2 hs]; rfl
  · rfl

theorem ndDSeqHonestInterp {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature)) :
    AbstractEphemeralVote.seqHonest
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)
      = AbstractEphemeralVote.seqHonest st.nodes := by
  have hl := interp_nodes_length crypto codec cparams st
  apply List.ext_getElem
  · simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes, hl]
  · intro i h h'
    have hi : i < st.nodes.length := by
      simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes] using h'
    have := (interp_nodesAt crypto codec cparams st i).1
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at this
    simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes] using this

theorem certificate_matches_global_send {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (cert : EphemeralVoteImplementation.Certificate)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hsv : SignedVotesInvar st) (h3 : Quorum.supermajority st.nodes.length
      (Partition.count (voterPartition st.nodes.length cert.voters)) = true)
    (h4 : AllVotersVerified crypto codec st cert) :
    (codec.dec cert.votedata).isSome = true ∧ (match
        (codec.dec cert.votedata).get! with | .rawVote .. =>
                                             True | _ => False) ∧
    (let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st;
      (AbstractEphemeralVote.computeSend ast.nodes).isSome = true) ∧
    (let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st; (match
        (codec.dec cert.votedata).get! with | .rawVote val =>
                                             val | _ => default) =
        (AbstractEphemeralVote.computeSend ast.nodes).get!) := by
  set n := st.nodes.length with hn
  set hpart := AbstractEphemeralVote.seqHonest st.nodes with hhpart
  set vpart := voterPartition n cert.voters with hvpart
  have hlh : hpart.length = n := by
    simp [hhpart, AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes, hn]
  have hlv : vpart.length = n := by simp [hvpart, voterPartition]
  have hlh' : (AbstractEphemeralVote.seqHonest st.nodes).length = n := hlh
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
        (sendOf crypto codec st i st.nodes[i]!.get!).isSome = true ∧
      codec.dec cert.votedata =
        some (.rawVote (sendOf crypto codec st i st.nodes[i]!.get!).get!) := by
    intro i hi hb
    simp
      only [hhvp, Partition.and_eq (show hpart.length = vpart.length by omega),
      List.getElem_zipWith, Bool.and_eq_true] at hb
    have hin : i < n := by omega
    have hs : st.nodes[i]!.isSome = true := by
      rw [← stepsSeqHonestAt st.nodes i hin, getElem!_pos _ i (by omega)]; exact
          hb.1
    have hv : i ∈ EphemeralVoteImplementation.voterIDs cert.voters := by
      have := stepsVoterPartitionAt n cert.voters i hin
      rw [getElem!_pos _ i (by omega)] at this
      have h' := hb.2
      simp only [hvpart] at h'
      rw [this] at h'
      simpa using h'
    exact ⟨hin, hs, ndDHonestVoter crypto (addr := addr) codec cparams st cert h1 h2 hsv
        h4 i hin hs hv⟩
  have hpos : Partition.count hvp > 0 := by omega
  obtain ⟨id0, hid0, hb0⟩ := (Partition.count1 hvp).1 hpos
  obtain ⟨hid0n, hs0, hsend0, hdec0⟩ := hboth id0 hid0 hb0
  set val := (sendOf crypto codec st id0 st.nodes[id0]!.get!).get! with hval
  set ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
    (interpretNode crypto) st
    with hast
  have hastn :
      ast.nodes = ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st :=
      rfl
  set asends := AbstractEphemeralVote.nodesSends ast.nodes with hasends
  have hlas : asends.length = n := by
    simp [hasends, AbstractEphemeralVote.nodesSends, hastn,
        interp_nodes_length, hn]
  have hsendsAt : ∀ i, i < n → asends[i]! =
      if st.nodes[i]!.isSome =
        true then (sendOf crypto codec st i st.nodes[i]!.get!) else none := by
    intro i hi; rw [hasends, hastn]; exact ndDSendsAt crypto codec cparams st i hi
  have hs0' : asends[id0]! = some val := by
    rw [hsendsAt id0 hid0n]; simp only [hs0, ↓reduceIte, hval]
    exact (Option.some_get! _ hsend0).symm
  set mtch := SpecLibrary.seqMatch asends asends[id0]! with hmtch
  have hlm : mtch.length = n := by simp [hmtch, SpecLibrary.seqMatch, hlas]
  have hsub : Partition.sub_ hvp mtch = true := by
    rw [Partition.sub_iff]
    refine ⟨by omega, fun i hi hi' hb => ?_⟩
    obtain ⟨hin, hs, hsend, hdec⟩ := hboth i hi hb
    have heq : (sendOf crypto codec st i st.nodes[i]!.get!).get! = val := by
      rw [hdec0] at hdec
      simp only [Option.some.injEq,
          EphemeralVoteImplementation.Message.rawVote.injEq] at hdec
      exact hdec.symm
    have key : asends[i]! = asends[id0]! := by
      rw [hsendsAt i hin, hs0', ← heq]; simp only [hs, ↓reduceIte]
      exact (Option.some_get! _ hsend).symm
    rw [getElem!_pos asends i (by omega)] at key
    simpa [hmtch, SpecLibrary.seqMatch] using key
  have hle := Partition.less_eq _ _ hsub
  have hhon : AbstractEphemeralVote.seqHonest ast.nodes = hpart := by
    rw [hastn, hhpart]; exact ndDSeqHonestInterp crypto codec cparams st
  have hmaj : Quorum.majority
      (Partition.count (AbstractEphemeralVote.seqHonest ast.nodes))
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
  · show (AbstractEphemeralVote.computeSend ast.nodes).isSome = true
    rw [hcs]; rfl
  · show _ = (AbstractEphemeralVote.computeSend ast.nodes).get!
    rw [hcs, hdec0]; rfl

theorem ndDVlist {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (h2 : Invar crypto addr codec cparams st) (dest : Nat)
    (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) (data : Runtime.Message) :
    let node := st.nodes[dest]!.get!
    let vlist := if h : data ∈ node.voters then node.voters.get data h else []
    Partition.count (voterPartition st.nodes.length vlist) = vlist.length ∧
    EphemeralVoteImplementation.voterIDs vlist ⊆ node.votes.keys ∧
    (∀ i : Nat, i < vlist.length →
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        vlist[i]!.1 data
        vlist[i]!.2 () = true ∧ vlist[i]!.1 < st.nodes.length) := by
  intro node vlist
  obtain ⟨_, _, _, _, _, _, _, hcoll, _⟩ := h2.1 dest ⟨hd, hs⟩
  by_cases hm : data ∈ node.voters
  · have hvl : vlist = node.voters.get! data := by
      simp only [vlist, hm, ↓reduceDIte]; exact Dafny.Map.get_eq_get! _ _ hm
    obtain ⟨hsub, hcnt, hvinv⟩ := hcoll data hm
    rw [hvl]
    exact ⟨hcnt, hsub, fun i hi => hvinv i hi⟩
  · have hvl : vlist = [] := by simp only [vlist, hm, ↓reduceDIte]
    rw [hvl]
    refine
        ⟨?_, fun x hx => by simp [EphemeralVoteImplementation.voterIDs]
                             at hx, fun i hi => by simp at hi⟩
    rw [voterPartitionCount]; simp [EphemeralVoteImplementation.voterIDs]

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

theorem ndDVerifyAppend
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (verify : Verifier) (hash : Runtime.Hasher) (n : Nat)
    (data : Runtime.Message)
    (vlist : List (NodeID × Signature)) (src : NodeID)
    (sig : Signature) (val : ViewValue)
    (hvl : Partition.count (voterPartition n vlist) = vlist.length)
    (hsrcv : src ∉ EphemeralVoteImplementation.voterIDs vlist)
    (hinv : ∀ i : Nat, i < vlist.length →
      verify vlist[i]!.1 (EphemeralVoteImplementation.digestOf hash codec data)
        vlist[i]!.2 () = true ∧ vlist[i]!.1 < n)
    (hsrc : src < n)
    (hver : verify src (EphemeralVoteImplementation.digestOf hash codec data)
      sig () = true)
    (hsm : Quorum.supermajority n (vlist.length + 1) = true)
    (hv : codec.dec data = some (.rawVote val)) :
    EphemeralVoteImplementation.verifyCertificate codec verify hash n
      { votedata := data, voters := vlist ++ [(src, sig)] } () = some val := by
  have hcnt := increment_voterPartition n vlist src sig hsrcv hsrc
  have hb : Partition.count (voterPartition n (vlist ++ [(src, sig)])) ≤
      (EphemeralVoteImplementation.voterIDs (vlist ++ [(src, sig)])).card := by
    rw [voterPartitionCount]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have hsm' : Quorum.supermajority n
      (EphemeralVoteImplementation.voterIDs (vlist ++ [(src, sig)])).card =
        true := by
    simp only [Quorum.supermajority, decide_eq_true_eq] at hsm ⊢
    omega
  have hids : EphemeralVoteImplementation.checkCertificateVoterIDs n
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
      (EphemeralVoteImplementation.asyncVerifyCertificateSigs
      codec verify hash { votedata := data, voters := vlist ++ [(src, sig)] }) () =
        true := by
    rw [ndDFutureAllTrueIff]
    intro i hi
    have hi' : i < (vlist ++ [(src, sig)]).length := by
      simpa [EphemeralVoteImplementation.asyncVerifyCertificateSigs] using hi
    have he :
        (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec verify
        hash { votedata := data, voters := vlist ++ [(src, sig)] })[i] =
        verify (vlist ++ [(src, sig)])[i].1
          (EphemeralVoteImplementation.digestOf hash codec data)
          (vlist ++ [(src, sig)])[i].2 := by
      simp [EphemeralVoteImplementation.asyncVerifyCertificateSigs]
    rw [he]
    by_cases hil : i < vlist.length
    · simp only [List.getElem_append_left hil]
      have := (hinv i hil).1
      rwa [getElem!_pos vlist i hil] at this
    · simp only [List.getElem_append_right (Nat.le_of_not_lt hil)]
      simpa [show i - vlist.length = 0 by simp at hi'; omega] using hver
  simp only [EphemeralVoteImplementation.verifyCertificate, hsm',
    hids, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hv, hall, RuntimeLibrary.futureSome]

theorem preimage_voteData {LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySig) (dg : Runtime.Message)
    (v : ViewValue) (hdig : EphemeralVoteImplementation.DigOk hash codec node)
    (hp : EphemeralVoteImplementation.preimage hash codec node dg = some v) :
    EphemeralVoteImplementation.voteData hash codec v = dg := by
  rw [EphemeralVoteImplementation.preimage_eq_spec hdig] at hp
  simp only [EphemeralVoteImplementation.preimageSpec,
    EphemeralVoteImplementation.preimageSpec.viaProof] at hp
  split at hp
  · split at hp
    · rename_i h; simp only [Option.some.injEq] at hp; subst hp
      simpa using h
    · split at hp
      · split at hp
        · rename_i h; simp only [Option.some.injEq] at hp; subst hp
          simpa using h
        · simp at hp
      · simp at hp
  · split at hp
    · split at hp
      · rename_i h; simp only [Option.some.injEq] at hp; subst hp
        simpa using h
      · simp at hp
    · simp at hp

theorem voteRaw_of_voteData {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h1 : Codec.Invertible codec) {dg d : Runtime.Message} {v : ViewValue}
    (hdg : EphemeralVoteImplementation.voteData crypto.hash codec v = dg)
    (_hv : codec.dec dg = some (.rawDigest d)) :
    voteRaw crypto codec dg d = codec.enc (.rawVote v) ∧
      rawValue codec (voteRaw crypto codec dg d) = v ∧
      EphemeralVoteImplementation.digestOf crypto.hash codec
        (voteRaw crypto codec dg d) = dg := by
  have hdo : EphemeralVoteImplementation.digestOf crypto.hash codec
      (codec.enc (.rawVote v)) = dg := by
    rw [← hdg, EphemeralVoteImplementation.voteData_eq_digestOf
      (stepsInv codec h1)]
  have hex : ∃ raw, EphemeralVoteImplementation.digestOf crypto.hash codec raw
      = dg := ⟨_, hdo⟩
  have hr : voteRaw crypto codec dg d = codec.enc (.rawVote v) := by
    simp only [voteRaw, hex, ↓reduceDIte]
    exact digestOf_inj crypto codec h1 ((Classical.choose_spec hex).trans hdo.symm)
  refine ⟨hr, ?_, ?_⟩
  · rw [hr]; simp [rawValue, stepsInv codec h1]
  · rw [hr]; exact hdo

theorem digestOf_voteRaw {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h1 : Codec.Invertible codec) {dg d : Runtime.Message} {v : ViewValue}
    (hr : voteRaw crypto codec dg d = codec.enc (.rawVote v)) :
    EphemeralVoteImplementation.digestOf crypto.hash codec
      (voteRaw crypto codec dg d) = dg := by
  by_cases hex : ∃ raw, EphemeralVoteImplementation.digestOf crypto.hash codec
      raw = dg
  · simp only [voteRaw, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  · exfalso
    simp only [voteRaw, hex, ↓reduceDIte] at hr
    have := congrArg codec.dec hr
    simp [stepsInv codec h1] at this

theorem preimage_none_of_raw {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h1 : Codec.Invertible codec) {LazySig : Type}
    (node : EphemeralVoteImplementation.Node LazySig) (raw : Runtime.Message)
    (hdig : EphemeralVoteImplementation.DigOk crypto.hash codec node)
    (hraw : ∀ v, raw ≠ codec.enc (.rawVote v)) :
    EphemeralVoteImplementation.preimage crypto.hash codec node
      (EphemeralVoteImplementation.digestOf crypto.hash codec raw) = none := by
  cases hp : EphemeralVoteImplementation.preimage crypto.hash codec node
      (EphemeralVoteImplementation.digestOf crypto.hash codec raw) with
  | none => rfl
  | some v =>
    exfalso
    have := preimage_voteData _ _ _ _ _ hdig hp
    exact hraw v (digestOf_inj' crypto codec h1 this).symm

theorem ndDNewCert {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) (src : NodeID) (raw : Runtime.Message)
    (sigs : List Signature)
    (hnv : src ∉ st.nodes[dest]!.get!.votes) (hsz : src < st.nodes.length)
    (hlen : sigs.length = 1)
    (hver : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed src
      (EphemeralVoteImplementation.digestOf crypto.hash codec raw) sigs[0]! () =
        true) :
    let data := EphemeralVoteImplementation.digestOf crypto.hash codec raw
    voteNewCertificate crypto codec (interpretPrivate st) dest src raw sigs =
      if Quorum.supermajority st.nodes.length
          ((if h : data ∈ st.nodes[dest]!.get!.voters then
            st.nodes[dest]!.get!.voters.get data h else []).length + 1) =
                true ∧
          (EphemeralVoteImplementation.preimage crypto.hash codec
            st.nodes[dest]!.get! data).isSome = true then
        (if h : data ∈ st.nodes[dest]!.get!.voters then
            st.nodes[dest]!.get!.voters.get data h else []) ++ [(src, sigs[0]!)]
      else [] := by
  intro data
  have hv' : EnumeratedNetwork.verify crypto (AbstractEphemeralVote.seqHonest st.nodes)
      st.sched.signed src
        (EphemeralVoteImplementation.digestOf crypto.hash codec raw) sigs[0]! () =
          true := hver
  simp only [voteNewCertificate, voteNewCertificateHelper,
    interpretPrivate, hd, hs, hlen,
    and_self, ↓reduceIte, hnv, not_false_eq_true, hsz, hv', true_and]
  rfl

def ndDIH (st : EphemeralNetwork.State) (r : Bool)
    (node : EphemeralVoteImplementation.Node LazySignature) :
    AbstractEphemeralVote.Node :=
  { vproof := node.vproof, send := node.send,
    recv := if node.cert.isSome then
        some (({ view := (interpretParams st.nodes).view,
                  votedata := node.cert.get!.1.votedata,
                  voters := node.cert.get!.1.voters } : ValueCertificate),
          node.cert.get!.2)
      else none,
    retired := r }

theorem ndDRecv {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (dest : Nat) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true)
    (hspi : SendProofInvar st.nodes) (hsv : SignedVotesInvar st) (r : Bool)
    (msg : Runtime.Message) (sigs : List Signature)
    (src : NodeID) (dg d : Runtime.Message) (proof : Option ViewProof)
    (hdecm : decodeVoteAnyway crypto codec msg sigs =
      some { src := src, val := rawValue codec (voteRaw crypto codec dg d),
             raw := voteRaw crypto codec dg d, proof := proof })
    (hnv : src ∉ st.nodes[dest]!.get!.votes) (hsz : src < st.nodes.length)
    (hlen : sigs.length = 1) (hv : codec.dec dg = some (.rawDigest d))
    (hver : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed src dg sigs[0]! () = true)
    (pf : EphemeralVoteAPI.CheckViewProofQ)
    (hacc : AbstractEphemeralVote.AcceptVoteHelper codec pf
      (validator crypto codec) (interpretPrivate st) st.nodes.length
        (ndDIH st r st.nodes[dest]!.get!) dest
      msg sigs)
    (vlist : List (NodeID × Signature))
    (hvdef : vlist = if h : dg ∈ st.nodes[dest]!.get!.voters then
      st.nodes[dest]!.get!.voters.get dg h else []) :
    (Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
        st.nodes[dest]!.get!.cert = none ∧
        st.nodes[dest]!.get!.vproof.isSome = true ∧
        (EphemeralVoteImplementation.preimage crypto.hash codec
          st.nodes[dest]!.get! dg).isSome = true →
      ¬ RetiredOf crypto codec st dest st.nodes[dest]!.get! →
      AbstractEphemeralVote.AcceptCertificateHelper codec pf
        (validator crypto codec) (interpretPrivate st)
        (AbstractEphemeralVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
              (interpretNode crypto) st).nodes)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs ∧
      privateCheckCertificate crypto codec (interpretPrivate st)
        { view := (interpretParams st.nodes).view,
          votedata := voteRaw crypto codec dg d,
          voters := voteNewCertificate crypto codec (interpretPrivate st) dest
            src (voteRaw crypto codec dg d) sigs } =
        some (rawValue codec (voteRaw crypto codec dg d)) ∧
      voteNewCertificate crypto codec (interpretPrivate st) dest src
          (voteRaw crypto codec dg d) sigs =
        vlist ++ [(src, sigs[0]!)]) ∧
    (AbstractEphemeralVote.AcceptCertificateHelper codec pf
        (validator crypto codec) (interpretPrivate st)
        (AbstractEphemeralVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
              (interpretNode crypto) st).nodes)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs →
      Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
        st.nodes[dest]!.get!.cert = none ∧
        st.nodes[dest]!.get!.vproof.isSome = true ∧
        (EphemeralVoteImplementation.preimage crypto.hash codec
          st.nodes[dest]!.get! dg).isSome = true) := by
  obtain ⟨hvl, hsub, hvinv⟩ :=
      ndDVlist crypto (addr := addr) codec cparams st h2 dest hd hs dg
  simp only [← hvdef] at hvl hsub hvinv
  have hsrcv : src ∉ EphemeralVoteImplementation.voterIDs vlist := fun hm =>
    hnv ((Dafny.Map.mem_keys _ _).1 (hsub hm))
  obtain ⟨_, hsize, _, hvp0, _, _, _, _, hdg0, _⟩ := h2.1 dest ⟨hd, hs⟩
  set node := st.nodes[dest]!.get! with hnode
  set raw := voteRaw crypto codec dg d with hrawdef
  constructor
  · rintro ⟨hsm, hcn, hvp, hpre⟩ hnret
    obtain ⟨v, hpv⟩ := Option.isSome_iff_exists.1 hpre
    have hvd := preimage_voteData _ _ _ _ _ hdg0 hpv
    obtain ⟨hr, hval, hdig⟩ := voteRaw_of_voteData crypto codec h1 hvd hv
    rw [← hrawdef] at hr hval hdig
    have hnc := ndDNewCert crypto codec st dest hd hs src raw sigs hnv hsz hlen
      (by rw [hdig]; exact hver)
    simp only [hdig, ← hnode, ← hvdef] at hnc
    have hnc' :
        voteNewCertificate crypto codec (interpretPrivate st) dest src raw sigs =
        vlist ++ [(src, sigs[0]!)] := by
          rw [hnc, ite_eq_left ⟨hsm, hpre⟩]
    have hcnt : Partition.count
        (voterPartition st.nodes.length (vlist ++ [(src, sigs[0]!)])) =
        vlist.length + 1 := by
      rw [increment_voterPartition _ _ _ _ hsrcv hsz, hvl]
    have hall : AllVotersVerified crypto codec st
        { votedata := raw, voters := vlist ++ [(src, sigs[0]!)] } := by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      simp only [hdig]
      by_cases hil : i < vlist.length
      · have := (hvinv i hil).1
        rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil]
        rwa [getElem!_pos vlist i hil] at this
      · rw [getElem!_pos _ i (by simp; omega),
            List.getElem_append_right (by omega)]
        simpa [show i - vlist.length = 0 by omega] using hver
    obtain ⟨_, _, hcs, hcv⟩ :=
      certificate_matches_global_send crypto (addr := addr) codec cparams st
      { votedata := raw, voters := vlist ++ [(src, sigs[0]!)] } h1 h2 hsv
      (by rw [hcnt]; exact hsm) hall
    have hdr : codec.dec raw = some (.rawVote v) := by
      rw [hr]; exact stepsInv codec h1 _
    simp only [hdr, Option.get!_some] at hcv
    refine ⟨⟨hcs, hacc, hvp, ?_, ?_⟩, ?_, hnc'⟩
    · simp only [ndDIH, hcn, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Option.isNone_none]
    · simp only [validator, hdecm, Option.get!_some, hnc']
      exact ⟨by simp, by rw [hval]; exact hcv⟩
    · have hver2 : EphemeralVoteImplementation.verifyCertificate codec
          (EnumeratedNetwork.verify crypto (AbstractEphemeralVote.seqHonest st.nodes)
              st.sched.signed) crypto.hash
          st.nodes.length
            { votedata := raw, voters := vlist ++ [(src, sigs[0]!)] } () =
          some v :=
        ndDVerifyAppend codec _ _ _ raw vlist src _ v hvl hsrcv
          (fun i hi => by rw [hdig]; exact hvinv i hi) hsz
          (by rw [hdig]; exact hver) hsm hdr
      rw [hnc', hval]
      simp only [privateCheckCertificate, interpretPrivate, ne_eq,
        not_true_eq_false, ↓reduceIte]
      exact hver2
  · rintro ⟨_, _, hvq, hrn, hgt, _⟩
    simp only [validator, hdecm, Option.get!_some] at hgt
    simp only [voteNewCertificate, voteNewCertificateHelper,
      interpretPrivate, hd, hs, hlen, and_self, ↓reduceIte] at hgt
    obtain ⟨hc2, -⟩ := ite_ne_right_iff.1 (List.ne_nil_of_length_pos hgt)
    · obtain ⟨_, _, _, hsm, hpre⟩ := hc2
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hpre
      have hraw : raw = codec.enc (.rawVote v') :=
        (digestOf_inj' crypto codec h1 (preimage_voteData _ _ _ _ _ hdg0 hv')).symm
      have hdig := digestOf_voteRaw crypto codec h1 hraw
      rw [← hrawdef] at hdig
      simp only [hdig, ← hnode, ← hvdef] at hsm hpre
      refine ⟨hsm, ?_, by simpa [ndDIH] using hvq, hpre⟩
      cases hc : node.cert with
      | none => rfl
      | some c => simp [ndDIH, hc] at hrn

theorem ndDHandleMsg (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : SNode)
    (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Signature)
    (hevt : rt.evt = .message msg sigs) (hr : rt.ctx.retire () = false) :
    let r := (EphemeralVoteImplementation.handleHelper codec node rt).1
    let pnv := EphemeralVoteImplementation.processNewVote codec
      node rt.sys.verify rt.sys.hash
      (.message msg sigs) (EphemeralVoteAPI.checkViewProof rt.ctx.unseal_)
    (pnv = none ∧ r.vproof = node.vproof ∧ r.send = node.send ∧
        r.cert = node.cert) ∨
    (∃ src data proof val, pnv.isSome = true ∧ codec.dec msg =
      some (.vote src data proof) ∧
      src ∉ node.votes ∧ src < node.params.size ∧ sigs.length = 1 ∧
      codec.dec data = some (.rawDigest val) ∧
        rt.sys.verify src data sigs[0]! () = true ∧
      (node.vproof.isNone = true → proof.isSome = true ∧
        (rt.ctx.unseal_ proof.get! ()).isSome = true) ∧
      r.vproof = (if node.vproof.isSome then node.vproof else
        some (proof.get!, (rt.ctx.unseal_ proof.get! ()).get!.1,
          (rt.ctx.unseal_ proof.get! ()).get!.2)) ∧
      r.send = node.send ∧
      r.cert = (if Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, sigs[0]!)]).length = true ∧ node.cert.isNone = true ∧
            node.vproof.isSome = true ∧
            (EphemeralVoteImplementation.preimage rt.sys.hash codec node
              data).isSome = true then
        some ({ votedata := codec.enc (.rawVote
                  (EphemeralVoteImplementation.preimage rt.sys.hash codec node
                    data).get!),
                voters := (if h :
                  data ∈ node.voters then node.voters.get data h else []) ++
                  [(src, sigs[0]!)] },
              (EphemeralVoteImplementation.preimage rt.sys.hash codec node
                data).get!)
        else node.cert)) := by
  rw [stepsHandleActive codec node rt hr]
  intro r pnv
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp only [r, pnv, EphemeralVoteImplementation.processNewVote,
    EphemeralVoteImplementation.processNewVoteHelper]
  cases hd : codec.dec msg with
  | none => left; simp [EphemeralVoteImplementation.handleActive, hd]
  | some m =>
    cases m with
    | rawVote => left; simp [EphemeralVoteImplementation.handleActive, hd]
    | rawDigest => left; simp [EphemeralVoteImplementation.handleActive, hd]
    | retry =>
      left; simp only [EphemeralVoteImplementation.handleActive, hd]; split <;>
          simp
    | vote src data proof =>
      by_cases c1 : src ∈ node.votes
      · left; simp [EphemeralVoteImplementation.handleActive, hd, c1]
      by_cases c2 : src ≥ node.params.size
      · left; simp [EphemeralVoteImplementation.handleActive, hd, c1, c2]
      by_cases c3 : sigs.length ≠ 1
      · left; simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3]
      by_cases c4 : (node.vproof.isNone && proof.isNone) = true
      · left
        rw [active_early codec node _ rfl hd c1 c2 c3 c4]
        by_cases hk : (ctx.hold () && EphemeralVoteImplementation.earlyKeep
            codec node src data sigs[0]! sys.verify) = true
        · rw [ite_eq_left hk]; simp [c1, c2, c3, c4]
        · rw [ite_eq_right hk]; simp [c1, c2, c3, c4]
      by_cases c5 : node.cert.isSome = true
      · left; simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3,
            c4, c5]
      cases hv : codec.dec data with
      | none =>
         left; simp [EphemeralVoteImplementation.handleActive, hd, c1,
          c2, c3, c4, c5, hv]
      | some m' =>
        cases m' with
        | vote =>
           left; simp [EphemeralVoteImplementation.handleActive, hd, c1,
            c2, c3, c4, c5, hv]
        | retry =>
           left; simp [EphemeralVoteImplementation.handleActive, hd, c1,
            c2, c3, c4, c5, hv]
        | rawVote =>
           left; simp [EphemeralVoteImplementation.handleActive, hd, c1,
            c2, c3, c4, c5, hv]
        | rawDigest val =>
          have c2' : src < node.params.size := by unfold NodeID at *; omega
          have c3' : sigs.length = 1 := by simpa using c3
          have hsg : sigs[0]! = sigs[0]?.getD default := by simp
          have c5' : node.cert = none := by simpa using c5
          by_cases hvp : node.vproof.isSome = true
          · by_cases hok : sys.verify src data sigs[0]! () = true
            · right
              have hok2 := hok; rw [hsg] at hok2
              refine ⟨src, data, proof, val, ?_, rfl, c1, c2', c3',
                  hv, hok, ?_, ?_⟩
              · simp [c1, c2, c3, c4, c5, hv, hok2, hvp,
                    RuntimeLibrary.futureTrue]
              · intro h; cases hq : node.vproof <;> simp_all
              · simp only [EphemeralVoteImplementation.handleActive, hd, c1,
                  c2, c3, c4, c5, hv, hok, hvp, Bool.false_eq_true, ↓reduceIte,
                    RuntimeLibrary.futureTrue,
                  Bool.and_true, Bool.and_eq_true]
                split_ifs <;> simp_all
            · left
              rw [hsg] at hok
              simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3,
                  c4, c5, hv, hok, hvp]
          · have hpr : proof.isSome = true := by cases proof <;> simp_all
            by_cases hok : sys.verify src data sigs[0]! () = true ∧
                (ctx.unseal_ proof.get! ()).isSome = true
            · right
              have hok2 := hok.1; rw [hsg] at hok2
              refine ⟨src, data, proof, val, ?_, rfl, c1, c2', c3', hv, hok.1,
                  fun _ => ⟨hpr, hok.2⟩, ?_⟩
              · simp [c1, c2, c3, c4, c5, hv, hok, hok2, hvp,
                  EphemeralVoteAPI.checkViewProof,
                  RuntimeLibrary.futureOptionBool]
              · simp only [EphemeralVoteImplementation.handleActive, hd, c1,
                  c2, c3, c4, c5, hv, hok, hvp, Bool.false_eq_true, ↓reduceIte,
                    RuntimeLibrary.futureOptionBool,
                  Bool.and_true, Bool.and_eq_true]
                split_ifs <;> simp_all
            · left
              rw [not_and_or, hsg] at hok
              rcases hok with hok | hok <;>
                simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3,
                                     c4, c5, hv, hok, hvp,
                  EphemeralVoteAPI.checkViewProof,
                    RuntimeLibrary.futureOptionBool]

theorem ndDCore {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (r : Bool) (hr : ctx.retire () = false)
    (abs : AbstractEphemeralVote.ExtraTransition Private) (hcx : CtxOk crypto codec st)
    (hlatch : RetiredOf crypto codec st dest st.nodes[dest]!.get! →
      (EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.send =
          st.nodes[dest]!.get!.send →
      (EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.cert.isNone =
          true) : ndDIH st r (EphemeralVoteImplementation.handleHelper codec
      st.nodes[dest]!.get! (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 =
    AbstractEphemeralVote.nextNodeActive (validator crypto codec) crypto codec
      (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
            (interpretNode crypto) st).nodes)
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).extra
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).nodes.length
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).time { base := .local_ dest ctx l, abs := abs }
      (ndDIH st r st.nodes[dest]!.get!) := by
  have hRet : ¬ AbstractEphemeralVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).time
      ({ base := .local_ dest ctx l, abs := abs } :
          AbstractEphemeralVote.Transition Private Nonce) := by
    simp [AbstractEphemeralVote.Retiring, hr]
  set node := st.nodes[dest]!.get! with hnode
  cases l with
  | interrupt =>
    cases hc : ctx.interrupt () with
    | wake proof val ocert =>
      cases hv : node.vproof <;>
      simp [AbstractEphemeralVote.nextNodeActive, hRet,
        AbstractEphemeralVote.InterruptWakeOk,
        AbstractEphemeralVote.InterruptSendOk,
          AbstractEphemeralVote.MessageVoteDormantOk,
        EnumeratedNetwork.transitionEvent, EphemeralVoteImplementation.handleHelper,
        EphemeralVoteImplementation.handleActive, hr, stepRt, hc, hv,
        Runtime.Input.atNodes,
        ndDIH]
    | send val proof =>
      cases hv : node.send <;>
      simp [AbstractEphemeralVote.nextNodeActive, hRet,
        AbstractEphemeralVote.InterruptWakeOk,
        AbstractEphemeralVote.InterruptSendOk,
          AbstractEphemeralVote.MessageVoteDormantOk,
        EnumeratedNetwork.transitionEvent, EphemeralVoteImplementation.handleHelper,
        EphemeralVoteImplementation.handleActive, hr, stepRt, hc, hv,
        Runtime.Input.atNodes,
        ndDIH]
    | noop =>
      simp [AbstractEphemeralVote.nextNodeActive, hRet,
        AbstractEphemeralVote.InterruptWakeOk,
        AbstractEphemeralVote.InterruptSendOk,
          AbstractEphemeralVote.MessageVoteDormantOk,
        EnumeratedNetwork.transitionEvent, EphemeralVoteImplementation.handleHelper,
        EphemeralVoteImplementation.handleActive, hr, stepRt, hc,
        Runtime.Input.atNodes,
        ndDIH]
  | timeout time =>
    simp [AbstractEphemeralVote.nextNodeActive, hRet,
      AbstractEphemeralVote.InterruptWakeOk,
      AbstractEphemeralVote.InterruptSendOk,
        AbstractEphemeralVote.MessageVoteDormantOk,
      EnumeratedNetwork.transitionEvent, EphemeralVoteImplementation.handleHelper,
        EphemeralVoteImplementation.handleActive, hr, stepRt,
        Runtime.Input.atNodes,
      ndDIH]
  | message created src msg presigs =>
    have hW : ¬ AbstractEphemeralVote.InterruptWakeOk (ndDIH st r node)
        ({ base := .local_ dest ctx (.message created src msg presigs), abs :=
            abs } :
          AbstractEphemeralVote.Transition Private Nonce) := by
      simp [AbstractEphemeralVote.InterruptWakeOk]
    have hS : ¬ AbstractEphemeralVote.InterruptSendOk (ndDIH st r node)
        ({ base := .local_ dest ctx (.message created src msg presigs), abs :=
            abs } :
          AbstractEphemeralVote.Transition Private Nonce) := by
      simp [AbstractEphemeralVote.InterruptSendOk]
    simp only [AbstractEphemeralVote.nextNodeActive, hRet, hW, hS, ite_false,
               EnumeratedNetwork.transitionEvent]
    set sigs := EnumeratedNetwork.signMessages crypto presigs src with hsigs
    set rt :=
      stepRt crypto st (.local_ dest ctx (.message created src msg presigs))
      dest ctx
      with hrt
    have hevt : rt.evt = .message msg sigs := by
      simp [hrt, stepRt, Runtime.Input.atNodes, EnumeratedNetwork.transitionEvent, hsigs]
    obtain ⟨_, _, _, hctx, _⟩ := stepRt_facts crypto st
        (.local_ dest ctx (.message created src msg presigs)) dest ctx
    obtain ⟨_, hsize, _, _, _, _, _, _, hdg0, hdir⟩ := h2.1 dest ⟨hd, hs⟩
    have hverify := (stepRt_node crypto (addr := addr) st
        (.local_ dest ctx (.message created src msg presigs)) dest ctx hdir
        hsize).2
    rw [← hrt] at hverify hctx
    rw [← hnode] at hsize
    have hvlt : ∀ s d sig, s < node.params.size → rt.sys.verify s d sig =
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
          s d sig := fun s d sig hs' => by
      have hlen' : (EnumeratedNetwork.honestNodes st.nodes).length = st.nodes.length := by
        simp [EnumeratedNetwork.honestNodes]
      rw [hverify, EnumeratedNetwork.nodeVerify_of_lt crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (src := s)
        (by rw [hlen', ← hsize]; exact hs')]
    have hhash : rt.sys.hash = crypto.hash := by rw [hrt]; rfl
    have hpv : ∀ ev chk, EphemeralVoteImplementation.processNewVote codec
        node rt.sys.verify rt.sys.hash ev chk =
        EphemeralVoteImplementation.processNewVote codec node
          (EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed) crypto.hash ev chk := fun ev chk => by
      rw [hhash]; exact processNewVoteHelper_verify_lt chk codec node _ _ _ ev hvlt
    have hexl : (ProofBuilder.interpretStateExtra codec cparams
        (interpretExtra crypto) (interpretNode crypto) st).nodes.length = st.nodes.length :=
          interp_nodes_length crypto codec cparams st
    rw [hexl]
    have hrt : rt.ctx.retire () = false := by rw [hctx]; exact hr
    rcases ndDHandleMsg codec node rt msg sigs hevt
        hrt with ⟨hpnv, hvp', hsend', hcert'⟩ |
      ⟨vsrc, data, proof, val, hpnv, hd', hnv, hsz, hlen, hv, hok, hvpc, hvp',
          hsend', hcert'⟩
    ·
      have hD : ¬ AbstractEphemeralVote.MessageVoteDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
              (interpretNode crypto) st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs } := by
        intro hD
        simp only [AbstractEphemeralVote.MessageVoteDormantOk,
          EnumeratedNetwork.transitionEvent, AbstractEphemeralVote.AcceptVoteHelper] at hD
        obtain ⟨_, hacc, _⟩ := hD
        simp only [validator, PrivateAccept, PrivateAcceptHelper,
                   ProofBuilder.interpretStateExtra,
          interpretExtra, interpretPrivate] at hacc
        obtain ⟨_, _, hp⟩ := hacc
        rw [hpv, hctx] at hpnv
        rw [← hnode] at hp
        simp only [EphemeralBroadcastAPI.checkViewProof] at hp
        rw [hpnv] at hp
        simp at hp
      simp only [hD, ↓reduceIte]
      have hI : ndDIH st r
          (EphemeralVoteImplementation.handleHelper codec node rt).1 =
          ndDIH st r node := by
        simp only [ndDIH, hvp', hsend', hcert']
      rw [hI]
    ·
      rw [hvlt _ _ _ hsz] at hok
      rw [hpv] at hpnv
      rw [hctx] at hvpc hvp' hpnv
      have hvalid : EnumeratedNetwork.ValidSig crypto vsrc data sigs[0]! := by
        simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hok; exact hok.1
      have hdecm : decodeVoteAnyway crypto codec msg sigs =
          some { src := vsrc, val := rawValue codec (voteRaw crypto codec data val),
                 raw := voteRaw crypto codec data val, proof := proof } := by
        have hvalid' :
            EnumeratedNetwork.ValidSig crypto vsrc data (sigs[0]'(by omega)) := by
          rwa [getElem!_pos sigs 0 (by omega)] at hvalid
        simp [decodeVoteAnyway, hd', hlen, hv, hvalid']
      have hpf : EphemeralBroadcastAPI.checkViewProof ctx.unseal_ =
          EphemeralVoteAPI.checkViewProof ctx.unseal_ := rfl
      have hacc : AbstractEphemeralVote.AcceptVoteHelper codec
          (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
            (validator crypto codec)
          (interpretPrivate st) st.nodes.length (ndDIH st r node)
            dest msg sigs := by
        refine ⟨by rw [hd']; rfl, ?_, ?_, ?_⟩
        · simp only [validator, PrivateAccept, PrivateAcceptHelper,
              interpretPrivate]
          refine ⟨hd, hs, ?_⟩
          rw [← hnode, hpf]; exact hpnv
        · simp only [validator, hdecm]; rfl
        · simp only [validator, hdecm, Option.get!_some]
          refine ⟨by rw [← hsize]; exact hsz, fun hn => ?_⟩
          have hn' : node.vproof.isNone = true := by simpa [ndDIH] using hn
          obtain ⟨hp1, hp2⟩ := hvpc hn'
          exact ⟨hp1, by simpa [EphemeralBroadcastAPI.checkViewProof,
            EphemeralVoteAPI.checkViewProof,
                          RuntimeLibrary.futureOptionBool] using hp2⟩
      have hD : AbstractEphemeralVote.MessageVoteDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
              (interpretNode crypto) st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs } := by
        simp only [AbstractEphemeralVote.MessageVoteDormantOk,
            EnumeratedNetwork.transitionEvent]
        exact hacc
      simp only [hD, ↓reduceIte]
      have hdec' : (validator crypto codec).decode msg sigs =
          some { src := vsrc, val := rawValue codec (voteRaw crypto codec data val),
                 raw := voteRaw crypto codec data val, proof := proof } := hdecm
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
        have hR : AbstractEphemeralVote.MessageVoteReceiveOk
            (validator crypto codec) crypto codec
            (AbstractEphemeralVote.computeSend
              (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
                  (interpretNode crypto) st).nodes)
            (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
                (interpretNode crypto) st).extra
            st.nodes.length (ndDIH st r node)
            { base := .local_ dest ctx (.message created src msg presigs),
                abs := abs } ↔
          AbstractEphemeralVote.AcceptCertificateHelper codec
            (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
              (validator crypto codec)
            (interpretPrivate st)
            (AbstractEphemeralVote.computeSend
              (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
                  (interpretNode crypto) st).nodes)
            st.nodes.length (ndDIH st r node) dest msg sigs := by
          simp only [AbstractEphemeralVote.MessageVoteReceiveOk,
              EnumeratedNetwork.transitionEvent]; rfl
        simp only [ndDIH] at hR
        simp only [hR]
        set vlist :=
            (if h : data ∈ node.voters then node.voters.get data h else []) with
          hvlist
        have hnv' : vsrc ∉ st.nodes[dest]!.get!.votes := hnv
        have hsz' : vsrc < st.nodes.length := by rw [← hsize]; exact hsz
        have hspi : SendProofInvar st.nodes := hcx.1
        have hsv : SignedVotesInvar st := hcx.2.1
        obtain ⟨hfwd, hbwd⟩ :=
          ndDRecv crypto (addr := addr) codec cparams st h1 h2 dest hd hs hspi hsv r msg sigs
          vsrc data val proof hdecm hnv' hsz' hlen hv hok
          (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) hacc vlist hvlist
        simp only [ndDIH, ← hnode] at hfwd hbwd
        by_cases hq :
            Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
            node.cert = none ∧ node.vproof.isSome = true ∧
            (EphemeralVoteImplementation.preimage crypto.hash codec node
              data).isSome = true
        · obtain ⟨pv, hpvv⟩ := Option.isSome_iff_exists.1 hq.2.2.2
          obtain ⟨hr, hval, -⟩ := voteRaw_of_voteData crypto codec h1
            (preimage_voteData _ _ _ _ _ hdg0 hpvv) hv
          have hcq : (EphemeralVoteImplementation.handleHelper codec
              node rt).1.cert = some
                ({ votedata := codec.enc (.rawVote pv),
                   voters := vlist ++ [(vsrc, sigs[0]!)] }, pv) := by
            rw [hcert', hsize, hhash]
            simp [hq.2.1, hq.1, hq.2.2.1, hpvv]
          have hnret : ¬ RetiredOf crypto codec st dest node := by
            intro hro
            have := hlatch hro hsend'
            rw [hcq] at this; simp at this
          obtain ⟨hrok, hcx, hnc⟩ := hfwd hq hnret
          rw [hval, hr] at hcx
          rw [hr] at hnc
          simp only [hcq, validator, ProofBuilder.interpretStateExtra,
                     interpretExtra, hr] at hrok ⊢
          rw [hnc] at hcx
          simp only [hrok, hnc, hcx, and_self, ↓reduceIte,
            Option.isSome_some, Option.get!_some, rawValue, stepsInv codec h1]
        · have hcq : (EphemeralVoteImplementation.handleHelper codec
              node rt).1.cert = node.cert := by
            rw [hcert', hsize, hhash]
            have : ¬ (Quorum.supermajority st.nodes.length
                (vlist ++ [(vsrc, sigs[0]!)]).length =
                true ∧ node.cert.isNone = true ∧
                node.vproof.isSome = true ∧
                (EphemeralVoteImplementation.preimage crypto.hash codec node
                  data).isSome = true) := by
              rintro ⟨h1', h2', h3', h4'⟩
              exact hq ⟨by simpa using h1', by simpa using h2', h3', h4'⟩
            simp only [this, ↓reduceIte]
          have hnr := fun h => hq (hbwd h)
          simp only [validator, ProofBuilder.interpretStateExtra,
              interpretExtra] at hnr ⊢
          rw [hcq]
          exact (ite_eq_right_iff.mpr (fun h => (hnr h.1).elim)).symm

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

theorem ndDInterpNodesAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]! =
      (st.nodes[i]!).map (interpretNodeHelper crypto codec st i) := by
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    interpretParams (EnumeratedNetwork.nextState crypto
            addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes
      = interpretParams st.nodes := by
  have hsh := (next_honest (addr := addr) crypto codec st tr).2
  have hl := next_length (addr := addr) crypto codec st tr
  have hs := next_is_some (addr := addr) crypto codec st tr
  have hp := fun i => nextNode_params (addr := addr) crypto codec st tr i
  simp only [interpretParams, hsh, hl, hs, hp]

theorem ndDNodeExt (a b : AbstractEphemeralVote.Node) (h1 : a.vproof = b.vproof)
    (h2 : a.send = b.send) (h3 : a.recv = b.recv) (h4 : a.retired = b.retired) :
      a = b := by
  cases a; cases b; simp_all

theorem nnaRetired {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue) (ex : AbstractEphemeralVote.ExtraState Private)
    (size : NodeID) (time : Time)
    (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (h : ¬ AbstractEphemeralVote.Retiring time tr) :
    (AbstractEphemeralVote.nextNodeActive vv crypto codec send ex size time tr
      node).retired =
      node.retired ∧ (¬ AbstractEphemeralVote.InterruptSendOk node tr →
      (AbstractEphemeralVote.nextNodeActive vv crypto codec send ex size time tr
        node).send = node.send) := by
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [h, ↓reduceIte]
  constructor
  · split_ifs <;> (try split) <;> (try split) <;> rfl
  · intro hs
    simp only [hs, ↓reduceIte]
    split_ifs <;> (try split) <;> (try split) <;> rfl

noncomputable def specNodeNext {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    AbstractEphemeralVote.Node :=
  let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
    (interpretNode crypto) st
  let ftr := NetworkAbstraction.filterTransition st tr
  let atr : AbstractEphemeralVote.Transition Private Nonce :=
    { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
  match tr with
  | .local_ dest _ _ =>
    AbstractEphemeralVote.nextNodeLocal (validator crypto codec) crypto codec
      (AbstractEphemeralVote.computeSend ast.nodes) ast.extra
        ast.nodes.length ast.time atr
      (interpretNode crypto codec cparams st dest st.nodes[dest]!.get!)
  | .global _ => default

noncomputable def implNodeNext {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    AbstractEphemeralVote.Node :=
  let st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
  match tr with
  | .local_ dest _ _ => interpretNode crypto codec cparams st' dest
      st'.nodes[dest]!.get!
  | .global _ => default

theorem node_next_retiring {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : CRetiring st tr) (hsv : SignedVotesInvar st) :
    implNodeNext crypto addr codec cparams st tr =
        specNodeNext crypto addr codec cparams st tr := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  obtain ⟨hd, hsd⟩ := h3
  obtain ⟨hnode', hsig', hsb⟩ :=
      retiringStep_facts crypto (addr := addr) codec st dest ctx l h1 h4 hd hsd
  obtain ⟨hr, ht⟩ := h4
  have hd' : dest < (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes.length := by rw [next_length]; exact hd
  have hsd' : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.isSome =
        true := by rw [next_is_some]; exact hsd
  set node := st.nodes[dest]!.get! with hnode
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  simp only [implNodeNext, specNodeNext, hf,
      AbstractEphemeralVote.nextNodeLocal]
  set st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st
    (.local_ dest ctx l) with hst'
  set atr : AbstractEphemeralVote.Transition Private Nonce :=
    { base := .local_ dest ctx l, abs := interpretTransition crypto addr codec
        cparams st (.local_ dest ctx l) }
    with hatr
  rw [← hnode]
  have hRet : AbstractEphemeralVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).time atr := by
    simp only [atr, AbstractEphemeralVote.Retiring,
        ProofBuilder.interpretStateExtra]
    exact ⟨hr, by cases l <;> simp_all⟩
  simp only [↓reduceIte, AbstractEphemeralVote.nextNodeActive, hRet]
  have hlsend : sendOf crypto codec st' dest st'.nodes[dest]!.get! =
      chooseVote crypto codec (signedBy st dest) dest := by
    rw [hnode', ← hsb]; simp [sendOf, EphemeralVoteImplementation.init]
  have hmemv : ∀ v, node.send = some v →
      ({ src := dest, msg := EphemeralVoteImplementation.voteData crypto.hash codec v } : EnumeratedNetwork.Envelope) ∈
        st.sched.signed := by
    intro v hs
    have := (h2.1 dest ⟨hd, hsd⟩).2.2.2.2.2.1 (by rw [← hnode, hs]; rfl)
    rw [← hnode, hs] at this
    exact this
  apply ndDNodeExt
  · simp only [interpretNode, interpretNodeHelper, hnode']; rfl
  · rw [show (interpretNode crypto codec cparams st' dest st'.nodes[dest]!.get!).send =
      sendOf crypto codec st' dest st'.nodes[dest]!.get! from rfl]
    · show _ = sendOf crypto codec st dest node
      cases hs : node.send with
      | none => rw [hlsend]; simp [sendOf, hs]
      | some v =>
        have hsend :
            (sendOf crypto codec st dest node) = some v := by simp [sendOf, hs]
        rw [hsend]
        have h2' :=
            reachable_invar crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
              (sendCtxStep_of_retire hr)
        have hsv' := reachable_signedVotesInvar crypto (addr := addr) codec cparams st
          (.local_ dest ctx l) (sendCtxStep_of_retire hr) h1 h2 hsv (fun _ => hr)
        have hsig : SignedVote crypto codec st' dest v := by
          show _ ∈ st'.sched.signed
          rw [hsig']; exact hmemv v hs
        exact sendOf_signed crypto (addr := addr) codec st' dest v h1 h2'.1 h2'.2.1 hsv'
            ⟨hd', hsd'⟩ hsig
  · simp only [interpretNode, interpretNodeHelper, hnode']; rfl
  · rw
      [show
        (interpretNode crypto codec cparams st' dest st'.nodes[dest]!.get!).retired =
      decide (RetiredOf crypto codec st' dest st'.nodes[dest]!.get!) from rfl]
    · show _ = (decide (RetiredOf crypto codec st dest node) ||
          (sendOf crypto codec st dest node).isSome)
      have hro' : RetiredOf crypto codec st' dest st'.nodes[dest]!.get! ↔
          (chooseVote crypto codec (signedBy st dest) dest).isSome = true := by
        simp only [RetiredOf, hnode', ← hsb, EphemeralVoteImplementation.init,
          Option.isNone_none, true_and]
      have hro2 : decide (RetiredOf crypto codec st' dest st'.nodes[dest]!.get!) =
          (chooseVote crypto codec (signedBy st dest) dest).isSome := by
        simp only [hro']; simp
      rw [hro2]
      cases hs : node.send with
      | none =>
        simp only [RetiredOf, sendOf, hs, Option.isNone_none, true_and,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        cases (chooseVote crypto codec (signedBy st dest) dest).isSome <;> simp
      | some v =>
        have hmem := (mem_signedBy st dest _).2 ⟨hmemv v hs, rfl⟩
        have hc := (chooseVote_spec crypto codec _ dest).1.2 ⟨v, hmem⟩
        simp only [hc, sendOf, hs, Option.isSome_some, ↓reduceIte, Bool.or_true]

theorem node_nextSend_retired {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : ¬ CRetiring st tr)
    (hRO : match tr with
      | .local_ dest _ _ => AbstractEphemeralVote.RetireOk
          (interpretNode crypto codec cparams st dest st.nodes[dest]!.get!)
          { base := tr, abs := interpretTransition crypto addr codec cparams st tr }
      | .global _ => True) :
    (implNodeNext crypto addr codec cparams st tr).send =
        (specNodeNext crypto addr codec cparams st tr).send ∧
    (implNodeNext crypto addr codec cparams st tr).retired =
      (specNodeNext crypto addr codec cparams st tr).retired := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  obtain ⟨hd, hsd⟩ := h3
  have hd' : dest < (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes.length := by rw [next_length]; exact hd
  have hsd' : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.isSome =
        true := by rw [next_is_some]; exact hsd
  set node := st.nodes[dest]!.get! with hnode
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  simp only [implNodeNext, specNodeNext, hf,
      AbstractEphemeralVote.nextNodeLocal]
  set st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st
    (.local_ dest ctx l) with hst'
  set atr : AbstractEphemeralVote.Transition Private Nonce :=
    { base := .local_ dest ctx l, abs := interpretTransition crypto addr codec
        cparams st (.local_ dest ctx l) }
    with hatr
  rw [← hnode]
  rw [show (interpretNode crypto codec cparams st' dest st'.nodes[dest]!.get!).send =
      sendOf crypto codec st' dest st'.nodes[dest]!.get! from rfl,
    show (interpretNode crypto codec cparams st' dest st'.nodes[dest]!.get!).retired =
      decide (RetiredOf crypto codec st' dest st'.nodes[dest]!.get!) from rfl]
  have hnRet : ¬ AbstractEphemeralVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).time atr := by
    intro h
    obtain ⟨a, b⟩ := h
    exact h4 ⟨a, by cases l <;> simp_all [ProofBuilder.interpretStateExtra]⟩
  obtain ⟨hNR, hNS⟩ :=
    nnaRetired (validator crypto codec) crypto codec _ _ _ _ atr
    (interpretNode crypto codec cparams st dest node) hnRet
  rw [hNR]
  by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
      EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
  swap
  ·
    have hl : ∃ t, l = .timeout t := by
      cases l with
      | timeout t => exact ⟨t, rfl⟩
      | interrupt => exact absurd ⟨hd, hsd, trivial⟩ hok
      | message => exact absurd ⟨hd, hsd, trivial⟩ hok
    obtain ⟨t, rfl⟩ := hl
    have hns : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
      simp only [st', EnumeratedNetwork.nextState, hok, not_false_eq_true, ↓reduceDIte]
      refine ⟨by trivial, invBSchedHandleSigned _ _⟩
    have hSO : sendOf crypto codec st' dest st'.nodes[dest]!.get! =
        sendOf crypto codec st dest node := by
      simp only [sendOf, signedBy, hns.1, hns.2, hnode]
    have hRT : RetiredOf crypto codec st' dest st'.nodes[dest]!.get! ↔
        RetiredOf crypto codec st dest node := by
      simp only [RetiredOf, signedBy, hns.1, hns.2, hnode]
    refine ⟨?_, ?_⟩
    · rw [hSO, hNS (by simp [AbstractEphemeralVote.InterruptSendOk, atr])]; rfl
    · simp only [hRT]; rfl
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exfalso; apply h4
      simp only [EnumeratedNetwork.TransitionOk] at hok
      exact ⟨hc, by cases l <;> simp_all⟩
  have hnret : ¬ RetiredOf crypto codec st dest node := by
    intro hro
    have : AbstractEphemeralVote.RetireOk
        (interpretNode crypto codec cparams st dest node) atr := hRO
    simp only [atr, AbstractEphemeralVote.RetireOk, interpretNode,
      interpretNodeHelper, hro, decide_true, true_implies, hr] at this
    exact absurd this (by simp)
  have hret0 : (interpretNode crypto codec cparams st dest node).retired = false := by
    simp [interpretNode, interpretNodeHelper, hnret]
  rw [hret0]
  obtain ⟨hn', -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
  have hget : st'.nodes[dest]!.get! =
      (EphemeralVoteImplementation.handleHelper codec node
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
    have hSO : sendOf crypto codec st' dest st'.nodes[dest]!.get! = some v := by
      unfold sendOf; rw [ite_eq_left (by rw [hs']; rfl), hs']
    have hRT : ¬ RetiredOf crypto codec st' dest st'.nodes[dest]!.get! := fun h => by
      have h' := h.1; rw [hs'] at h'; simp at h'
    refine ⟨?_, decide_eq_false hRT⟩
    rw [hSO, hNS ?_]
    · simp [interpretNode, interpretNodeHelper, sendOf, hs]
    · simp [AbstractEphemeralVote.InterruptSendOk, atr, interpretNode,
        interpretNodeHelper, sendOf, hs]
  | none =>
    have hch : chooseVote crypto codec (signedBy st dest) dest = none := by
      cases hc : chooseVote crypto codec (signedBy st dest) dest with
      | none => rfl
      | some w => exact absurd ⟨by simp [hs], by simp [hc]⟩ hnret
    have hasend : (interpretNode crypto codec cparams st dest node).send = none := by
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
      have hSO : sendOf crypto codec st' dest st'.nodes[dest]!.get! = some val := by
        rw [hget]; simp [sendOf, hval]
      have hRT : ¬ RetiredOf crypto codec st' dest st'.nodes[dest]!.get! := by
        rw [hget]; simp [RetiredOf, hval]
      refine ⟨?_, decide_eq_false hRT⟩
      rw [hSO]
      unfold AbstractEphemeralVote.nextNodeActive
      have hW : ¬ AbstractEphemeralVote.InterruptWakeOk
          (interpretNode crypto codec cparams st dest node) atr := by
        simp [AbstractEphemeralVote.InterruptWakeOk, atr, hint]
      have hS : AbstractEphemeralVote.InterruptSendOk
          (interpretNode crypto codec cparams st dest node) atr := by
        simp only [AbstractEphemeralVote.InterruptSendOk, atr, hasend, hint];
            simp
      simp only [hnRet, hW, hS, ↓reduceIte, atr, hint]
    ·
      have hnone : st'.nodes[dest]!.get!.send.isNone =
          true := by simpa using hsend
      have hsb := signedBy_unchanged crypto (addr := addr) codec st _ hcs h1 dest ⟨hd, hsd⟩ hnone
      have hSO : sendOf crypto codec st' dest st'.nodes[dest]!.get! = none := by
        unfold sendOf; rw [ite_eq_right hsend, hsb, hch]
      have hRT : ¬ RetiredOf crypto codec st' dest st'.nodes[dest]!.get! :=
        fun h => by have h' := h.2; rw [hsb, hch] at h'; simp at h'
      refine ⟨?_, decide_eq_false hRT⟩
      rw [hSO]
      by_cases hS : AbstractEphemeralVote.InterruptSendOk
          (interpretNode crypto codec cparams st dest node) atr
      · exfalso
        simp only [AbstractEphemeralVote.InterruptSendOk, atr] at hS
        obtain ⟨hli, -, hsnd⟩ := hS
        cases l with
        | interrupt =>
          cases hc : ctx.interrupt () with
          | send val proof =>
            apply hsend
            rw [hget, stepsHandleActive codec node _ hr']
            simp [EphemeralVoteImplementation.handleActive, stepRt,
              Runtime.Input.atNodes, EnumeratedNetwork.transitionEvent, hc, hs]
          | _ => rw [hc] at hsnd; exact hsnd
        | _ => exact hli
      · rw [hNS hS, hasend]

theorem ndDNodeNextVR {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hsd : st.nodes[dest]!.isSome = true)
    (h4 : ¬ CRetiring st (.local_ dest ctx l)) (hcx : CtxOk crypto codec st)
    (hcs : AbstractEphemeralVote.ContextStepOk crypto.hash
      (interpretNode crypto codec cparams st dest st.nodes[dest]!.get!)
      { base := .local_ dest ctx l,
        abs := interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l) }) :
    (implNodeNext crypto addr codec cparams st (.local_ dest ctx l)).vproof =
      (specNodeNext crypto addr codec cparams st (.local_ dest ctx l)).vproof ∧
    (implNodeNext crypto addr codec cparams st (.local_ dest ctx l)).recv =
      (specNodeNext crypto addr codec cparams st (.local_ dest ctx l)).recv := by
  have hd' : dest < (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes.length := by rw [next_length]; exact hd
  have hsd' : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.isSome =
        true := by rw [next_is_some]; exact hsd
  set node := st.nodes[dest]!.get! with hnode
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  simp only [implNodeNext, specNodeNext, hf,
      AbstractEphemeralVote.nextNodeLocal]
  set st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st
    (.local_ dest ctx l) with hst'
  set atr : AbstractEphemeralVote.Transition Private Nonce :=
    { base := .local_ dest ctx l, abs := interpretTransition crypto addr codec
        cparams st (.local_ dest ctx l) }
    with hatr
  rw [← hnode]
  have hnRet : ¬ AbstractEphemeralVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).time atr := by
    intro h
    obtain ⟨a, b⟩ := h
    exact h4 ⟨a, by cases l <;> simp_all [ProofBuilder.interpretStateExtra]⟩
  have hpar : interpretParams st'.nodes = interpretParams st.nodes :=
      ndDInterpParams crypto (addr := addr) codec st _
  by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
      EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
  swap
  ·
    have hl : ∃ t, l = .timeout t := by
      cases l with
      | timeout t => exact ⟨t, rfl⟩
      | interrupt => exact absurd ⟨hd, hsd, trivial⟩ hok
      | message => exact absurd ⟨hd, hsd, trivial⟩ hok
    obtain ⟨t, rfl⟩ := hl
    have hns : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
      simp only [st', EnumeratedNetwork.nextState, hok, not_false_eq_true, ↓reduceDIte]
      refine ⟨by trivial, invBSchedHandleSigned _ _⟩
    have hIN : interpretNode crypto codec cparams st' dest st'.nodes[dest]!.get! =
        interpretNode crypto codec cparams st dest node := by
      simp only [interpretNode, interpretNodeHelper, sendOf, RetiredOf,
        signedBy, hns.1, hns.2, hnode]
    have hIN' : interpretNodeHelper crypto codec st' dest st'.nodes[dest]!.get! =
        interpretNode crypto codec cparams st dest node := hIN
    rw [hIN]
    unfold AbstractEphemeralVote.nextNodeActive
    simp only [hnRet, ↓reduceIte, atr, AbstractEphemeralVote.InterruptWakeOk,
      AbstractEphemeralVote.InterruptSendOk,
        AbstractEphemeralVote.MessageVoteDormantOk,
      EnumeratedNetwork.transitionEvent]
    simp only [false_and, ↓reduceIte]
    simp
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exfalso; apply h4
      simp only [EnumeratedNetwork.TransitionOk] at hok
      exact ⟨hc, by cases l <;> simp_all⟩
  obtain ⟨hn', -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
  have hget : st'.nodes[dest]!.get! =
      (EphemeralVoteImplementation.handleHelper codec node
      (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 := by
    simp only [st', hn']
    rw [getElem!_pos _ dest (by simpa using hd)]; simp [hnode]
  obtain ⟨-, -, -, f5, f6⟩ :=
      stepRt_facts crypto st (.local_ dest ctx l) dest ctx
  have hr' : (stepRt crypto st (.local_ dest ctx l) dest ctx).ctx.retire () =
      false := by rw [f5]; exact hr
  set r := (interpretNode crypto codec cparams st dest node).retired with hrdef
  have hnode0 : interpretNode crypto codec cparams st dest node = ndDIH st r node := by
    have hnret : ¬ RetiredOf crypto codec st dest node := by
      intro hro
      have := hcs.2
      simp only [atr, AbstractEphemeralVote.RetireOk, interpretNode,
        interpretNodeHelper, hro, decide_true, true_implies, hr] at this
      exact absurd this (by simp)
    apply ndDNodeExt <;> try rfl
    show sendOf crypto codec st dest node = node.send
    cases hs : node.send with
    | some v => simp [sendOf, hs]
    | none =>
      unfold sendOf
      rw [ite_eq_right (by rw [hs]; simp)]
      cases hc : chooseVote crypto codec (signedBy st dest) dest with
      | none => rfl
      | some w => exact absurd ⟨by simp [hs], by simp [hc]⟩ hnret
  rw [hnode0]
  have hlatch : RetiredOf crypto codec st dest st.nodes[dest]!.get! →
      (EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.send =
          st.nodes[dest]!.get!.send →
      (EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.cert.isNone =
          true := by
    intro hro _
    have hro0 : RetiredOf crypto codec st dest node := hro
    exfalso
    have := hcs.2
    simp only [atr, AbstractEphemeralVote.RetireOk, interpretNode,
      interpretNodeHelper, hro0, decide_true, true_implies, hr] at this
    exact absurd this (by simp)
  have hcore := ndDCore crypto (addr := addr) codec cparams st dest ctx l h1 h2 hd hsd r hr
    (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)) hcx
      hlatch
  rw [← hnode] at hcore
  rw [← hcore, ← hget]
  refine ⟨rfl, ?_⟩
  simp only [interpretNode, interpretNodeHelper, ndDIH, hpar]

theorem contextStepOk_of_contextStep {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (h : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st (.local_ dest ctx l),
        abs := interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l) }) :
    AbstractEphemeralVote.ContextStepOk crypto.hash
      (interpretNode crypto codec cparams st dest st.nodes[dest]!.get!)
      { base := .local_ dest ctx l,
        abs := interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l) } :=
  (contextStep_at crypto (addr := addr) codec cparams st dest ctx l hd hs h).1

theorem ndDReachableNodeNext {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st) (hcs : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'
    ast'.nodes = (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes := by
  intro ast ftr atr st' ast'
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hpar : interpretParams st'.nodes = interpretParams st.nodes :=
      ndDInterpParams crypto (addr := addr) codec st tr
  have hIH : ∀ i n, signedBy st' i = signedBy st i →
      interpretNodeHelper crypto codec st' i n = interpretNodeHelper crypto codec st i n := by
    intro i n h
    unfold interpretNodeHelper sendOf RetiredOf
    rw [h, hpar]
  have hlhs : ∀ i : Nat, ast'.nodes[i]! =
      Option.map (interpretNodeHelper crypto codec st' i)
        (st'.nodes[i]! : Option SNode) :=
    fun i => ndDInterpNodesAt crypto codec cparams st' i
  have hastl : ast.nodes.length = st.nodes.length :=
      interp_nodes_length crypto codec cparams st
  have hast'l : ast'.nodes.length = st.nodes.length :=
    (interp_nodes_length crypto codec cparams st').trans hlen
  have hastAt : ∀ i : Nat, ast.nodes[i]! =
      Option.map (interpretNodeHelper crypto codec st i)
        (st.nodes[i]! : Option SNode) :=
    fun i => ndDInterpNodesAt crypto codec cparams st i
  cases tr with
  | global g =>
    have hR : (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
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
    have hsb := signedBy_other (addr := addr) crypto codec st (.global g) trivial i h1 (by simp)
    cases st.nodes[i]! <;> simp [hIH i _ hsb]
  | local_ dest ctx l =>
    have hR : (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes =
        ProofBuilder.nextNodes
          (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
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
    have hNN : AbstractEphemeralVote.nextNode ((validator crypto) codec) crypto
        codec ast atr i =
        fun n => if dest = i then
          AbstractEphemeralVote.nextNodeLocal
            (validator crypto codec) crypto codec
            (AbstractEphemeralVote.computeSend ast.nodes) ast.extra
              ast.nodes.length ast.time atr n
        else n := by
      funext n
      simp only [AbstractEphemeralVote.nextNode,
          AbstractEphemeralVote.nextNodeHelper, hbase]
    by_cases hi : dest = i
    · subst hi
      rw [hNN]
      simp only [↓reduceIte]
      cases hsn : st.nodes[dest]! with
      | none =>
        have : st'.nodes[dest]! = none := by
          have := next_is_some (addr := addr) crypto codec st (.local_ dest ctx l) dest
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
            (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
                EphemeralVoteAPI.Context Nonce) =
            .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
        have hSpec : specNodeNext crypto addr codec cparams st (.local_ dest ctx l) =
            AbstractEphemeralVote.nextNodeLocal
              (validator crypto codec) crypto codec
              (AbstractEphemeralVote.computeSend ast.nodes) ast.extra
                ast.nodes.length ast.time
              ⟨.local_ dest ctx l, interpretTransition crypto addr codec cparams st
                  (.local_ dest ctx l)⟩
              (interpretNodeHelper crypto codec st dest n) := by
          simp only [specNodeNext, hf, interpretNode, hn]; rfl
        have hImpl : implNodeNext crypto addr codec cparams st (.local_ dest ctx l) =
            interpretNodeHelper crypto codec st' dest n' := by
          simp only [implNodeNext, interpretNode]
          show interpretNodeHelper crypto codec st' dest st'.nodes[dest]!.get! = _
          rw [hn']; rfl
        rw [← hSpec, ← hImpl]
        by_cases hret : CRetiring st (.local_ dest ctx l)
        · exact node_next_retiring crypto (addr := addr) codec cparams st _ h1 h2
              (show _ ∧ _ from ⟨hd, hs⟩) hret hcx.2.1
        · obtain ⟨e1, e2⟩ :=
            node_nextSend_retired crypto (addr := addr) codec cparams st _
            (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st _ hcs) h1 h2
            (show _ ∧ _ from ⟨hd, hs⟩)
            hret (contextStepOk_of_contextStep crypto (addr := addr) codec cparams st dest
                  ctx l hd hs hcs).2
          obtain ⟨e3, e4⟩ :=
              ndDNodeNextVR crypto (addr := addr) codec cparams st dest ctx l h1 h2 hd hs hret
                hcx (contextStepOk_of_contextStep crypto (addr := addr) codec cparams st dest
                  ctx l hd hs hcs)
          exact ndDNodeExt _ _ e3 e1 e4 e2
    · have hsame : st'.nodes[i]! = st.nodes[i]! := by
        rcases nextNode_at crypto (addr := addr) codec st (.local_ dest ctx l)
            i with h | ⟨_, _, h, -⟩
        · exact h
        · cases h; exact absurd rfl hi
      rw [hsame]
      rw [hNN]
      simp only [hi, ↓reduceIte]
      have hsb := signedBy_other (addr := addr) crypto codec st (.local_ dest ctx l)
        (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st _ hcs) i h1
          (by simpa using hi)
      cases st.nodes[i]! <;> simp [hIH i _ hsb]

theorem reachable_node_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st) (hcs : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'
    ast'.nodes = (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes :=
  ndDReachableNodeNext crypto (addr := addr) codec cparams st tr h1 h2 hcx hcs

theorem exCNodesEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : AbstractEphemeralVote.State Private)
    (tr : AbstractEphemeralVote.Transition Private Nonce) :
    AbstractEphemeralVote.nextNodes (validator crypto codec)
      crypto codec st tr = ProofBuilder.nextNodes
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
        st tr := by
  apply List.ext_getElem
  · simp only [AbstractEphemeralVote.nextNodes_old, ProofBuilder.nextNodes,
        Dafny.Seq.length_gen]
    split
    · split <;> simp
    · rfl
  · intro i h1 h2
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    simp only [AbstractEphemeralVote.nextNode]
    rcases hb : tr.base with g | ⟨dest, ctx, l⟩
    · simp only [AbstractEphemeralVote.nextNodes_old, hb] at h1 ⊢
      cases st.nodes[i] <;> simp [AbstractEphemeralVote.nextNodeHelper, hb]
    · simp only [AbstractEphemeralVote.nextNodes_old, hb] at h1 ⊢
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
              simp [AbstractEphemeralVote.nextNodeHelper, hb, hdi]
      · simp only [hv, ↓reduceIte]
        cases hn : st.nodes[i] with
        | none => rfl
        | some n =>
          have hdi : dest ≠ i := by
            rintro rfl
            apply hv
            refine ⟨hi, ?_⟩
            rw [getElem!_pos st.nodes dest hi, hn]; rfl
          simp [AbstractEphemeralVote.nextNodeHelper, hb, hdi]

theorem exCParamsEq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    interpretParams (EnumeratedNetwork.nextState crypto
            addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes
      = interpretParams st.nodes := by
  simp only [interpretParams, (next_honest crypto (addr := addr) codec st tr).2,
    next_length, next_is_some, nextNode_params crypto (addr := addr) codec st tr]

theorem exCLocalTime {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      (.local_ dest ctx l)).sched.time = st.sched.time := by
  have hsh : ∀ (s : EnumeratedNetwork.Schedule),
      (EnumeratedNetwork.schedHandle s
        (.local_ dest ctx l : EnumeratedNetwork.Transition EphemeralVoteAPI.Context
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (v v' : Verifier) (hash : Runtime.Hasher) (n : Nat)
    (c : EphemeralVoteImplementation.Certificate)
    (hv : ∀ a b d, v a b d () = true → v' a b d () = true)
    (h : (EphemeralVoteImplementation.verifyCertificate codec v hash n c ()).isSome =
        true) : EphemeralVoteImplementation.verifyCertificate codec v hash n c () =
      EphemeralVoteImplementation.verifyCertificate codec v' hash n c () := by
  have key : RuntimeLibrary.futureAllTrue
      (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec v hash c) () =
        true →
      RuntimeLibrary.futureAllTrue
      (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec v' hash c) () =
        true := by
    simp only [exCFutureAllTrueIff,
      EphemeralVoteImplementation.asyncVerifyCertificateSigs,
      Dafny.Seq.gen, List.mem_ofFn, forall_exists_index]
    intro hall f i hfi
    rw [← hfi]
    exact hv _ _ _ (hall _ i rfl)
  unfold EphemeralVoteImplementation.verifyCertificate at h ⊢
  simp only [RuntimeLibrary.FutureOption.get_ite] at h ⊢
  split_ifs at h ⊢
  all_goals
    cases hd : codec.dec c.votedata with
    | none => simp [hd] at h
    | some m => cases m <;> simp_all

theorem exCMono {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    AbstractEphemeralVote.CheckCertificateMonotonic
      (privateCheckCertificate crypto codec)
      (interpretPrivate st) (nextPrivate crypto addr codec st tr) := by
  intro cert h
  have hsub := (stepsSchedDelay (addr := addr) crypto
      ((EphemeralVoteImplementation.program).handle codec) st tr).2
  simp only [privateCheckCertificate, interpretPrivate,
    nextPrivate, exCParamsEq,
    (next_honest crypto (addr := addr) codec st tr).2, next_length] at h ⊢
  by_cases hv : cert.view = (interpretParams st.nodes).view
  · simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
    apply exCVerifyCertMono codec _ _ _ _ _ _ h
    intro a b d hab
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hab ⊢
    exact ⟨hab.1, fun hh => hsub (hab.2 hh)⟩
  · simp [hv] at h

theorem exCNextDeadlineEq (pst : Bool) (time delay : Nat) (dl : Option Nat)
    (send : Option ViewValue) (newsend deliv : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private)
    (hdel : deliv = true → tr.deadline = none)
    (hsome : deliv = false → pst = true → tr.deadline.isSome = true)
    (hb : ∀ x, tr.deadline = some x → time ≤ x ∧ x ≤ time + delay + delay + 2 ∧
        (dl.isSome = true → x ≤ dl.get!)) :
    AbstractEphemeralVote.nextDeadline pst time delay dl send newsend deliv tr =
      tr.deadline := by
  unfold AbstractEphemeralVote.nextDeadline
  cases hdv : deliv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : tr.deadline with
    | none =>
      have : pst = false := by
        cases hp : pst
        · rfl
        · have := hsome hdv hp; rw [hd] at this; simp at this
      simp [this]
    | some x =>
      obtain ⟨b1, b2, b3⟩ := hb x hd
      have hva : AbstractEphemeralVote.ValidAcquireDeadline time delay tr := by
        simp only [AbstractEphemeralVote.ValidAcquireDeadline, hd,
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    let tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce :=
      .local_ dest ctx l
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes =
      AbstractEphemeralVote.nextNodes (validator crypto codec) crypto codec ast
        { base := tr, abs := interpretTransition crypto addr codec
            cparams st tr } := by
  intro tr ast ftr atr
  have hf : ftr = tr := by simp [ftr, tr, NetworkAbstraction.filterTransition]
  rw [exCNodesEq]
  simp only [ProofBuilder.next, atr, hf, tr]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]

theorem exCDeadlineFacts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) :
    let N := ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st
    let s0 := AbstractEphemeralVote.computeSend N
    (¬ CtxOk crypto codec st → interpretDeadline crypto codec cparams st = none) ∧
    (AbstractEphemeralVote.AllDelivered N → interpretDeadline crypto codec
        cparams st = none) ∧
    (¬ (s0.isSome = true ∧ AbstractEphemeralVote.UnanimousSend N s0) →
      interpretDeadline crypto codec cparams st = none) ∧
    (CtxOk crypto codec st → ¬ AbstractEphemeralVote.AllDelivered N →
      StableOk crypto codec st → s0.isSome = true →
      AbstractEphemeralVote.UnanimousSend N s0 →
        (interpretDeadline crypto codec cparams st).isSome = true) := by
  intro N s0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h1 h2 h3 h4 h5 => ?_⟩
  · simp [interpretDeadline, h]
  · simp only [interpretDeadline]
    split_ifs <;> rfl
  · simp only [interpretDeadline]
    split_ifs <;> first | rfl | tauto
  · simp only [interpretDeadline]
    split_ifs <;> first | rfl | tauto

theorem exCExtraExt (a b : AbstractEphemeralVote.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv)
    (h4 : a.pstable = b.pstable) (h5 : a.deadline = b.deadline) : a = b := by
  cases a; cases b; simp_all

theorem stable_signed_votes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedVotesInvar st) (h4 : SignedEnvelopesInvar crypto codec st) :
    SignedVotesInvar (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  apply reachable_signedVotesInvar crypto (addr := addr) codec cparams st tr hcs h1 h2 h3
  cases tr with
  | global g => trivial
  | local_ dest ctx l =>
    rintro ⟨hd, hsd, hro⟩
    exfalso
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hro.2
    have hm :=
        (mem_signedBy st dest _).1 ((chooseVote_spec crypto codec _ dest).2 v hv)
    have := (h4 _ ⟨hm.1, hd, hsd⟩).1
    rw [Option.isNone_iff_eq_none.1 hro.1] at this
    simp at this

theorem ctxOk_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st) (hcs : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    CtxOk crypto codec (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  set st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr with hst'
  have hquiet : st'.nodes = st.nodes → st'.sched.signed = st.sched.signed →
      CtxOk crypto codec st' := by
    intro hn hs
    have hsv : SignedVotesInvar st' ↔ SignedVotesInvar st := by
      simp only [SignedVotesInvar, SignedVoteInvar, hn, hs]
    have hctx : CtxOk crypto codec st' ↔ CtxOk crypto codec st := by
      simp only [CtxOk, hsv, RetiredReset, RetiredResetAt, RetiredOf,
          signedBy, hn, hs, CertQuorumInvar, CertQuorumInvarAt]
    exact hctx.2 hcx
  rcases tr with g | ⟨dest, ctx, l⟩
  · obtain ⟨q1, -, q3, -⟩ := exCQuietStep crypto (addr := addr) codec st (.global g) trivial
    exact hquiet q1 q3
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  swap
  · obtain ⟨q1, -, q3, -⟩ :=
        exCQuietStep crypto (addr := addr) codec st (.local_ dest ctx l) hv
    exact hquiet q1 q3
  let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
    (interpretNode crypto) st
  have hsn := (interp_nodesAt crypto codec cparams st dest).2 hv.2
  have hlatch : ∀ abs : AbstractEphemeralVote.ExtraTransition Private,
      AbstractEphemeralVote.RetireOk ast.nodes[dest]!.get!
        ({ base := .local_ dest ctx l, abs := abs } :
            AbstractEphemeralVote.Transition Private Nonce) →
      (match (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          EphemeralVoteAPI.Context Nonce) with
        | .local_ dest ctx _ =>
          dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
            RetiredOf crypto codec st dest st.nodes[dest]!.get! → ctx.retire () = true
        | .global _ => True) := by
    intro abs hRO
    show _ ∧ _ ∧ _ → _
    rintro ⟨-, -, hro⟩
    have h' := hRO
    simp only [ast, ProofBuilder.interpretStateExtra] at h'
    rw [hsn] at h'
    simp only [AbstractEphemeralVote.RetireOk, interpretNodeHelper] at h'
    exact h' (decide_eq_true hro)
  have hstepok : ∀ abs : AbstractEphemeralVote.ExtraTransition Private,
      CtxOk crypto codec st → AbstractEphemeralVote.ContextStepOk crypto.hash ast.nodes[dest]!.get!
        ({ base := .local_ dest ctx l, abs := abs } :
            AbstractEphemeralVote.Transition Private Nonce) →
      CtxOk crypto codec st' := by
    intro abs hP hQ
    have hsc : SendCtxStep crypto.hash st (.local_ dest ctx l) := by
      cases l with
      | interrupt => exact fun _ _ hr => hQ.1 ⟨trivial, hr⟩
      | _ => trivial
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply reachable_sendProofInvar crypto (addr := addr) codec st _ hP.1
      have hQ' := hQ.1
      cases l with
      | interrupt => exact fun hr => hQ' ⟨trivial, hr⟩
      | _ => trivial
    · exact reachable_signedVotesInvar crypto (addr := addr) codec cparams st _ hsc h1 h2 hP.2.1
          (hlatch abs hQ.2)
    · exact reachable_retiredReset crypto (addr := addr) codec cparams st _ hsc h1 h2 hP.2.2.1
          (hlatch abs hQ.2)
    · exact reachable_certQuorumInvar crypto (addr := addr) codec cparams st _ h1 h2 hP.2.2.1
          hP.2.2.2 hsc (hlatch abs hQ.2)
  exact hstepok
      (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)) hcx (by
    show AbstractEphemeralVote.ContextStepOk crypto.hash
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[dest]!.get! _
    rw [hsn]
    exact contextStepOk_of_contextStep crypto (addr := addr) codec cparams st dest ctx l hv.1
      hv.2 hcs)

theorem reachable_extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st) (hcs : AbstractEphemeralVote.ContextStep crypto.hash
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
        (AbstractEphemeralVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'

    ast'.extra = (ProofBuilder.next AbstractEphemeralVote.TickOk
        (AbstractEphemeralVote.nextBase (validator crypto codec) crypto codec)
        (AbstractEphemeralVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra := by
  intro ast ftr atr st' ast'
  have hps :=
      reachable_extra_nextProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hcx
        hcs
  have hnn := reachable_node_next crypto (addr := addr) codec cparams st tr h1 h2 hcx hcs
  have hinv' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
    (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st tr hcs)
  simp only at hps hnn
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [exCNextGlobal]
    obtain ⟨q1, q2, q3, q4⟩ := exCQuietStep crypto (addr := addr) codec st (.global g) trivial
    exact exCExtraEq crypto codec cparams st st' q1 q2 q3 q4
  have hlen := interp_nodes_length crypto codec cparams st
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  swap
  · rw [exCNextLocal]
    have hv' :
        ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
      intro h; apply hv
      refine ⟨?_, ?_⟩
      · have := h.1
        change dest <
            (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length
            at this
        rw [hlen] at this; exact this
      · have := h.2
        change (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
          st)[dest]!.isSome = true at this
        rw [(interp_nodesAt crypto codec cparams st dest).1] at this; exact this
    simp only [ast] at hv'
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv',
        not_false_eq_true, ↓reduceIte]
    obtain ⟨q1, q2, q3, q4⟩ :=
        exCQuietStep crypto (addr := addr) codec st (.local_ dest ctx l) hv
    exact exCExtraEq crypto codec cparams st st' q1 q2 q3 q4
  have hv' : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
    refine ⟨?_, ?_⟩
    · show dest <
          (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length
      rw [hlen]; exact hv.1
    · show (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams
          st)[dest]!.isSome = true
      rw [(interp_nodesAt crypto codec cparams st dest).1]; exact hv.2
  simp only [ast] at hv'
  have hsn := (interp_nodesAt crypto codec cparams st dest).2 hv.2
  have hC' : CtxOk crypto codec st' :=
    ctxOk_next crypto (addr := addr) codec cparams st _ h1 h2 hcx hcs
  apply exCExtraExt
  · rw [exCNextLocal]
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractEphemeralVote.nextExtra]
    exact exCParamsEq crypto (addr := addr) codec st _
  · rw [exCNextLocal]
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractEphemeralVote.nextExtra]
    split
    · rfl
    next hm => exact absurd (exCMono crypto (addr := addr) codec st _) hm
  · exact hps
  · have hN := exCNextNodesLocal (addr := addr) crypto codec cparams st dest ctx l
    simp only at hN
    rw [exCNextLocal] at hps
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractEphemeralVote.nextExtra] at hps
    rw [exCNextLocal]
    simp only [AbstractEphemeralVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractEphemeralVote.nextExtra]
    rw [← hps, ← hN, ← hnn]
    obtain ⟨F1, F2, F3, F4⟩ := exCDeadlineFacts crypto codec cparams st'
    have hD' : ast'.extra.deadline = interpretDeadline crypto codec cparams st' := rfl
    have hTD : (interpretTransition crypto addr codec cparams st
        (.local_ dest ctx l)).deadline =
        interpretDeadline crypto codec cparams st' := rfl
    set N' := (ProofBuilder.interpretStateExtra codec cparams
      (interpretExtra crypto) (interpretNode crypto)
      (EnumeratedNetwork.nextState crypto
        addr (EphemeralVoteImplementation.program.handle codec) st
        (EnumeratedNetwork.Transition.local_ dest ctx l))).nodes with hN'
    by_cases hR : AbstractEphemeralVote.Retiring
        (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
            (interpretNode crypto) st).time
        ({ base := .local_ dest ctx l,
           abs := interpretTransition crypto addr codec cparams st
             (.local_ dest ctx l) } :
          AbstractEphemeralVote.Transition Private Nonce)
    ·
      have hcr : CRetiring st (.local_ dest ctx l) := by
        obtain ⟨a, b⟩ := hR
        exact ⟨a, by cases l <;> simp_all [ProofBuilder.interpretStateExtra]⟩
      have hnone :=
          retiring_deadline_none crypto (addr := addr) codec cparams st _ h1 h2 hcr hv
      rw [Option.isNone_iff_eq_none] at hnone
      simp only [hR, decide_true, ↓reduceIte, hTD]
      rw [hD', hnone]
      split <;> rfl
    simp only [hR, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hU : (AbstractEphemeralVote.computeSend N').isSome = true ∧
        AbstractEphemeralVote.UnanimousSend N'
          (AbstractEphemeralVote.computeSend N')
    · have hn : (AbstractEphemeralVote.computeSend N').isNone = false := by
        cases h : AbstractEphemeralVote.computeSend N'
        · rw [h] at hU; exact absurd hU.1 (by simp)
        · rfl
      simp only [hU.2, ↓reduceIte, hn, Bool.false_eq_true]
      symm
      apply exCNextDeadlineEq
      · intro hdel; exact F2 (of_decide_eq_true hdel)
      · intro hdel hp
        exact F4 hC' (of_decide_eq_false hdel) (of_decide_eq_true hp) hU.1 hU.2
      · intro x hx
        have hs : (interpretDeadline crypto codec cparams st').isSome = true := by
          change (interpretDeadline crypto codec cparams st') = some x at hx
          rw [hx]; rfl
        have hx' : (interpretDeadline crypto codec cparams st').get! = x := by
          change (interpretDeadline crypto codec cparams st') = some x at hx
          rw [hx]; rfl
        obtain ⟨b1, b2⟩ :=
            interpretDeadline_bounded crypto (addr := addr) codec cparams st' h1 hinv' hs
        have ht := exCLocalTime (addr := addr) crypto codec st dest ctx l
        have hdl := (stepsSchedDelay (addr := addr) crypto
          ((EphemeralVoteImplementation.program).handle codec) st
            (.local_ dest ctx l)).1
        rw [hx'] at b1 b2
        change st'.sched.time = st.sched.time at ht
        change st'.sched.delay = st.sched.delay at hdl
        rw [ht] at b1
        rw [ht, hdl] at b2
        refine ⟨b1, b2, fun hsd => ?_⟩
        have := interpretDeadline_decreases crypto (addr := addr) codec cparams st
          (.local_ dest ctx l) h1 h2 hsd ⟨hs, hinv'⟩
        rw [hx'] at this
        exact this
    · rw [hD', F3 hU]
      split
      next hu =>
        have : (AbstractEphemeralVote.computeSend N').isNone = true := by
          cases h : AbstractEphemeralVote.computeSend N'
          · rfl
          · exact absurd ⟨by rw [h]; rfl, hu⟩ hU
        simp [this]
      · simp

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
    (i : NodeID) (h : i ∈ EphemeralVoteImplementation.voterIDs voters) :
    i ∈ EphemeralVoteImplementation.voterIDs (voters ++ [x]) := by
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at h ⊢
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨j, by simp; omega, ?_⟩
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j hj]
  simp [List.getElem_append_left hj]

theorem voter_received_in_partition {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (node : EphemeralVoteImplementation.Node LazySignature)
    (id : NodeID) (src : NodeID) (h1 : src ∈ node.votes)
    (h2 : NodeInvar crypto addr codec st id node) (h3 : src < st.nodes.length)
    (h4 : st.nodes[src]!.isSome = true) (h5 :
      let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st
      st.nodes[src]!.get!.send = AbstractEphemeralVote.computeSend ast.nodes)
    (h6 : SignedEnvelopesInvar crypto codec st) :
    let data := (node.votes.get! src).1
    let voters := if h : data ∈ node.voters then node.voters.get data h else []
    let hpart := AbstractEphemeralVote.seqHonest st.nodes
    let vpart := voterPartition st.nodes.length voters
    let hvpart := Partition.and_ hpart vpart
    src < hvpart.length ∧
    hvpart[src]! = true ∧
    st.nodes[src]!.get!.send.isSome = true ∧
    (node.votes.get! src).1 =
      EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get! := by
  intro data voters hpart vpart hvpart
  obtain ⟨hvm, hvids⟩ := h2.2.2.2.2.2.2.1 src h1
  have hvinv := (h2.2.2.2.2.2.2.2.1 data hvm).2.2
  have hvids' := hvids
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hvids'
  obtain ⟨i, hi, hie⟩ := hvids'
  have hver := (hvinv i hi).1
  rw [hie] at hver
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
  have henv := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using h3, by
    rw [getElem!_pos _ src (by simpa [EnumeratedNetwork.honestNodes] using h3)]
    simpa [EnumeratedNetwork.honestNodes, getElem!_pos st.nodes src h3] using h4⟩
  obtain ⟨hsend, hd'⟩ := h6 ⟨src, data⟩ ⟨henv, h3, h4⟩
  simp only at hd'
  have hl : hpart.length = vpart.length := by
    simp [hpart, vpart, EnumeratedNetwork.honestNodes, voterPartition]
  obtain ⟨hlt, hat⟩ := stepsAndAt hpart vpart hl src
      (by simpa [hpart, AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes])
  refine ⟨hlt, ?_, hsend, hd'⟩
  rw [hat]
  simp only [hpart, vpart, stepsSeqHonestAt _ _ h3, h4,
    stepsVoterPartitionAt _ _ _ h3, Bool.true_and, decide_eq_true_eq, voters]
  rw [dite_eq_left hvm, Dafny.Map.get_eq_get!]
  exact hvids

theorem voterPartition_growth {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (id : NodeID) (data : Runtime.Message) (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true)
    (h3 : ¬ (match tr with
      | .local_ dest ctx _ => dest = id ∧ ctx.retire () = true
      | .global _ => False)) :
    let st' := EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let node := st.nodes[id]!.get!
    let node' := st'.nodes[id]!.get!
    let voters := if h : data ∈ node.voters then node.voters.get data h else []
    let voters' :=
        if h : data ∈ node'.voters then node'.voters.get data h else []
    let hpart := AbstractEphemeralVote.seqHonest st.nodes
    let _hpart' := AbstractEphemeralVote.seqHonest st'.nodes
    let vpart := voterPartition st.nodes.length voters
    let vpart' := voterPartition st'.nodes.length voters'
    let hvpart := Partition.and_ hpart vpart
    let hvpart' := Partition.and_ hpart vpart'
    Partition.sub_ hvpart hvpart' = true := by
  intro st' node node' voters voters' hpart hpart' vpart vpart' hvpart hvpart'
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((EphemeralVoteImplementation.program).handle codec)
      st tr
  have hr : ∀ ctx l, tr = .local_ id ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
    intro ctx l htr _
    subst htr
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨rfl, hc⟩ h3
  have hgrow := (stepsNodeFacts (addr := addr) crypto codec st tr id hr).2.2.2.2.2 data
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
    simpa [hpart, AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]
      using hil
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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature)
    (h1 : rt.env = ∅) (h2 : TransmitSends rt.sys.transmit)
    (h3 : node.send.isSome = true) :
    ∀ t ∈ (EphemeralVoteImplementation.handleHelper codec node rt).2,
      (∃ s d p, t.msg = codec.enc (.vote s d (some p))) ∨
        ∃ x, t.msg = codec.enc (.retry x) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h1 h2
  subst h1
  intro t ht
  cases hr : ctx.retire ()
  case true => simp [EphemeralVoteImplementation.handleHelper, hr] at ht
  rw [stepsHandleActive codec node _ hr] at ht
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  ·
    rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [EphemeralVoteImplementation.handleActive, hc, h3, ↓reduceIte,
                                               apply_ite Prod.snd,
        ite_self, Finset.notMem_empty] at ht
  · simp [EphemeralVoteImplementation.handleActive] at ht
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp [EphemeralVoteImplementation.handleActive, hm] at ht
    · simp [EphemeralVoteImplementation.handleActive, hm] at ht
    · right
      rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [EphemeralVoteImplementation.handleActive, hm, hd,
                                           apply_ite Prod.snd,
          ite_self] at ht <;>
        split_ifs at ht <;>
        first
          | (simp only [Finset.notMem_empty] at ht)
          | exact ⟨_, (h2 _ _ _ _ ht).1⟩
    · simp only [EphemeralVoteImplementation.handleActive, hm,
          apply_ite Prod.snd] at ht
      split_ifs at ht
      · exact Or.inl ⟨_, _, _, (h2 _ _ _ _ ht).1⟩
      · simp at ht
    · simp [EphemeralVoteImplementation.handleActive, hm] at ht

theorem retiring_unstable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Invar crypto addr codec cparams st) (h2 : CRetiring st tr)
    (h3 : match tr with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          st.nodes[dest]!.get!.send.isSome = true
      | .global _ => False) :
    ¬ StableOk crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨hd, hsd, hsend⟩ := h3
    obtain ⟨hr, ht⟩ := h2
    have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :=
          ⟨hd, hsd, by cases l <;> simp_all⟩
    obtain ⟨hn, -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
    obtain ⟨-, -, -, f5, -⟩ :=
        stepRt_facts crypto st (.local_ dest ctx l) dest ctx
    have hnode : (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).nodes[dest]!.get! =
        EphemeralVoteImplementation.init st.nodes[dest]!.get!.params := by
      rw [hn, handle_retire _ _ _ (by rw [f5]; exact hr)]
      rw [getElem!_pos _ dest (by simpa using hd)]; simp
    intro hst
    have henv := (h1.1 dest ⟨hd, hsd⟩).2.2.2.2.2.1 hsend
    have := (hst.2.1 _ ⟨invBSigned crypto (addr := addr) codec st _ henv, by rw [next_length];
                                                                               exact hd,
      by rw [next_is_some]; exact hsd⟩).1
    simp only at this
    rw [hnode] at this
    simp [EphemeralVoteImplementation.init] at this

theorem firstPendingVoteBetween_stable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (id : NodeID) (src : NodeID)
    (h1 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar crypto codec st)
    (h2 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False))) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let evt := firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes id src
    let evt' := firstPendingVoteBetween crypto codec st'.sched.pendingm
      st'.nodes id src
    evt.isSome = true ∧
    evt.get! ∈ pendingVotesBetween codec st'.sched.pendingm id src
    →
    evt = evt' := by
  intro st' evt evt' ⟨hs, hin'⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
  have hevt : evt = some e := he
  replace he : firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes id src =
      some e := he
  rw [hevt, Option.get!_some] at hin'
  have hin := stepsFirstPendingVoteMem crypto codec _ _ _ _ e he
  have hec := stepsFirstVoteCreated crypto codec _ _ _ _ e he
  have hg : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.send.isSome = true := by
    simp only [firstPendingVoteBetween] at he
    split_ifs at he with hh
    all_goals exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  obtain ⟨hsl, hss, hssend⟩ := hg
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((EphemeralVoteImplementation.program).handle codec)
      st tr
  have hss' : st'.nodes[src]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hss
  have hnf :=
      stepsNodeFacts (addr := addr) crypto codec st tr src (stepsRetireFalse st tr src hret)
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
  set data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get! with hdata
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
      EnumeratedNetwork.MessageEvent) ∈ pendingVotesBetween codec st.sched.pendingm id src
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
      obtain ⟨-, ctx, l, -, -, tx, ht, -, htm, -⟩ :=
        stepsNewPending crypto (addr := addr) _ st tr _ hxm hxn
      rw [stepsHandleEq] at ht
      rcases stepsHandleTransmitsSent codec _ _ rfl
          (fun i m sg tx h => EnumeratedNetwork.transmitter_mem _ i m sg tx h)
          hssend _ ht with ⟨s', d', p', hm'⟩ | ⟨x, hm'⟩ <;> rw [htm] at hm'
      · have := congrArg codec.dec hm'
        simp only at this
        rw [stepsInv codec h2, stepsInv codec h2] at this
        simp at this
      · have := congrArg codec.dec hm'
        simp only at this
        rw [stepsInv codec h2, stepsInv codec h2] at this
        simp at this
    rw [ite_eq_right h0', hvp' hvp, ite_eq_left hvp]
    exact (ite_eq_left hin').symm

theorem firstPendingRetryBetween_stable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (id : NodeID) (src : NodeID)
    (h1 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar crypto codec st)
    (h2 : Codec.Invertible codec) (h3 : src < st.nodes.length)
    (h4 : st.nodes[src]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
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

end EphemeralRemoveNetwork
