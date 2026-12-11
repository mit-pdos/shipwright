import Lib4.LogManager.Handler

open Runtime (NodeID Time Event Signature Signer)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

theorem verify_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (a : NodeID) (b : Runtime.Message)
    (c : Signature) (h : (codec.dec b).isSome = true) :
    EnumeratedNetwork.verify crypto honest signed a b c () =
      EnumeratedNetwork.verify crypto honest (ProofBuilder.signedFilter codec signed) a b
        c () := by
  have hm : EnumeratedNetwork.Envelope.mk a b ∈ signed ↔
      EnumeratedNetwork.Envelope.mk a b ∈ ProofBuilder.signedFilter codec signed := by
    simp only [ProofBuilder.signedFilter, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨_, ⟨hx, h⟩, rfl⟩
    · rintro ⟨⟨s, m⟩, ⟨hx, _⟩, he⟩
      simp only [EnumeratedNetwork.Envelope.mk.injEq] at he
      rw [he.1, he.2] at hx; exact hx
  simp only [EnumeratedNetwork.verify, hm]

theorem handle_valid_timeout {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (ctx : LogManagerAPI.Context) (vf : Verifier)
    (h1 : match input.evt with | .timeout _ => True | _ => False)
    {ρ : NodeID → Option NodeID}
    (h2 : NetSys ρ input.sys ∧ NetSys ρ { input.sys with verify := vf })
    (h3 : ∀ a b c, (codec.dec b).isSome = true → input.sys.verify a b c
        () = vf a b c ()) :
    let h := hh codec node input
    let h0 := hh codec node { input with env := ∅ }
    h = (h0.1, input.env ∪ h0.2) ∧
    TxEncodingValid codec h0.2 ∧
    h = hh codec node { input with sys := { input.sys with verify := vf } } ∧
    (input.ctx = ctx → h = hh codec node { input with ctx := ctx }) := by
  rcases input with ⟨sys, env, ictx, evt⟩
  rcases evt with _ | etime | _
  · simp at h1
  · have hA := handle_timeout codec node ⟨sys, env, ictx, .timeout etime⟩
      rfl h2.1
    have hB := handle_timeout codec node ⟨sys, ∅, ictx, .timeout etime⟩
      rfl h2.1
    have hC := handle_timeout codec node
      ⟨{ sys with verify := vf }, env, ictx, .timeout etime⟩ rfl h2.2
    dsimp only at hA hB hC ⊢
    have hN : timeoutTxs codec sys.hash vf node ictx etime =
        timeoutTxs codec sys.hash sys.verify node ictx etime := by
      unfold timeoutTxs nudgeTxs
      rw [checkStable_ext codec vf sys.verify _ _ _
        (fun a b c hb => (h3 a b c hb).symm)]
    rw [hN] at hC
    have hE : TxEncodingValid codec
        (routed ρ (timeoutTxs codec sys.hash sys.verify node ictx etime)) :=
      txsOk_encoded codec _
        (txsOk_routed codec ρ _
          (timeoutTxs_ok codec sys.hash sys.verify node ictx etime))
    have hE0 : TxEncodingValid codec ∅ := by
      intro tx htx; simp at htx
    by_cases hi : Idle node ictx
    · simp only [hi, ↓reduceIte] at hA hB hC
      exact
          ⟨by rw [hA, hB]; simp, by
               rw [hB]; exact hE0, by rw [hA, hC], fun hc => by
        subst hc; rfl⟩
    · simp only [hi, ↓reduceIte] at hA hB hC
      exact
          ⟨by rw [hA, hB]; simp, by
               rw [hB]; simpa using hE, by rw [hA, hC], fun hc => by
        subst hc; rfl⟩
  · simp at h1

theorem count_verify (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (rt' : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (h1 : rt'.evt = rt.evt)
    (h2 : ∀ a b c, (codec.dec b).isSome = true → rt.sys.verify a b c () =
        rt'.sys.verify a b c ()) :
    LogManagerImplementation.count codec node rt =
      LogManagerImplementation.count codec node rt' := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases rt' with ⟨sys', env', ctx', evt'⟩
  simp only at h1 h2
  subst h1
  unfold LogManagerImplementation.count LogManagerImplementation.countedVote
  rcases evt' with _ | _ | ⟨m, sg⟩
  · rfl
  · rfl
  · dsimp only
    split_ifs
    · rfl
    rcases codec.dec
        m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;> try rfl
    dsimp only
    split_ifs
    · rfl
    rcases hc : codec.dec
        craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;> try rfl
    dsimp only
    split_ifs
    · rfl
    · dsimp only
      rw [h2 voter craw _ (by simp [hc])]

def McVerifyAgree (codec : Codec.Bytes LogManagerImplementation.Message)
    (v v' : Verifier) : Prop :=
  ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ()

theorem mc_answer_node_eq
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (sys sys' : NodeRuntime.Procedures TxBuf LazySignature)
    (env env' : TxBuf) (ctx : LogManagerAPI.Context)
    (evt : Event) (now : Time) :
    (LogManagerImplementation.answer codec n ⟨sys', env', ctx, evt⟩ now).1 =
      (LogManagerImplementation.answer codec n
          ⟨sys, env, ctx, evt⟩ now).1 := by
  unfold LogManagerImplementation.answer
  rcases evt with _ | _ | ⟨m, sg⟩
  · rfl
  · rfl
  · dsimp only
    rcases codec.dec
        m with _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;> try rfl
    dsimp only
    split_ifs
    · rw [mc_answerStable_node, mc_answerStable_node]
    all_goals rfl

theorem mc_stale_node_eq (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (sys sys' : NodeRuntime.Procedures TxBuf LazySignature)
    (env env' : TxBuf) (ctx ctx' : LogManagerAPI.Context)
    (evt : Event) (E E' : TxBuf) (now : Time)
    (h : McVerifyAgree codec sys.verify sys'.verify) :
    (LogManagerImplementation.answerStaleVote codec n
      ⟨sys', env', ctx', evt⟩ E' now).1 =
      (LogManagerImplementation.answerStaleVote codec n
          ⟨sys, env, ctx, evt⟩ E now).1 := by
  unfold LogManagerImplementation.answerStaleVote
  rcases evt with _ | _ | ⟨m, sg⟩
  · rfl
  · rfl
  · dsimp only
    split_ifs
    · rfl
    rcases codec.dec
        m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;> try rfl
    dsimp only
    split_ifs
    · rfl
    rcases hc : codec.dec
        craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;> try rfl
    dsimp only
    rw [← h voter craw _ (by simp [hc])]
    split_ifs
    · rw [mc_answerStable_node, mc_answerStable_node]
    · rfl

theorem mc_staleVoteAt_eq
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (sys sys' : NodeRuntime.Procedures TxBuf LazySignature)
    (env env' : TxBuf) (ctx ctx' : LogManagerAPI.Context) (evt : Event)
    (now : Time) (h : McVerifyAgree codec sys.verify sys'.verify) :
    StaleVoteAt codec n ⟨sys', env', ctx', evt⟩ now =
      StaleVoteAt codec n ⟨sys, env, ctx, evt⟩ now := by
  unfold StaleVoteAt
  rcases evt with _ | _ | ⟨m, sg⟩
  · rfl
  · rfl
  · dsimp only
    rcases codec.dec
        m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;> try rfl
    dsimp only
    rcases hc : codec.dec
        craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;> try rfl
    dsimp only
    rw [← h voter craw _ (by simp [hc])]

theorem mc_staleTxs_eq (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (sys sys' : NodeRuntime.Procedures TxBuf LazySignature)
    (env env' : TxBuf) (ctx ctx' : LogManagerAPI.Context) (evt : Event)
    (now : Time) (h : McVerifyAgree codec sys.verify sys'.verify) :
    staleTxs codec n ⟨sys', env', ctx', evt⟩ now =
      staleTxs codec n ⟨sys, env, ctx, evt⟩ now := by
  unfold staleTxs
  rw [mc_staleVoteAt_eq codec n sys sys' env env' ctx ctx' evt now h]

theorem mc_voterFetchTxs_eq
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (sys sys' : NodeRuntime.Procedures TxBuf LazySignature)
    (env env' : TxBuf) (ctx ctx' : LogManagerAPI.Context)
    (evt : Event) (h : McVerifyAgree codec sys.verify sys'.verify)
    (hb : ctx'.base = ctx.base) :
    voterFetchTxs codec n ⟨sys', env', ctx', evt⟩ =
      voterFetchTxs codec n ⟨sys, env, ctx, evt⟩ := by
  have hv : VoterFetchAt codec n ⟨sys', env', ctx', evt⟩ =
      VoterFetchAt codec n ⟨sys, env, ctx, evt⟩ := by
    unfold VoterFetchAt
    rcases evt with _ | _ | ⟨m, sg⟩
    · rfl
    · rfl
    · dsimp only
      rcases codec.dec
          m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;> try rfl
      dsimp only
      rcases hc : codec.dec
          craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;> try rfl
      dsimp only
      rw [← h voter craw _ (by simp [hc])]
  unfold voterFetchTxs
  rw [hv]
  simp only [hb]

theorem mc_stabilize_ext (codec : Codec.Bytes LogManagerImplementation.Message)
    (v v' : Verifier) (hash : Runtime.Hasher) (n : LogManagerImplementation.Node)
    (st : Option (SeqNum × Runtime.Message × Runtime.Message))
    (h : McVerifyAgree codec v v') :
    LogManagerImplementation.stabilize codec v' hash n st =
      LogManagerImplementation.stabilize codec v hash n st := by
  unfold LogManagerImplementation.stabilize
  rcases st with _ | ⟨num, cert, state⟩
  · rfl
  · dsimp only
    rw [checkStable_ext codec v v' n.params.size num cert h]

theorem pipe_sys (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (rt' : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : rt'.evt = rt.evt ∧ rt'.ctx = rt.ctx ∧ rt'.sys.clock () =
        rt.sys.clock () ∧ rt'.sys.hash = rt.sys.hash)
    (h2 : ∀ a b c, (codec.dec b).isSome = true → rt.sys.verify a b c () =
        rt'.sys.verify a b c ()) :
    now node rt' = now node rt ∧
    preM codec node rt' = preM codec node rt ∧
    preK codec node rt' = preK codec node rt ∧
    pre4 codec node rt' = pre4 codec node rt ∧
    otherTxs codec node rt' = otherTxs codec node rt ∧
    snapOut codec node rt' = snapOut codec node rt ∧
    postOf codec node rt' = postOf codec node rt := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases rt' with ⟨sys', env', ctx', evt'⟩
  obtain ⟨he, hc, hk, hhash⟩ := h1
  simp only at he hc hk hhash h2
  subst he hc
  have hv : McVerifyAgree codec sys.verify sys'.verify := h2
  have hN : now node ⟨sys', env', ctx', evt'⟩ = now node ⟨sys, env, ctx', evt'⟩ := by
    unfold now; simp only [hk]
  have hM : preM codec node ⟨sys', env', ctx', evt'⟩ =
      preM codec node ⟨sys, env, ctx', evt'⟩ := by
    unfold preM
    exact (count_verify codec _ ⟨sys, env, ctx', evt'⟩
      ⟨sys', env', ctx', evt'⟩ rfl h2).symm
  have hK : preK codec node ⟨sys', env', ctx', evt'⟩ =
      preK codec node ⟨sys, env, ctx', evt'⟩ := by
    unfold preK; rw [hM, hN, mc_answer_node_eq]
  have h4 : pre4 codec node ⟨sys', env', ctx', evt'⟩ =
      pre4 codec node ⟨sys, env, ctx', evt'⟩ := by
    unfold pre4; rw [hK, hN, mc_stale_node_eq codec _ sys sys' env env' ctx'
        ctx' evt' ∅ ∅ _ hv]
  have hO : otherTxs codec node ⟨sys', env', ctx', evt'⟩ =
      otherTxs codec node ⟨sys, env, ctx', evt'⟩ := by
    unfold otherTxs
    simp only
    rw [hN, hM, hK, mc_staleTxs_eq codec _ sys sys' env env' ctx'
      ctx' evt' _ hv,
      mc_voterFetchTxs_eq codec _ sys sys' env env' ctx' ctx' evt' hv rfl]
  have hSO : snapOut codec node ⟨sys', env', ctx', evt'⟩ =
      snapOut codec node ⟨sys, env, ctx', evt'⟩ := by
    unfold snapOut snapIn; simp only; rw [h4, hhash]
  have hP : postOf codec node ⟨sys', env', ctx', evt'⟩ =
      postOf codec node ⟨sys, env, ctx', evt'⟩ := by
    unfold postOf; simp only; rw [hSO, hhash, mc_stabilize_ext codec _ _ _ _ _ hv]
  exact ⟨hN, hM, hK, h4, hO, hSO, hP⟩

private theorem hv_txsOk_union
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (a b : Finset Tx) (ha : TxsOk codec a)
    (hb : TxsOk codec b) : TxsOk codec (a ∪ b) := by
  intro tx htx
  rcases Finset.mem_union.1 htx with h | h
  · exact ha tx h
  · exact hb tx h

theorem handle_valid_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (ctx : LogManagerAPI.Context) (vf : Verifier)
    (h1 : match input.evt with | .timeout _ => False | _ => True)
    {ρ : NodeID → Option NodeID}
    (h2 : NetSys ρ input.sys ∧ NetSys ρ { input.sys with verify := vf })
    (h3 : ∀ a b c, (codec.dec b).isSome = true → input.sys.verify a b c
        () = vf a b c ()) :
    let h := hh codec node input
    let h0 := hh codec node { input with env := ∅ }
    h = (h0.1, input.env ∪ h0.2) ∧
    TxEncodingValid codec h0.2 ∧
    h = hh codec node { input with sys := { input.sys with verify := vf } } ∧
    (input.ctx = ctx → h = hh codec node { input with ctx := ctx }) := by
  rcases input with ⟨sys, env, ictx, evt⟩
  have hA := handle_other codec node ⟨sys, env, ictx, evt⟩ h1 h2.1
  have hB := handle_other codec node ⟨sys, ∅, ictx, evt⟩ h1 h2.1
  have hC :=
      handle_other codec node ⟨{ sys with verify := vf }, env, ictx, evt⟩ h1
      h2.2
  obtain ⟨-, -, -, b4, bO, -, bP⟩ :=
    pipe_sys codec node ⟨sys, env, ictx, evt⟩ ⟨sys, ∅, ictx, evt⟩
      ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ _ _ => rfl)
  obtain ⟨-, -, -, c4, cO, -, cP⟩ :=
    pipe_sys codec node ⟨sys, env, ictx, evt⟩
      ⟨{ sys with verify := vf }, env, ictx, evt⟩ ⟨rfl, rfl, rfl, rfl⟩ h3
  dsimp only at hA hB hC b4 bO bP c4 cO cP ⊢
  rw [bO, bP] at hB
  rw [cO, cP] at hC
  have hOk : TxsOk codec
      (otherTxs codec node ⟨sys, env, ictx, evt⟩ ∪
        castTxs codec sys.hash node ictx) := by
    refine hv_txsOk_union codec _ _
      (unsigned_txsOk codec _ (otherTxs_shape codec node _)) ?_
    · unfold castTxs
      dsimp only
      split
      · exact voteTxs_ok codec _ _ _ _
      · intro tx htx; simp at htx
  refine ⟨?_, ?_, ?_, fun hc => ?_⟩
  · refine Prod.ext (by rw [hA.1, hB.1]) ?_
    rw [hA.2, hB.2]
    simp
  · rw [hB.2, Finset.empty_union]
    exact txsOk_encoded codec _ (txsOk_routed codec ρ _ hOk)
  · exact Prod.ext (by rw [hA.1, hC.1]) (by rw [hA.2, hC.2])
  · subst hc; rfl

theorem mc_nowStable_ext (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (input' : NodeRuntime.QueryInput LazySignature)
    (h1 : input'.evt = input.evt) (h2 : ∀ a b c, (codec.dec b).isSome = true →
      input.sys.verify a b c () = input'.sys.verify a b c ())
    (h3 : input'.sys.hash = input.sys.hash) :
    LogManagerImplementation.nowStableHelper codec node input () =
      LogManagerImplementation.nowStableHelper codec node input' () := by
  rcases input with ⟨sys, evt⟩
  rcases input' with ⟨sys', evt'⟩
  simp only at h1 h2 h3
  subst h1
  unfold LogManagerImplementation.nowStableHelper
      LogManagerImplementation.countedVote
  simp only [h3]
  rcases evt' with _ | _ | ⟨m, sg⟩
  · rfl
  · rfl
  · dsimp only
    by_cases hl : sg.length ≠ 1
    · simp only [ne_eq] at hl ⊢
      simp only [hl, not_false_eq_true, ↓reduceIte]
      rcases codec.dec
          m with _ | ⟨_ | _ | _ | _ | ⟨snum, scert⟩⟩ <;> try rfl
      dsimp only
      split
      · rcases RuntimeLibrary.unpackPair scert with _ | ⟨c, s⟩
        · rfl
        · dsimp only
          rw [checkStable_ext codec sys.verify sys'.verify _ _ _ h2]
      · rfl
    · simp only [ne_eq, Decidable.not_not] at hl ⊢
      simp only [hl, not_true_eq_false, ↓reduceIte]
      rcases codec.dec m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | ⟨snum, scert⟩⟩ <;>
        try rfl
      · dsimp only
        split_ifs
        · rfl
        rcases hc : codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
          try rfl
        dsimp only
        split_ifs
        · rfl
        · dsimp only
          rw [h2 voter craw _ (by simp [hc])]
      · dsimp only
        split
        · rcases RuntimeLibrary.unpackPair scert with _ | ⟨c, s⟩
          · rfl
          · dsimp only
            rw [checkStable_ext codec sys.verify sys'.verify _ _ _ h2]
        · rfl

theorem mc_installedAt_ext (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input input' : NodeRuntime.QueryInput LazySignature)
    (h : ∀ a b c, (codec.dec b).isSome = true →
      input.sys.verify a b c () = input'.sys.verify a b c ())
    (h3 : input'.sys.hash = input.sys.hash) :
    LogManagerImplementation.installedAt codec node input =
      LogManagerImplementation.installedAt codec node input' := by
  funext wf d run st
  unfold LogManagerImplementation.installedAt
  rcases st with _ | ⟨num, cert, state⟩
  · rfl
  · dsimp only
    rw [checkStable_ext codec input.sys.verify input'.sys.verify _ _ _ h, h3]

theorem mc_handle_query_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (evt : Event)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (sign : Runtime.Signer LazySignature) :
    let csys : ProgramQuery.Cryptography LazySignature :=
      { sign := sign, verify := EnumeratedNetwork.verifyKey crypto honest signed, hash := crypto.hash }
    let csysv : ProgramQuery.Cryptography LazySignature :=
      { sign := sign,
        verify := EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed), hash := crypto.hash }
    LogManagerImplementation.interface codec node { sys := csys, evt := evt } =
      LogManagerImplementation.interface codec node
        { sys := csysv, evt := evt } := by
  intro csys csysv
  set dir := node.params.dir
  have hv : ∀ a b c, (codec.dec b).isSome = true →
      dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) a b c () =
        dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) a b c () :=
    fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
      (fun src => verify_filter crypto codec honest signed src b c hb)
  set i1 : NodeRuntime.QueryInput LazySignature :=
    { sys := { sign := sign,
               verify := dir.verifier (EnumeratedNetwork.verifyKey crypto honest
                 signed), hash := crypto.hash },
      evt := evt } with hi1
  set i2 : NodeRuntime.QueryInput LazySignature :=
    { sys := { sign := sign,
               verify := dir.verifier (EnumeratedNetwork.verifyKey crypto honest
                 (ProofBuilder.signedFilter codec signed)), hash := crypto.hash },
      evt := evt } with hi2
  have e1 : ProgramQuery.Input.atNodes dir { sys := csys, evt := evt } = i1 :=
    rfl
  have e2 : ProgramQuery.Input.atNodes dir { sys := csysv, evt := evt } = i2 :=
    rfl
  unfold LogManagerImplementation.interface
  rw [e1, e2]
  unfold LogManagerImplementation.interfaceHelper
  have hC : LogManagerImplementation.checkCheckpoint codec node i1 =
      LogManagerImplementation.checkCheckpoint codec node i2 := by
    funext num cert; ext u : 2
    cases u
    simp only [LogManagerImplementation.checkCheckpoint]
    split
    · rfl
    · simp only [checkStable_ext codec i1.sys.verify i2.sys.verify
        node.params.size num cert hv]
      rfl
  have hS : LogManagerImplementation.nowStable codec node i1 =
      LogManagerImplementation.nowStable codec node i2 := by
    funext u; ext v : 2
    cases u
    cases v
    exact mc_nowStable_ext codec node i1 i2 rfl hv rfl
  rw [hC, hS, mc_installedAt_ext codec node i1 i2 hv rfl]

theorem handle_valid_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (inputb : Runtime.Input Buffer LogManagerAPI.Context LazySignature)
    (ctx : LogManagerAPI.Context) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    ProofBuilder.ProgramHandleValidAt LogManagerImplementation.program
      LogManagerImplementation.interface crypto codec Eq Eq node inputb ctx
        honest signed time := by
  set dir := node.params.dir with hdir
  set vf := dir.verifier (EnumeratedNetwork.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)) with hvf
  set sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes dir
    with hsys
  have hT : ∀ (s : NodeRuntime.Procedures Buffer LazySignature),
      s.transmit = sys.transmit → ∀ e i m sg,
        s.transmit e i m sg = EnumeratedNetwork.nodeTransmit dir e i m sg := by
    intro s hs e i m sg
    rw [hs, hsys, Runtime.Procedures.atNodes_transmit]
    simp only [EnumeratedNetwork.procedures, EnumeratedNetwork.transmitter_transmit]
  have hns : NetSys (below dir.size) (idOf dir sys) ∧
      NetSys (below dir.size) { idOf dir sys with verify := vf } :=
    ⟨⟨fun _ => rfl, idTransmit_routed _⟩, ⟨fun _ => rfl, idTransmit_routed _⟩⟩
  have hv : ∀ a b c, (codec.dec b).isSome = true →
      dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) a b c () =
        dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) a b c () :=
    fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
      (fun src => verify_filter crypto codec honest signed src b c hb)
  rcases inputb with ⟨sys0, env, ictx, evt⟩
  have key :
      let input : NodeRuntime.Input TxBuf LogManagerAPI.Context
          LazySignature := ⟨idOf dir sys, ∅, ictx, evt⟩
      let h := hh codec node input
      let h0 := hh codec node { input with env := ∅ }
      h = (h0.1, input.env ∪ h0.2) ∧
      TxEncodingValid codec h0.2 ∧
      h = hh codec node { input with sys := { input.sys with verify := vf } } ∧
      (input.ctx = ctx → h = hh codec node { input with ctx := ctx }) := by
    rcases evt with _ | etime | ⟨m, s⟩
    · exact handle_valid_other crypto codec node _ ctx _ trivial hns hv
    · exact handle_valid_timeout crypto codec node _ ctx _ trivial hns hv
    · exact handle_valid_other crypto codec node _ ctx _ trivial hns hv
  obtain ⟨-, k2, k3, k4⟩ := key
  have L : ∀ (s : NodeRuntime.Procedures Buffer LazySignature)
      (e : Buffer) (c : LogManagerAPI.Context), s.transmit = sys.transmit →
      LogManagerImplementation.handleHelper codec node
          { sys := s, env := e, ctx := c, evt := evt } =
        Prod.map id (fun x => e ∪ lift dir x)
          (hh codec node { sys := idOf dir s, env := ∅, ctx := c, evt := evt }) :=
    fun s e c hs => handleHelper_lift codec node dir s e c evt (hT s hs)
  refine ⟨?_, ?_, ?_, ?_, mc_handle_query_filter crypto codec node evt
      honest signed _⟩
  · show LogManagerImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      ((LogManagerImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).1,
        env ∪ (LogManagerImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2)
    rw [L sys env ictx rfl, L sys ∅ ictx rfl]
    simp only [Finset.empty_union]
    rfl
  · show ProofBuilder.TransmissionEncodingValidBuffer codec
      (LogManagerImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2
    rw [L sys ∅ ictx rfl]
    simpa using lift_valid codec dir _ k2
  · show LogManagerImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      LogManagerImplementation.handleHelper codec node
        { sys := { sys with verify := vf }, env := env, ctx := ictx,
          evt := evt }
    rw [L sys env ictx rfl, L { sys with verify := vf } env ictx rfl]
    exact congrArg _ k3
  · intro hc
    show LogManagerImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      LogManagerImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ctx, evt := evt }
    rw [L sys env ictx rfl, L sys env ctx rfl]
    exact congrArg _ (k4 hc)

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) :
    ProofBuilder.ProgramHandleValid LogManagerImplementation.program
      LogManagerImplementation.interface crypto codec Eq Eq := by
  intro node inputb ctx honest signed time
  exact handle_valid_at crypto codec node inputb ctx honest signed time

end LogManagerRemoveNetwork
