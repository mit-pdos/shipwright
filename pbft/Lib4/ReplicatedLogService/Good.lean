import Lib4.ReplicatedLogService.BadStep
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

private theorem gd_ite_le (c : Prop) [Decidable c] (a b : Nat) (h : c → a < b) :
    (if c then a else b) ≤ b := by
  split
  · exact Nat.le_of_lt (h ‹_›)
  · exact Nat.le_refl _

theorem good_mc_extra {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : ∀ id, id ∈ mst.extra.clocks → mst.extra.clocks.get! id ≤ mst.time)
    (h4 : ∀ k, Dafny.IMap.Mem mst.extra.learn k → (mst.extra.learn k).get! ≤
        mst.time + mst.delay) :
    let c' := AbstractCore.nextClocks mst mtr
    let l' := AbstractCore.nextLearn pcall crypto codec mst mtr
    (∀ id, id ∈ c' → c'.get! id ≤ mst.time) ∧
    (∀ k, Dafny.IMap.Mem l' k → (l' k).get! ≤ mst.time + mst.delay) := by
  have _ := h1
  refine ⟨?_, ?_⟩
  · intro id hid
    revert hid
    simp only [AbstractCore.nextClocks]
    split
    · split
      next hc =>
        intro hid
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_eq]
        split
        · simp only [Option.get!_some]; exact hc.1
        · have := h2 id (by simp_all)
          simpa [Dafny.Map.get!] using this
      · exact h2 id
    · exact h2 id
  · have hr :
        ∀ k, (AbstractCore.learnAt pcall crypto codec mst mtr k).isSome =
        true → (AbstractCore.learnAt pcall crypto codec mst mtr k).get! ≤
          mst.time + mst.delay := by
      intro k
      have hp : ∀ x, mst.extra.learn k = some x → x ≤ mst.time + mst.delay :=
          fun x hx => by
        have := h4 k (by simp only [Dafny.IMap.Mem, hx, Option.isSome_some])
        rwa [hx, Option.get!_some] at this
      clear h1 h2 h4
      suffices H :
          ∀ x, AbstractCore.learnAt pcall crypto codec mst mtr k =
          some x → x ≤ mst.time + mst.delay by
        intro hs; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
        rw [hx, Option.get!_some]; exact H x hx
      intro x hx
      dsimp only [AbstractCore.learnAt] at hx
      split_ifs at hx with c1 c2 c3 c4
      all_goals
        first
        | (cases hx; exact Nat.le_refl _)
        | (cases hx; exact c4.2)
        | (cases hx; exact Nat.le_of_lt ‹(some _).isSome = true ∧ _›.2)
        | exact absurd ‹none.isSome = true ∧ _›.1 Bool.false_ne_true
        | (cases hx; exact hp _ (Dafny.IMap.get_eq _ _ ‹_›))
    intro k hk
    simp only [AbstractCore.nextLearn, Dafny.IMap.Mem, Dafny.IMap.ofPred]
        at hk ⊢
    split at hk
    · rename_i hs; simp only [hs, ↓reduceIte, Option.get!_some]; exact hr k hs
    · simp at hk

theorem gd_qy_unfold {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt q.first.first ∧
    AbstractCore.QueryValid (mpc pcall0 codec)
      (coreCodec codec) (mSt st) id evt (mqy q) ∧
    AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
      (epochCodec codec) (eSt st) id evt q.second :=
  query_children wf pcall0 cparams crypto codec st id evt q h1

theorem gd_lock1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (dest : Nat) (ctx : JoinToExample.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition NN) :
    AbstractProtocol2OptionalBroadcast.lockstep1 codec (.local_ dest ctx l) =
      .local_ dest ctx.first (match l with
        | .message c s msg p =>
          (match codec.dec msg with | some (.view _) => .message c s msg p
                                     | _ => .interrupt)
        | l => l) := by
  cases l with
  | message c s msg p =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep1]
    rcases codec.dec msg with _ | (_ | _) <;> rfl
  | _ => rfl

theorem gd_ep_qy_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    let est := eSt st
    let node := est.nodes[id]!.get!
    let pcall := pcall0.second (epochCodec codec)
    (∀ e : Nat, (q.second.voted e = true ↔ e ∈ node.voted)) ∧
    (∀ bound : Nat, q.second.maxVoted bound =
        AbstractEpochs.maxVotedOf node bound) ∧
    (∀ (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) (pf : ViewProof),
      (q.second.checkEpoch cp e pf () = true ↔
          pcall.Check est.extra.priv cp e pf)) ∧
    (∀ (e : Nat) (pf : ViewProof),
      q.second.merge e pf = AbstractEpochs.mergeOf pcall est.extra.priv e pf) ∧
    AbstractEpochs.CheckMonotonicInPayload pcall est.extra.priv ∧
    AbstractEpochs.CheckEpochZero pcall est.extra.priv ∧
    AbstractEpochs.AmplifiesAuthentic pcall est id ∧
    (∀ cp : EpochMultiviewAPI.CheckPayloadAtQ, q.second.nowVote cp =
        (match (generalizing := false) evt with
         | .message msg sigs =>
           if ((epochCodec codec).dec msg).isSome = true then
             pcall.amplifies est.extra.priv cp id msg sigs
           else
             none
         | _ => none)) ∧
    AbstractEpochs.CheckSecure pcall est ∧
    ∀ cp : EpochMultiviewAPI.CheckPayloadAtQ,
      AbstractEpochs.NowCertificateOkAt (epochCodec codec) pcall
        est id evt node cp (q.second.nowCertificate cp) := by
  have hq := (gd_qy_unfold wf pcall0 cparams crypto codec st id evt q h1).2.2
  obtain ⟨⟨-, -, hl1⟩, hs1, -⟩ := nodes_honest st
  have hh : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hl1]; exact h2.1, by rw [(hs1 id h2.1).2.2]; exact h2.2⟩
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!, hh, and_self,
      ↓reduceIte] at hq
  exact hq

theorem good_log_is {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    let lpcall := pcall0.first.first (logCodec codec)
    st'.extra.first.first = AbstractLog.nextExtra lpcall crypto
        (logCodec codec) (lSt st) ltr ∧
    (CtxOk st (stepCtx (M := M) tr) → AbstractLog.ContextStep lpcall (lSt st) ltr) ∧
    (match tr.base, qy with
     | .local_ dest _ l, some q =>
       ltr = { base := .local_ dest (cCtx wf crypto codec tr q).first.first
                 (relabel l
                     (match l with | .message _ _ msg _ => IsLogMsg codec
                                    msg | _ => True)),
               abs := tr.abs.first.first }
     | _, _ => True) := by
  have hcs := child_step_frame wf pcall0 cparams crypto codec st tr qy (by
    revert h1; rcases tr.base with _ | _ <;> simp)
  have hlab := child_labels_le wf pcall0 cparams crypto codec st tr qy (by
    revert h1; rcases tr.base with _ | _ <;> simp) h1 h2
  have hctx := context_ok wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 hlab ⊢
  obtain ⟨hl, -⟩ := hlab
  obtain ⟨⟨hlen, -, -⟩, hs, -⟩ := nodes_honest st
  have hh : dest < (lSt st).nodes.length ∧
      (lSt st).nodes[dest]!.isSome = true :=
    ⟨by rw [hlen]; exact h1.1, by rw [(hs dest h1.1).1]; exact h1.2⟩
  refine ⟨?_, hctx, hl⟩
  rw [hcs.2.2.2.1]
  simp only [AbstractLog.nextBase_old, hl, hh, and_self,
      not_true_eq_false, ↓reduceIte]

theorem good_maxVoted_in (node : AbstractEpochs.Node) (bound : Nat) :
    (AbstractEpochs.maxVotedOf node bound).isSome = true →
      (AbstractEpochs.maxVotedOf node bound).get! ∈ node.voted := by
  induction bound with
  | zero =>
    rw [AbstractEpochs.maxVotedOf]
    split
    · simpa
    · simp
  | succ b ih =>
    rw [AbstractEpochs.maxVotedOf]
    split
    · simpa
    · simpa using ih

theorem gd_wake_is {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query)
    (h : (wake codec evt q).isSome = true) : (wake codec evt q).get! =
      q.first.second.second.epoch () := by
  revert h
  simp only [wake]
  split_ifs <;> simp

private theorem gd_voted_le_max {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h4 : InvarHelper wf pcall0 codec st)
    (h : NodeID) (e : Nat)
    (hh : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (he : e ∈ st.nodes[h]!.get!.second.voted) : e ≤ maxEpoch st := by
  have hix := h4.2.2.2.2.1
  have hep := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact hep.2.2.1 e h ⟨(hix.2.2.1 h e hh).2 he, hh.1, hh.2⟩

private theorem gd_cast_le_max {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h4 : InvarHelper wf pcall0 codec st) (e : Nat)
    (hc : AbstractEpochs.HonestCastAt (eSt st) e) : e ≤ maxEpoch st := by
  have hep := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨h, hl, hs, hin⟩ := (AbstractEpochs.honestCastAt_iff _ _).1 hc
  obtain ⟨⟨-, -, hlen⟩, hsome, -⟩ := nodes_honest st
  rw [hlen] at hl
  rw [(hsome h hl).2.2] at hs
  exact hep.2.2.1 e h ⟨hin, hl, hs⟩

theorem good_stop_above {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    match qy with
    | some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let voting := ReplicatedLogServiceRestriction.voting codec evt q
      (voting.isSome = true → voting.get! ≤ maxEpoch st) ∧
      (∀ e : Nat, e > maxEpoch st →
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          voting e = true)
    | none => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 ⊢
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ id ctx l) = evt at *
  have hqp := query_parts wf pcall0 cparams crypto codec st id evt q h3 h1
  have hmc : q.first.second.second.epoch () = st.nodes[id]!.get!.first.second.second.epoch :=
      hqp.2.2.2.2.2.2.1.1
  have hep := gd_ep_qy_at wf pcall0 cparams crypto codec st id evt q h3 h1
  obtain ⟨⟨-, -, hlen⟩, hsome, hget⟩ := nodes_honest st
  have hen : (eSt st).nodes[id]!.get! = st.nodes[id]!.get!.second :=
      (hget id h1).2.2
  have hvote : (ReplicatedLogServiceRestriction.voting codec evt q).isSome =
      true → (ReplicatedLogServiceRestriction.voting codec evt q).get! ≤
      maxEpoch st := by
    intro hv
    revert hv
    simp only [ReplicatedLogServiceRestriction.voting]
    split
    next hw =>
      intro _
      simp only [Bool.and_eq_true] at hw
      rw [gd_wake_is codec evt q hw.1, hmc]
      exact (maxEpoch_is st id h1).1 id h1
    · intro hv
      rw [hep.2.2.2.2.2.2.2.1] at hv ⊢
      revert hv
      cases evt with
      | message msg sigs =>
        simp only
        split
        · intro hv
          exact gd_cast_le_max wf pcall0 codec st h4 _
              (hep.2.2.2.2.2.2.1 _ msg sigs hv)
        · simp
      | _ => simp
  refine ⟨hvote, fun e he => ?_⟩
  simp only [ReplicatedLogServiceImplementation.stop, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_le]
  refine ⟨fun hmv => ?_, fun hv => ?_⟩
  · rw [hep.2.1, hen] at hmv ⊢
    have hin := good_maxVoted_in _ _ hmv
    have := gd_voted_le_max wf pcall0 codec st h4 id _ h1 hin
    omega
  · have := hvote hv
    omega

theorem gd_adopt_gt (c : Option (Nat × ViewProof)) (x : Nat) :
    (if (c.isSome && decide (c.get!.1 > x)) = true then c else none).isSome =
      true →
      (if (c.isSome && decide (c.get!.1 > x)) = true then c else none).get!.1 >
        x := by
  split
  · rename_i hc; intro _; simp only [Bool.and_eq_true, decide_eq_true_eq]
        at hc; exact hc.2
  · simp

theorem gd_stepEpoch_is {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) : ((stepAdopting codec evt q).isSome = true →
      (stepAdopting codec evt q).get!.1 > q.first.second.second.epoch () ∧
      stepEpoch codec evt q = (stepAdopting codec evt q).get!.1) ∧
    ((stepAdopting codec evt q).isSome = false → stepEpoch codec evt q =
        q.first.second.second.epoch ()) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · revert h
    dsimp only [stepAdopting, ReplicatedLogServiceImplementation.adopting]
    exact gd_adopt_gt _ _
  · simp only [stepEpoch, h, ↓reduceIte]
  · simp only [stepEpoch, h, Bool.false_eq_true, ↓reduceIte]

theorem good_stepEpoch_below {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      stepEpoch codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ≤
          st'.nodes[dest]!.get!.first.second.second.epoch
    | _, _ => True := by
  have hv := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr qy h1 h2
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 ⊢
  simp only [StepViewsM] at hv
  obtain ⟨hlen, hsome, hm, hnode, -, -, -⟩ := hv
  refine ⟨hlen, by rw [hsome dest h1.1]; exact h1.2, ?_⟩
  merge_norm
  rw [hnode]
  have hqp := query_parts wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hmc : q.first.second.second.epoch () =
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second).epoch := by
    leaf_norm; exact hqp.2.2.2.2.2.2.1.1
  have hcc := cCtx_shape3 (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec
    ⟨.local_ dest ctx l, abs⟩ q trivial
  set mtr := mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) with hmtr
  set mn := CoreView.mergeNode st.nodes[dest]!.get!.first.second
  set evt :=
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)
  obtain ⟨hA1, hA0⟩ := gd_stepEpoch_is codec evt q
  revert hm
  rcases hmb : mtr.base with _ | ⟨mdest, mctx, ml⟩
  · simp
  intro hm
  obtain ⟨-, hto, hctx⟩ := hm
  have hloc :
      match mtr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [hmb]; trivial
  cases l with
  | timeout t =>
    have hml : ∃ t', ml = .timeout t' := by
      cases ml with
      | timeout t' => exact ⟨t', rfl⟩
      | _ => simp [evt, EnumeratedNetwork.transitionEvent] at hto
    obtain ⟨t', rfl⟩ := hml
    have hk := mc_timeout_keeps (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) mtr mn (by rw [hmb]; trivial)
    dsimp only at hk
    rw [hk.1]
    have hix := h4.2.2.2.2.1
    have hep := gd_ep_qy_at wf pcall0 cparams crypto codec st dest evt q h3 h1
    have hcert := (hep.2.2.2.2.2.2.2.2.2
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q))).1
    have hnone : (stepAdopting codec evt q).isSome = false := by
      simp
        only [stepAdopting, ReplicatedLogServiceImplementation.adopting, hcert,
        evt, EnumeratedNetwork.transitionEvent, AbstractEpochs.certificateAt,
        ReplicatedLogServiceImplementation.learnedCert,
        ReplicatedLogServiceImplementation.clientMessage]
      simp
    rw [hA0 hnone, hmc]
  | _ =>
    have hnt : ∀ t, ml ≠ .timeout t := by
      intro t ht; subst ht; simp [evt, EnumeratedNetwork.transitionEvent] at hto
    have hdec := mc_decompose (mpc pcall0 codec) crypto
      (coreCodec codec)
      (mSt st) mtr mn (by
        rw [hmb]; cases ml with
        | timeout t => exact absurd rfl (hnt t)
        | _ => simp)
    have h4e := mcNode4_epoch (mpc pcall0 codec) crypto
        (mSt st) mtr mn hloc
    have h3e := mc3_epoch_is (mSt st) mtr mn hloc
    simp only [hmb] at h4e h3e
    have h43 :
        (mcNode4 (mpc pcall0 codec) crypto (mSt st)
        mtr mn).epoch ≥ (mcNode2 (mSt st) mtr mn).epoch := by
      rcases h4e with h4e | h4e
      · exact Nat.le_of_eq h4e.1.symm
      · exact Nat.le_of_lt h4e.1
    have hnc : mctx.newCertificate = stepAdopting codec evt q := by
      rw [hctx]; exact hcc.2.2.2.2.1
    rw [hnc] at h3e
    have hep : (AbstractCore.nextNodeLocal
        (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st) mtr mn).epoch =
        (mcNode4 (mpc pcall0 codec) crypto (mSt st)
            mtr mn).epoch :=
      hdec.2.2.1
    rw [hep]
    cases hA : (stepAdopting codec evt q).isSome
    · rw [hA0 hA, hmc]
      have : (mcNode2 (mSt st) mtr mn).epoch ≥ mn.epoch := by
        rw [h3e]; split <;> omega
      omega
    · obtain ⟨hgt, hse⟩ := hA1 hA
      rw [hse]
      have : (mcNode2 (mSt st) mtr mn).epoch =
          (stepAdopting codec evt q).get!.1 := by
        rw [h3e, hmc] at *
        simp only [hA, true_and]
        rw [LeafStep.gd_ite_t _ _ (by rw [← hmc]; exact hgt)]
      omega

theorem gd_cCtx_stop {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (dest : Nat)
    (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (q : Query) :
    let tr : Transition P1 P2 P4 Nonce := ⟨.local_ dest ctx l, abs⟩
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr q
    c.first.first.stop = ReplicatedLogServiceImplementation.stop q.second
      (stepTop codec evt q) (voting codec evt q) ∧
    c.first.first.epoch = stepEpoch codec evt q :=
  ⟨rfl, rfl⟩

theorem gd_leaderHonest_same {P1 P2 P4 : Type}
    (st st' : State P1 P2 P4) (e : Nat)
    (hp : st'.extra.first.first.params.leader0 =
        st.extra.first.first.params.leader0)
    (hlen : st'.nodes.length = st.nodes.length)
    (hs : ∀ i, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) : AbstractLog.LeaderHonest (lSt st') e ↔
      AbstractLog.LeaderHonest (lSt st) e := by
  obtain ⟨⟨hl, -, -⟩, hsm, -⟩ := nodes_honest st
  obtain ⟨⟨hl', -, -⟩, hsm', -⟩ := nodes_honest st'
  have hlo : AbstractLog.leaderOf (lSt st') e =
      AbstractLog.leaderOf (lSt st) e := by
    simp only [AbstractLog.leaderOf, hl, hl', hlen]
    exact congrArg (fun x => ProtocolDefinitions.leader x st.nodes.length e) hp
  rw [AbstractLog.leaderHonest_iff, AbstractLog.leaderHonest_iff]
  simp only [hlo, hl, hl', hlen]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [(hsm _ h1).1, ← hs _ h1, ← (hsm' _ (hlen ▸ h1)).1]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [(hsm' _ (hlen ▸ h1)).1, hs _ h1, ← (hsm _ h1).1]; exact h2

theorem gd_qv {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (dest : Nat) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (h1 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h3 : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
          wf).Qyp crypto codec pcall0) st dest (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx l)) q) :
    ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
      (EnumeratedNetwork.Transition.local_ dest ctx l) (some q) := by
  refine ⟨⟨fun _ => rfl, fun _ => h1⟩, fun q' hq' => ?_⟩
  cases hq'
  exact h3

theorem good_log_future {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : GoodInvar st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    (∀ k, Dafny.IMap.Mem st'.extra.first.first.sent k → k.2 ≤ maxEpoch st') ∧
    (∀ k, k ∈ st'.extra.first.first.unstable →
      k.2 ≤ maxEpoch st' ∨ ¬ AbstractLog.LeaderHonest (lSt st') k.2 ∨
        k.1 < maxLow st') := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hlog := good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hstop :=
      good_stop_above wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hbelow :=
      good_stepEpoch_below wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hcs := child_step_frame wf pcall0 cparams crypto codec st tr qy (by
    revert h1; rcases tr.base with _ | _ <;> simp)
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hlog hstop hbelow hcs ⊢
  obtain ⟨hext, hctxs, hltr⟩ := hlog
  obtain ⟨hlen', hsome', hse⟩ := hbelow
  obtain ⟨-, -, -, -, -, -, hlen, hsome, -⟩ := hcs
  have hshape := gd_cCtx_stop (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec
      dest ctx l abs q
  simp only at hshape
  have hqv := gd_qv wf pcall0 cparams crypto codec st dest ctx l q h1 h3
  have hgrow := maxEpoch_grows wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) dest h4 hqv h1
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)
  set evt :=
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)
  have hd' : dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true :=
      ⟨hlen' ▸ h1.1, hsome'⟩
  have hmax' := (maxEpoch_is st' dest hd').1 dest hd'
  have hseM : stepEpoch codec evt q ≤ maxEpoch st' := le_trans hse hmax'
  obtain ⟨-, -, -, -, hsent, hunst⟩ := h5
  have hlh : ∀ e, AbstractLog.LeaderHonest (lSt st') e ↔
      AbstractLog.LeaderHonest (lSt st) e :=
    fun e => gd_leaderHonest_same st st' e (by rw [hext]; rfl) hlen hsome
  have hxl := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) hqv
  have hmono : maxLow st' ≥ maxLow st :=
    maxLow_mono st st' hxl.1 hxl.2.1 (fun h hh => (hxl.2.2 h hh).2.2.2)
  have hlowle : ∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st.nodes[h]!.get!.first.second.first.ledger.low ≤ maxLow st' :=
    fun h hh => le_trans ((maxLow_is st).1 h hh) hmono
  have hlow :
      (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first.low =
      st.nodes[dest]!.get!.first.second.first.ledger.low := by
    rw [cCtx_low wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial]
    exact (query_low_win wf pcall0 crypto codec st dest _ q h3 h1).1
  have hret : RetiredBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  obtain ⟨⟨hll, -, -⟩, hlsome, hlget⟩ := nodes_honest st
  rw [hext]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [AbstractLog.nextExtra, Dafny.IMap.Mem] at hk
    simp only [AbstractLog.nextSent] at hk
    rw [hltr] at hk
    simp only [apply_ite (fun o : Option ViewValue => o.isSome = true),
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
        ite_false_right,
      and_true] at hk
    rcases hk with hold | hhp
    · have := hsent k hold.1
      omega
    · obtain ⟨⟨hpa, -, -⟩, -⟩ := hhp
      simp only [AbstractLog.ProposeAt] at hpa
      rw [← hpa.2, hshape.2]
      exact hseM
  · intro k hk
    simp only [AbstractLog.nextExtra, AbstractLog.nextUnstable,
        Set.mem_ofPred_eq] at hk
    obtain ⟨hk1, -⟩ := hk
    rw [hlh]
    by_contra hcon
    simp only [not_or, not_not, not_le, not_lt] at hcon
    obtain ⟨hgt, hlead, hge⟩ := hcon
    rcases hk1 with hold | hks
    · rcases hunst k hold with h | h | h
      · unfold SeqNum at *; omega
      · exact h hlead
      · unfold SeqNum at *; omega
    · apply hks
      have hdl := hlowle dest h1
      refine ⟨?_, ?_, Or.inr ?_⟩
      · rw [hltr]
        simp only
        rw [hshape.1]
        exact hstop.2 k.2 (by omega)
      · rw [hltr]
        simp only
        rw [hlow]
        unfold SeqNum at *; omega
      · rw [hltr]
        simp only [AbstractLog.PerturbAt, not_or]
        refine ⟨not_not.2 hlead, ?_, ?_, ?_, ?_⟩
        · simp only [AbstractLog.ProposeAt, not_and]
          intro _ he
          rw [hshape.2] at he
          unfold SeqNum at *; omega
        · generalize relabel l _ = l'
          cases l' with
          | message c s msg p =>
            simp only [not_and]
            intro _ hs
            have := hsent (k.1, k.2) hs
            simp only at this
            unfold SeqNum at *; omega
          | _ => simp
        · rw [hlow]; unfold SeqNum at *; omega
        · intro hlr
          obtain ⟨hlh0, hin⟩ := (AbstractLog.leaderRetired_iff _ _ _).1 hlr
          obtain ⟨hL1, hL2⟩ := (AbstractLog.leaderHonest_iff _ _).1 hlh0
          rw [hll] at hL1
          rw [(hlsome _ hL1).1] at hL2
          rw [(hlget _ ⟨hL1, hL2⟩).1] at hin
          have := hret _ _ ⟨hL1, hL2, hin⟩
          have := hlowle _ ⟨hL1, hL2⟩
          unfold SeqNum at *; omega

theorem goodInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : GoodInvar st) :
    GoodInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hfut :=
      good_log_future wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5
  have hlog := good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hcs := child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy (by
    revert h1; rcases tr.base with _ | _ <;> simp)
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hlog hfut hcs ⊢
  simp only [StepViewsM] at hv
  obtain ⟨-, -, hm, hnode, hml, hparams, hother⟩ := hv
  obtain ⟨hstab, htime, hdelay, -, hmc, -, hlen, hsome, -⟩ := hcs
  obtain ⟨hext, -, -⟩ := hlog
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)
  set mtr :=
      mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
  obtain ⟨g1, g2, g3, g5, -, -⟩ := h5
  revert hm
  rcases hmb : mtr.base with _ | ⟨mdest, mctx, ml⟩
  · simp
  intro hm
  obtain ⟨rfl, -, -⟩ := hm
  have hloc :
      match mtr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [hmb]; trivial
  have hd : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true := by
    obtain ⟨⟨-, hl, -⟩, hs, -⟩ := nodes_honest_m st
    exact ⟨by rw [hl]; exact h1.1, by rw [(hs mdest h1.1).2.1]; exact h1.2⟩
  have hmc' : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
      st'.extra.first.second.second.clocks =
        AbstractCore.nextClocks (mSt st) mtr ∧
      st'.extra.first.second.second.learn = AbstractCore.nextLearn
        (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st) mtr := by
    merge_norm
    rw [hmc]
    simp only [AbstractCore.nextBase, honestNode_iff_guard, hmb, hd,
        and_self, not_true_eq_false, ↓reduceIte]
    exact ⟨hparams, trivial⟩
  have hex := good_mc_extra (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) mtr (by rw [hmb]; exact hd) g3 g5
  simp only at hex
  refine ⟨?_, ?_, ?_, ?_, hfut.1, hfut.2⟩
  · rw [hext, hmc'.1]; exact g1
  · intro h hh
    have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨hlen ▸ hh.1, by rw [← hsome h (hlen ▸ hh.1)]; exact hh.2⟩
    rw [htime]
    by_cases hhd : h = mdest
    · subst hhd
      merge_norm
      rw [hnode]
      obtain ⟨a, b, c, d⟩ := g2 h hh0
      have ht := good_mc_times (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        mtr (CoreView.mergeNode st.nodes[h]!.get!.first.second) hloc ⟨a, b, c⟩
      leaf_norm at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2, gd_arr_step _ _ _ _ _ _ hloc
        (show ArrOk (CoreView.mergeNode st.nodes[h]!.get!.first.second) from d)⟩
    · rw [hother h ⟨hh0.1, hhd, hh0.2⟩]
      exact g2 h hh0
  · rw [hmc'.2.1, htime]; exact hex.1
  · rw [hmc'.2.2, htime, hdelay]; exact hex.2

theorem goodInvar_nonlocal {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : GoodInvar st) :
    GoodInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  simp only at hfr
  obtain ⟨-, hdel, -, -, htime⟩ := hfr
  have hle :
      st.time ≤ (nextState wf pcall0 cparams crypto codec st tr qy).time := by
    unfold Time at *
    split_ifs at htime <;> omega
  have hsame :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes = st.nodes ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first =
        st.extra.first.first ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.second =
        st.extra.first.second := by
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · have := child_step_global wf pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy trivial
      simp only at this
      exact ⟨this.1, this.2.2.2.2.2.1, this.2.2.2.1⟩
    · have := byzantine_local wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy h1
      simp only at this
      exact ⟨this.2.2.2, this.1, this.2.1⟩
  set st' := nextState wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hn, hv, hc⟩ := hsame
  have hmax : maxEpoch st' = maxEpoch st := by
    simp only [maxEpoch, hn]
    exact maxEpoch_same_nodes st st' st.nodes.length hn
  have hlh : ∀ e, AbstractLog.LeaderHonest (lSt st') e ↔
      AbstractLog.LeaderHonest (lSt st) e :=
    fun e => gd_leaderHonest_same st st' e (by rw [hv]) (by rw [hn])
      (fun i _ => by rw [hn])
  have hlow : maxLow st' ≥ maxLow st :=
    maxLow_mono st st' (by rw [hn]) (fun i _ => by rw [hn])
      (fun h _ => by rw [hn])
  obtain ⟨g1, g2, g3, g5, g6, g7⟩ := h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv, hc]; exact g1
  · intro h hh
    rw [hn] at hh ⊢
    obtain ⟨a, b, c, d⟩ := g2 h hh
    unfold Time at *
    exact ⟨by omega, by omega, c, d⟩
  · intro id hid
    rw [hc] at hid ⊢
    have := g3 id hid
    unfold Time at *
    omega
  · intro k hk
    rw [hc] at hk ⊢
    have := g5 k hk
    unfold Time at *
    omega
  · intro k hk
    rw [hv] at hk
    rw [hmax]; exact g6 k hk
  · intro k hk
    rw [hv] at hk
    rw [hmax, hlh]
    rcases g7 k hk with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Nat.lt_of_lt_of_le h hlow))

theorem gd_cp1_honest
    (ap : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (i : Nat) (a : ReplicatedLogServiceImplementation.ImplParameters)
    (ha : HonestNode ap i a) :
    HonestNode (coreParams ap) i (ReplicatedLogServiceImplementation.ppJ a).1.2.1 := by
  rw [honestNode_map]
  exact ⟨a, ha, rfl⟩

theorem gd_cp0_honest
    (ap : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (i : Nat) (a : ReplicatedLogServiceImplementation.ImplParameters)
    (ha : HonestNode ap i a) :
    HonestNode (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ ap))) i
      (ReplicatedLogServiceImplementation.ppJ a).1.1 := by
  rw [ProofBuilder.Params.mapParams_map, ProofBuilder.Params.computeParams0_map,
    ProofBuilder.Params.computeParams0_map, honestNode_map]
  refine ⟨(ReplicatedLogServiceImplementation.ppJ a).1, ?_, rfl⟩
  rw [honestNode_map]
  refine ⟨ReplicatedLogServiceImplementation.ppJ a, ?_, rfl⟩
  rw [honestNode_map]
  exact ⟨a, ha, rfl⟩

theorem good_leader_init {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
        st) :
    st.extra.first.first.params.leader0 =
      st.extra.first.second.second.params.leader0 := by
  have hl : AbstractLog.Init (lSt st) := h.1.2.1.2
  obtain ⟨-, hsup, -⟩ := hl
  have lpin : ProofBuilder.Params.PublicAt
      SlotMultiviewAPI.Parameters.toPublicParameters (lSt st).extra.params
        (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ
            aparams))) := h.1.2.1.1
  have hpin := (core_init wf pcall0 crypto codec aparams st hpat h).2.1
  have hpos : Partition.count (AbstractLog.seqHonest (lSt st).nodes) > 0 := hsup
  obtain ⟨i, hi, hsi⟩ := (Partition.count1 _).1 hpos
  obtain ⟨⟨hl1, hl2, -⟩, hs, -⟩ := nodes_honest_m st
  have hi0 : i < st.nodes.length := by
    simpa [AbstractLog.seqHonest, EnumeratedNetwork.honestNodes, hl1] using hi
  have hsl : (lSt st).nodes[i]!.isSome = true := by
    simp only [AbstractLog.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
        at hsi
    rw [getElem!_pos (lSt st).nodes i (by rw [hl1]; exact hi0)]
    exact hsi
  have hsm : (mSt st).nodes[i]!.isSome = true := by
    rw [(hs i hi0).2.1, ← (hs i hi0).1]; exact hsl
  obtain ⟨a, ha⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).1
    (honestNode_iff_guard.2 ⟨hi0, by rw [← (hs i hi0).2.1]; exact hsm⟩)
  have hn0 := gd_cp0_honest aparams i a ha
  have hn1 := gd_cp1_honest aparams i a ha
  have hp0 := lpin i _ hn0
  have hp := hpin i _ hn1
  have hlm : (mSt st).extra.params.leader0 =
      (ReplicatedLogServiceImplementation.ppJ a).1.2.1.leader0 :=
    (congrArg CoreAPI.PublicParameters.leader0 hp).symm
  show (lSt st).extra.params.leader0 = (mSt st).extra.params.leader0
  exact (congrArg SlotMultiviewAPI.PublicParameters.leader0 hp0).symm.trans hlm.symm

theorem paramsMatch_init {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
        st) :
    ProofBuilder.Params.PublicAt
      ReplicatedLogServiceAPI.Parameters.toPublicParameters
      (interpretParams st) aparams := by
  have hpin := (core_init wf pcall0 crypto codec aparams st hpat h).2.1
  intro id a ha
  have hp := hpin id _ (gd_cp1_honest aparams id a ha)
  exact ReplicatedLogServiceAPI.PublicParameters.ext
    (congrArg CoreAPI.PublicParameters.capacity hp)
    (congrArg CoreAPI.PublicParameters.allotment hp)
    (congrArg CoreAPI.PublicParameters.period hp)
    (congrArg CoreAPI.PublicParameters.window hp)
    (congrArg CoreAPI.PublicParameters.issuers hp)

theorem goodInvar_init {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
        st) :
    GoodInvar st := by
  have hlead :=
      good_leader_init (Nonce := Nonce) wf pcall0 aparams crypto codec st hpat h
  have hl : AbstractLog.Init (lSt st) := h.1.2.1.2
  have hm : AbstractCore.Init (mSt st) := (core_init wf pcall0 crypto codec aparams st hpat h).2.2
  obtain ⟨hin, hcl, hle, -⟩ := hm
  obtain ⟨-, -, -, -, hsent, hunst, -⟩ := hl
  obtain ⟨⟨-, hl2, -⟩, hs, hg⟩ := nodes_honest_m st
  refine ⟨hlead, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hmi : i < (mSt st).nodes.length ∧ (mSt st).nodes[i]!.isSome = true :=
      ⟨by rw [hl2]; exact hi.1, by rw [(hs i hi.1).2.1]; exact hi.2⟩
    have := (AbstractCore.initNodes_iff _).1 hin i hmi
    have e : CoreView.mergeNode st.nodes[i]!.get!.first.second = AbstractCore.initNode := by
      rw [← (hg i hi).2.1, ← this]
      exact Option.get_eq_get! _ |>.symm
    merge_norm
    rw [e]
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ?_⟩
    simp [ArrOk, AbstractCore.initNode, Dafny.Map.empty]
  · intro id hid
    have : id ∈ (mSt st).extra.clocks := hid
    rw [hcl] at this
    simp [Dafny.Map.empty] at this
  · intro k hk
    have : Dafny.IMap.Mem (mSt st).extra.learn k := hk
    rw [hle] at this
    simp [Dafny.IMap.Mem] at this
  · intro k hk
    have : Dafny.IMap.Mem (lSt st).extra.sent k := hk
    rw [hsent] at this
    simp [Dafny.IMap.Mem] at this
  · intro k hk
    have : k ∈ (lSt st).extra.unstable := hk
    rw [hunst] at this
    simp at this

theorem mul_le_mono (a b c : Nat) (h1 : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h1

theorem timeInvar_init {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
        st) :
    TimeInvar st := by
  have hm : AbstractCore.Init (mSt st) := (core_init wf pcall0 crypto codec aparams st hpat h).2.2
  obtain ⟨hin, -, -, hck, hfe, hde, hsr, hcc⟩ := hm
  obtain ⟨⟨-, hl2, -⟩, hs, hg⟩ := nodes_honest_m st
  have hnode : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      CoreView.mergeNode st.nodes[i]!.get!.first.second = AbstractCore.initNode := by
    intro i hi
    have hmi : i < (mSt st).nodes.length ∧ (mSt st).nodes[i]!.isSome = true :=
      ⟨by rw [hl2]; exact hi.1, by rw [(hs i hi.1).2.1]; exact hi.2⟩
    have := (AbstractCore.initNodes_iff _).1 hin i hmi
    rw [← (hg i hi).2.1, ← this]
    exact Option.get_eq_get! _ |>.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have : Dafny.IMap.Mem (mSt st).extra.ckreach k := hk
    rw [hck] at this; simp [Dafny.IMap.Mem] at this
  · intro k hk
    have : Dafny.IMap.Mem (mSt st).extra.fetchreach k := hk
    rw [hfe] at this; simp [Dafny.IMap.Mem] at this
  · intro k hk
    have : Dafny.IMap.Mem (mSt st).extra.decreach k := hk
    rw [hde] at this; simp [Dafny.IMap.Mem] at this
  · intro k hk
    have : Dafny.IMap.Mem (mSt st).extra.stablereach k := hk
    rw [hsr] at this; simp [Dafny.IMap.Mem] at this
  · intro n h ⟨hn, hh⟩
    exfalso
    obtain ⟨hm, he⟩ := hcc n
    have e : ((mSt st).extra.ckcast n).get! = Dafny.Map.empty := by
      rw [Dafny.IMap.get_eq _ _ hm, Option.get!_some, he]
    have : h ∈ ((mSt st).extra.ckcast n).get! := hh
    rw [e] at this
    simp [Dafny.Map.empty] at this
  · intro h hh _
    merge_norm
    rw [hnode h hh]
    simp [AbstractCore.initNode, ExecutionLedger.init]
  · intro h hh
    merge_norm
    rw [hnode h hh]
    refine ⟨?_, ?_⟩
    · intro d hd; simp [AbstractCore.initNode, Dafny.Map.empty] at hd
    · intro c hc
      simp only [AbstractCore.initNode, ExecutionLedger.init] at hc
      unfold SeqNum at *
      omega

private theorem gd_install_low (l : ExecutionLedger.Ledger) (h : SeqNum)
    (cnts : List ExecutionLedger.Counter) (hh : h > l.low) :
    (ExecutionLedger.install l h cnts).low = h := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  split_ifs with h1 h2 h3 <;> rfl

private theorem gd_witnessed_le {K : Type} (w : K → Option Time) (k : K)
    (time delay x : Nat)
    (h : CoreAPI.witnessed w k time delay = some x) : x ≤
      time + delay := by
  unfold CoreAPI.witnessed at h
  split at h
  · split at h
    · rename_i hc; cases h; exact hc.2
    · cases h
  · cases h

private theorem gd_rearm_le (prev : Option Time) (t : Nat) :
    CoreAPI.rearm prev t ≤ t := by
  unfold CoreAPI.rearm; split
  · rename_i hc; exact Nat.le_of_lt hc.2
  · exact Nat.le_refl _

private theorem gd_of_pred_le {K : Type} (f : K → Option Time) (B : Nat)
    (h : ∀ k x, f k = some x → x ≤ B) :
    ∀ k, Dafny.IMap.Mem
      (Dafny.IMap.ofPred (fun k => (f k).isSome = true) (fun k => (f k).get!))
      k →
      ((Dafny.IMap.ofPred (fun k => (f k).isSome = true) (fun k => (f k).get!))
          k).get! ≤ B := by
  intro k hk
  simp only [Dafny.IMap.Mem, Dafny.IMap.ofPred] at hk ⊢
  split at hk
  next hs =>
    simp only [hs, ↓reduceIte, Option.get!_some]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rw [hx, Option.get!_some]; exact h k x hx
  · simp at hk

private theorem gd_time_aligned_casts {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : CastsBelow st)
    (h5 : ∀ (n : SeqNum) (h : NodeID),
      Dafny.IMap.Mem st.extra.first.second.first.ckcast n ∧
        h ∈ (st.extra.first.second.first.ckcast n).get! →
      period st > 0 → n % period st = 0)
    (h6 : ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      period st > 0 → st.nodes[h]!.get!.first.second.first.ledger.low % period st =
        0)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    ∀ (n : SeqNum) (h : NodeID),
      Dafny.IMap.Mem st'.extra.first.second.first.ckcast n ∧
        h ∈ (st'.extra.first.second.first.ckcast n).get! →
      period st' > 0 → n % period st' = 0 := by
  have hcn := checkpoints_next wf pcall0 cparams crypto codec st tr qy h1 h2 h4
  have hml := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  try simp only at hcn hml ⊢
  have hp : period (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)) =
      period st := by simp only [period]; rw [hml.1]
  intro n h ⟨_, hin⟩ hpos
  rw [hp] at hpos ⊢
  rcases hcn.2.2 n h hin with hold | ⟨hc, -, hn⟩
  · exact h5 n h ⟨h4.1 n, hold⟩ hpos
  · unfold stepCast at hc hn
    dsimp only at hc hn
    split_ifs at hc hn with hcond
    · simp only [Option.get!_some] at hn
      subst hn
      simp only [Bool.and_eq_true, ExecutionLedger.reaches, decide_eq_true_eq,
          beq_iff_eq] at hcond
      exact hcond.1.2.2
    · simp at hc

private theorem gd_time_aligned_lows {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : ∀ (n : SeqNum) (h : NodeID),
      Dafny.IMap.Mem st.extra.first.second.first.ckcast n ∧
        h ∈ (st.extra.first.second.first.ckcast n).get! →
      period st > 0 → n % period st = 0)
    (h5 : ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      period st > 0 → st.nodes[h]!.get!.first.second.first.ledger.low % period st =
        0)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    ∀ h : NodeID, h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true →
      period st' > 0 → st'.nodes[h]!.get!.first.second.first.ledger.low % period st' =
        0 := by
  have hml := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  have hx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only [StepViewsX] at hx
  try simp only at hml
  obtain ⟨hlen, hsome, hid, hoth⟩ := hx
  have hp : period (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)) =
      period st := by simp only [period]; rw [hml.1]
  dsimp only
  intro h ⟨hh1, hh2⟩ hpos
  rw [hp] at hpos ⊢
  rw [hlen] at hh1
  have hh2' : st.nodes[h]!.isSome = true := by rw [← hsome h hh1]; exact hh2
  by_cases hhd : h = dest
  · subst hhd
    rw [hid]
    split_ifs with hc
    swap
    · exact h5 h ⟨hh1, hh2'⟩ hpos
    · simp only [stepLedger, LeafStep.ledgerAfter]
      have hl0 : (stepLedger0 wf codec st h (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest).low =
            st.nodes[h]!.get!.first.second.first.ledger.low := by
        simp only [stepLedger0]; exact LeafStep.step_low _ _ _ _ _ _
      split
      next hstab =>
        have hstab' :
            StepStabilizes wf pcall0 codec st h (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest := by
          simp only [StepStabilizes]; rw [← hl0]; exact hstab
        have hcast := stable_is_cast wf pcall0 cparams crypto codec st h _ q ctx.checkRequest h3
            ⟨hh1, hh2'⟩ hstab'
        simp only [checkpointsOf, Set.mem_ofPred_eq] at hcast
        obtain ⟨num, hc, hm, hin, heq⟩ := hcast
        have hnum : (stepStable codec (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest).get!.1 = num :=
              congrArg Prod.fst heq
        rw [gd_install_low _ _ _ hstab.2.1, hnum]
        exact h4 num hc ⟨hm, hin⟩ hpos
      · rw [hl0]; exact h5 h ⟨hh1, hh2'⟩ hpos
  · rw [hoth h ⟨hh1, hhd, hh2'⟩]
    exact h5 h ⟨hh1, hh2'⟩ hpos

private theorem gd_time_mc_extra {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 :
        (∀ x, Dafny.IMap.Mem mst.extra.ckreach x → (mst.extra.ckreach x).get! ≤
        mst.time + mst.delay))
    (h3 : (∀ x, Dafny.IMap.Mem mst.extra.fetchreach x →
        (mst.extra.fetchreach x).get! ≤ mst.time + mst.delay))
    (h4 : (∀ x, Dafny.IMap.Mem mst.extra.decreach x →
        (mst.extra.decreach x).get! ≤ mst.time + mst.delay))
    (h5 : (∀ x, Dafny.IMap.Mem mst.extra.stablereach x →
        (mst.extra.stablereach x).get! ≤ mst.time + mst.delay)) :
    (∀ x, Dafny.IMap.Mem
      (AbstractCore.nextCkreach pcall crypto codec mst mtr) x →
      ((AbstractCore.nextCkreach pcall crypto codec mst mtr) x).get! ≤
        mst.time + mst.delay) ∧
    (∀ x, Dafny.IMap.Mem
      (AbstractCore.nextFetchreach pcall crypto codec mst mtr) x →
      ((AbstractCore.nextFetchreach pcall crypto codec mst mtr) x).get! ≤
        mst.time + mst.delay) ∧
    (∀ x, Dafny.IMap.Mem
      (AbstractCore.nextDecreach pcall crypto codec mst mtr) x →
      ((AbstractCore.nextDecreach pcall crypto codec mst mtr) x).get! ≤
        mst.time + mst.delay) ∧
    (∀ x, Dafny.IMap.Mem
      (AbstractCore.nextStablereach pcall crypto codec mst mtr) x →
      ((AbstractCore.nextStablereach pcall crypto codec mst mtr)
          x).get! ≤ mst.time + mst.delay) := by
  have _ := h1
  refine ⟨gd_of_pred_le _ _ ?_, gd_of_pred_le _ _ ?_, gd_of_pred_le _ _ ?_,
      gd_of_pred_le _ _ ?_⟩
  · intro k x hx
    simp only [AbstractCore.ckreachAt] at hx
    split_ifs at hx
    all_goals first
      | exact gd_witnessed_le _ _ _ _ _ hx
      | (cases hx; exact gd_rearm_le _ _)
      | (cases hx; rename_i hm; have hb := h2 _ hm
         rwa [Dafny.IMap.get_eq _ _ hm, Option.get!_some] at hb)
  · intro k x hx
    simp only [AbstractCore.fetchreachAt] at hx
    split_ifs at hx
    all_goals first
      | exact gd_witnessed_le _ _ _ _ _ hx
      | (cases hx; exact gd_rearm_le _ _)
      | (cases hx; rename_i hm; have hb := h3 _ hm
         rwa [Dafny.IMap.get_eq _ _ hm, Option.get!_some] at hb)
  · intro k x hx
    simp only [AbstractCore.decreachAt] at hx
    split_ifs at hx
    all_goals first
      | exact gd_witnessed_le _ _ _ _ _ hx
      | (cases hx; exact gd_rearm_le _ _)
      | (cases hx; rename_i hm; have hb := h4 _ hm
         rwa [Dafny.IMap.get_eq _ _ hm, Option.get!_some] at hb)
  · intro k x hx
    simp only [AbstractCore.stablereachAt] at hx
    split_ifs at hx
    all_goals first
      | exact gd_witnessed_le _ _ _ _ _ hx
      | (cases hx; exact gd_rearm_le _ _)
      | (cases hx; rename_i hm; have hb := h5 _ hm
         rwa [Dafny.IMap.get_eq _ _ hm, Option.get!_some] at hb)

theorem timeInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    TimeInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hti : TimeInvar st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcb : CastsBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hti
  have hac := gd_time_aligned_casts wf pcall0 cparams crypto codec st tr qy h1
      h2 h3 hcb t5 t6
  have hal := gd_time_aligned_lows (hcore := hcore) wf pcall0 cparams crypto codec st tr
      qy h1 h2 h3 t5 t6
  have hv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hcs := child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy (by
    revert h1; rcases tr.base with _ | _ <;> simp)
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hcs hac hal ⊢
  simp only [StepViewsM] at hv
  obtain ⟨-, -, hm, hnode, hml, hparams, hother⟩ := hv
  obtain ⟨hstab, htime, hdelay, -, hmc, -, hlen, hsome, -⟩ := hcs
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)
  set mtr :=
      mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
  revert hm
  rcases hmb : mtr.base with _ | ⟨mdest, mctx, ml⟩
  · simp
  intro hm
  obtain ⟨rfl, -, -⟩ := hm
  have hloc :
      match mtr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [hmb]; trivial
  have hd : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true := by
    obtain ⟨⟨-, hl, -⟩, hs, -⟩ := nodes_honest_m st
    exact ⟨by rw [hl]; exact h1.1, by rw [(hs mdest h1.1).2.1]; exact h1.2⟩
  have hmc' : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
      st'.extra.first.second.first.ckreach = AbstractCore.nextCkreach
        (mpc pcall0 codec)
        crypto (coreCodec codec) (mSt st) mtr ∧
      st'.extra.first.second.first.fetchreach = AbstractCore.nextFetchreach
        (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st) mtr ∧
      st'.extra.first.second.first.decreach = AbstractCore.nextDecreach
        (mpc pcall0 codec)
        crypto (coreCodec codec) (mSt st) mtr ∧
      st'.extra.first.second.first.stablereach = AbstractCore.nextStablereach
        (mpc pcall0 codec) crypto (coreCodec codec)
          (mSt st) mtr := by
    merge_norm
    rw [hmc]
    simp only [AbstractCore.nextBase, honestNode_iff_guard, hmb, hd,
        and_self, not_true_eq_false, ↓reduceIte]
    exact ⟨hparams, trivial⟩
  have hex := gd_time_mc_extra (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) mtr (by rw [hmb]; exact hd) t1 t2 t3 t4
  have hp : period st' = period st := by simp only [period]; rw [hmc'.1]
  refine ⟨?_, ?_, ?_, ?_, hac, hal, ?_⟩
  · rw [hmc'.2.1, htime, hdelay]; exact hex.1
  · rw [hmc'.2.2.1, htime, hdelay]; exact hex.2.1
  · rw [hmc'.2.2.2.1, htime, hdelay]; exact hex.2.2.1
  · rw [hmc'.2.2.2.2, htime, hdelay]; exact hex.2.2.2
  · intro h hh
    have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨hlen ▸ hh.1, by rw [← hsome h (hlen ▸ hh.1)]; exact hh.2⟩
    rw [htime, hp]
    by_cases hhd : h = mdest
    · subst hhd
      rw [timeNodeOk_merge, hnode]
      obtain ⟨a, b⟩ := t7 h hh0
      exact ⟨gd_time_answered _ _ _ _ _ _ hloc a,
          mc_snaps_step _ _ _ _ _ _ hloc b⟩
    · rw [hother h ⟨hh0.1, hhd, hh0.2⟩]
      exact t7 h hh0

theorem timeInvar_nonlocal {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : TimeInvar st) :
    TimeInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  simp only at hfr
  obtain ⟨-, hdel, -, -, htime⟩ := hfr
  have hle :
      st.time ≤ (nextState wf pcall0 cparams crypto codec st tr qy).time := by
    unfold Time at *
    split_ifs at htime <;> omega
  have hsame :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes = st.nodes ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.second =
        st.extra.first.second := by
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · have := child_step_global wf pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy trivial
      simp only at this
      exact ⟨this.1, this.2.2.2.1⟩
    · have := byzantine_local wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy h1
      simp only at this
      exact ⟨this.2.2.2, this.2.1⟩
  set st' := nextState wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hn, hc⟩ := hsame
  have hp : period st' = period st := by simp only [period, hc]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h3
  unfold Time at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [hc] at hk ⊢; rw [hdel]
    exact le_trans (g1 k hk) (Nat.add_le_add_right hle _)
  · intro k hk; rw [hc] at hk ⊢; rw [hdel]
    exact le_trans (g2 k hk) (Nat.add_le_add_right hle _)
  · intro k hk; rw [hc] at hk ⊢; rw [hdel]
    exact le_trans (g3 k hk) (Nat.add_le_add_right hle _)
  · intro k hk; rw [hc] at hk ⊢; rw [hdel]
    exact le_trans (g4 k hk) (Nat.add_le_add_right hle _)
  · intro n h hh; rw [hc] at hh; rw [hp]; exact g5 n h hh
  · intro h hh; rw [hn] at hh ⊢; rw [hp]; exact g6 h hh
  · intro h hh
    rw [hn] at hh ⊢; rw [hp]
    obtain ⟨a, b⟩ := g7 h hh
    exact ⟨fun d hd => le_trans (a d hd) hle, b⟩

theorem good_learn_min_exists {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (c : ViewProof) (h : GLearnOk pcall0 codec st c) :
    ∃ v : Nat, GLearnMin pcall0 codec st v := by
  have hex : ∃ v, ∃ c, GLearnOk pcall0 codec st c ∧ gLv st c = v :=
      ⟨_, c, h, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun c' hc' => ?_⟩
  exact Nat.find_min' hex ⟨c', hc', rfl⟩

private theorem gd_ep_checkAt {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractEpochs.CheckSecure (pcall0.second (epochCodec codec)) (eSt st) ∧
    (∀ (e : Nat) (pf : ViewProof), (edgeCheckEpoch q e pf () = true ↔
        (pcall0.second (epochCodec codec)).Check st.extra.second.priv
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
              (mqy q)) e pf)) := by
  obtain ⟨-, -, hc, -, -, -, -, -, hs, -⟩ :=
      gd_ep_qy_at wf pcall0 cparams crypto codec st id evt q h1 h2
  exact ⟨hs, fun e pf => hc _ e pf⟩

theorem good_adopt_voted {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : qy.isSome = true)
    (h4 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False) :
    match tr.base with
    | .local_ id _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      st'.nodes[id]!.get!.first.second.second.epoch ≥
          st.nodes[id]!.get!.first.second.second.epoch ∧
      (st'.nodes[id]!.get!.first.second.second.epoch >
        st.nodes[id]!.get!.first.second.second.epoch →
        ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
          st'.nodes[id]!.get!.first.second.second.epoch - 1 ∈
            st.nodes[h]!.get!.second.voted)
    | .global _ => True := by
  have hea := mc_epoch_after wf pcall0 cparams crypto codec st tr qy h2 h3 h4 h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h2.elim
  rcases qy with _ | q
  · simp at h3
  simp only at h2 h4 hea ⊢
  obtain ⟨hlen, hsome, hor⟩ := hea
  leaf_norm at hor
  refine ⟨hlen, hsome, ?_, ?_⟩
  · rcases hor with ⟨he, -⟩ | ⟨he, -⟩ <;> omega
  · intro hgt
    rcases hor with ⟨he, -⟩ | ⟨-, hchk⟩
    · omega
    · have hix := h1.2.2.2.2.1
      obtain ⟨hsec, hc⟩ :=
          gd_ep_checkAt wf pcall0 cparams crypto codec st id _ q h4 h2
      have := checked_below_max pcall0 codec st _ _ _ hix
        h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsec (by omega) ((hc _ _).1 hchk)
      exact this.2

theorem query_at_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    qy.isSome = true ∧
    (match tr.base, qy with
     | .local_ dest _ _, some q =>
       ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
         crypto codec pcall0) st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
     | _, _ => True) := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · exact h2.elim
  obtain ⟨ha, hb⟩ := h1
  simp only at ha hb h2 ⊢
  have hs := ha.1 h2
  refine ⟨hs, ?_⟩
  rcases qy with _ | q
  · simp at hs
  · exact hb q rfl

theorem ep_checkAt {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractEpochs.CheckSecure (pcall0.second (epochCodec codec)) (eSt st) ∧
    (∀ (e : Nat) (pf : ViewProof), (edgeCheckEpoch q e pf () = true ↔
        (pcall0.second (epochCodec codec)).Check st.extra.second.priv
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
              (mqy q)) e pf)) :=
  gd_ep_checkAt wf pcall0 cparams crypto codec st id evt q h1 h2

theorem good_epoch_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      maxEpoch st ∉ st.nodes[h]!.get!.second.voted) :
    maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
      maxEpoch st := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hns := no_skip wf pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨h0, hh0⟩ := honest_exists st h1.2.2.2.2.1.1
  have hgr :=
      maxEpoch_grows wf pcall0 cparams crypto codec st tr qy h0 h1 h2 hh0
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  simp only at hfr
  obtain ⟨-, -, hlen, hsome, -⟩ := hfr
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  by_contra hne
  have he1 : maxEpoch st' = maxEpoch st + 1 := by omega
  have hh0' : h0 < st'.nodes.length ∧ st'.nodes[h0]!.isSome = true :=
    ⟨by rw [hlen]; exact hh0.1, by rw [hsome h0 hh0.1]; exact hh0.2⟩
  obtain ⟨hm, hhm1, hhm2, hme⟩ := (maxEpoch_is st' h0 hh0').2
  have hhm : hm < st'.nodes.length ∧ st'.nodes[hm]!.isSome = true :=
      ⟨hhm1, hhm2⟩
  have hhm0 : hm < st.nodes.length ∧ st.nodes[hm]!.isSome = true :=
    ⟨by rw [← hlen]; exact hhm.1, by
         rw [← hsome hm (hlen ▸ hhm.1)]; exact hhm.2⟩
  have hle := (maxEpoch_is st h0 hh0).1 hm hhm0
  rcases htr : tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · have := child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, abs⟩ qy trivial
    simp only at this
    rw [htr] at hst'
    have hn : st'.nodes = st.nodes := by rw [hst']; exact this.1
    have : st'.nodes[hm]!.get!.first.second.second.epoch =
        st.nodes[hm]!.get!.first.second.second.epoch := by rw [hn]
    omega
  · by_cases hon : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
    · rw [htr] at h2 hst'
      have hq := query_at_local wf pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy h2 hon
      obtain ⟨hqs, hqp⟩ := hq
      rcases qy with _ | q
      · simp at hqs
      have hv := stepViewsM_at (hcore := by rw [← htr]; exact hcore) wf pcall0 cparams
        crypto codec st ⟨.local_ id ctx l, abs⟩ (some q) hon rfl
      have hav := good_adopt_voted wf pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q) h1 hon rfl hqp
      simp only [StepViewsM] at hv
      simp only at hav
      rw [← hst'] at hv hav
      by_cases hmi : hm = id
      · subst hmi
        obtain ⟨-, -, -, hup⟩ := hav
        obtain ⟨h, hh1, hh2, hvt⟩ := hup (by omega)
        rw [hme, he1, Nat.add_sub_cancel] at hvt
        exact h3 h ⟨hh1, hh2⟩ hvt
      · have := hv.2.2.2.2.2.2 hm ⟨hhm0.1, hmi, hhm0.2⟩
        have : st'.nodes[hm]!.get!.first.second.second.epoch =
            st.nodes[hm]!.get!.first.second.second.epoch := by rw [this]
        omega
    · have := byzantine_local wf pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy hon
      simp only at this
      rw [htr] at hst'
      have hn : st'.nodes = st.nodes := by rw [hst']; exact this.2.2.2
      have : st'.nodes[hm]!.get!.first.second.second.epoch =
          st.nodes[hm]!.get!.first.second.second.epoch := by rw [hn]
      omega

theorem gd_wake_susp {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query)
    (h : (wake codec evt q).isSome = true) : q.first.second.second.epoch () <
      q.first.second.second.suspected () := by
  revert h
  simp only [wake]
  split_ifs with hc <;> simp_all

private theorem gd_voting_ne {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h5 : CGVote st)
    (hv : (voting codec evt q).isSome = true) :
    (voting codec evt q).get! ≠ maxEpoch st := by
  have hqp := query_parts wf pcall0 cparams crypto codec st id evt q h3 h2
  have hmh := hqp.2.2.2.2.2.2.1
  have hep := gd_ep_qy_at wf pcall0 cparams crypto codec st id evt q h3 h2
  intro heq
  revert hv heq
  simp only [voting]
  split
  next hw =>
    intro _ heq
    simp only [Bool.and_eq_true] at hw
    rw [gd_wake_is codec evt q hw.1] at heq
    have h1' := gd_wake_susp codec evt q hw.1
    rw [hmh.2.2.1, hmh.1] at h1'
    rw [hmh.1] at heq
    have := (h5 id h2).1
    omega
  · intro hv heq
    rw [hep.2.2.2.2.2.2.2.1] at hv heq
    revert hv heq
    cases evt with
    | message msg sigs =>
      simp only
      split
      · intro hv heq
        obtain ⟨h, hl, hs, hin⟩ := (AbstractEpochs.honestCastAt_iff _ _).1
            (hep.2.2.2.2.2.2.1 _ msg sigs hv)
        obtain ⟨⟨-, -, hlen⟩, hsome, -⟩ := nodes_honest st
        rw [hlen] at hl
        rw [(hsome h hl).2.2] at hs
        have := (h1.2.2.2.2.1.2.2.1 h _ ⟨hl, hs⟩).1 hin
        rw [heq] at this
        exact (h5 h ⟨hl, hs⟩).2 this
      · simp
    | _ => simp

theorem good_voted_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : qy.isSome = true)
    (h4 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h5 : CGVote st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    ∀ h : NodeID, h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true →
      maxEpoch st ∉ st'.nodes[h]!.get!.second.voted := by
  have hix := h1.2.2.2.2.1
  have hes := ep_step wf pcall0 cparams crypto codec st tr qy h2 h3 h4
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h2.elim
  rcases qy with _ | q
  · simp at h3
  simp only at h2 h4 hes ⊢
  obtain ⟨hlen, hsome, hother, hvoted, -⟩ := hes
  refine ⟨hlen, fun h hh => ?_⟩
  have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
    ⟨hlen ▸ hh.1, by rw [← hsome h (hlen ▸ hh.1)]; exact hh.2⟩
  by_cases hid : h = id
  · subst hid
    rw [hvoted]
    simp only [Set.mem_union, not_or]
    refine ⟨(h5 h hh0).2, ?_⟩
    split
    next hv =>
      simp only [Set.mem_singleton_iff]
      exact fun he => gd_voting_ne wf pcall0 cparams crypto codec st h _ q h1 h2
          h4 h5 hv he.symm
    · simp
  · rw [hother h ⟨hh0.1, hh0.2, hid⟩]
    exact (h5 h hh0).2

theorem good_mc_suspect {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (e dt slack : Nat)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : node.suspected ≤ e ∧ node.epoch ≤ e ∧ node.suspected ≤ node.epoch + 1)
    (h3 : node.time ≤ mst.time ∧ mst.time ≤ dt + 1)
    (h4 : node.epoch = e →
      AbstractCore.bound node mst.extra.params mst.nodes.length > slack ∧
      ∀ k, k ∈ node.since → node.since.get! k + slack ≥ dt + 1) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).suspected ≤ e := by
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  · have hn : (∃ t, l = .timeout t) ∨ (∀ t, l ≠ .timeout t) := by
      cases l <;> simp
    rcases hn with ⟨t, rfl⟩ | hn
    · simp only [AbstractCore.nextNodeLocal, hb]
      split
      · exact h2.1
      next hc =>
        simp only [not_or, not_lt] at hc
        have htle : (if t > node.time then t else node.time) ≤ dt + 1 := by
          unfold Time at *; split <;> omega
        generalize (if t > node.time then t else node.time) = tm at htle ⊢
        simp only [AbstractCore.suspect]
        split
        next hov =>
          simp only
          by_cases he : node.epoch = e
          · exfalso
            obtain ⟨hB, hs⟩ := h4 he
            obtain ⟨key, ⟨hk1, hk2⟩, _, hlt⟩ := hov.1
            have := hs key hk2
            rw [Dafny.Map.get!_eq_get _ _ hk2] at this
            unfold Time at *
            omega
          · omega
        · exact h2.1
    · have a := mcNode3_keeps mst mtr node (by simp [hb])
      have b := mcNode4_keeps pcall crypto mst mtr node (by simp [hb])
      have d := mc_next_keeps pcall crypto codec mst mtr node (by
        simp only [hb]; cases l with
        | timeout t => exact absurd rfl (hn t)
        | _ => simp)
      dsimp only at a b d
      omega

theorem good_suspect_kept {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (dt : Nat)
    (h1 : GoodInvar st)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : qy.isSome = true)
    (h4 : CGVote st ∧ GoodStatic st (maxEpoch st))
    (h5 : st.time ≤ dt + 1)
    (h6 : match tr.base with
      | .local_ dest _ _ =>
        st.nodes[dest]!.get!.first.second.second.epoch = maxEpoch st →
          ∀ k, k ∈ st.nodes[dest]!.get!.first.second.second.since →
            st.nodes[dest]!.get!.first.second.second.since.get! k + bStar st +
              st.delay + 1 ≥ dt
      | .global _ => False)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    match tr.base with
    | .local_ dest _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.first.second.second.suspected ≤ maxEpoch st
    | .global _ => True := by
  have hv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h2 h3
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h2.elim
  rcases qy with _ | q
  · simp at h3
  simp only at h2 h6 ⊢
  simp only [StepViewsM] at hv
  obtain ⟨hlen, hsome, hm, hnode, -, hparams, -⟩ := hv
  refine ⟨hlen, by rw [hsome dest h2.1]; exact h2.2, ?_⟩
  merge_norm
  rw [hnode]
  set mtr :=
      mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
  obtain ⟨-, hgi, -⟩ := h1
  obtain ⟨ht, -, hsus, -⟩ := hgi dest h2
  obtain ⟨hcg, hstat⟩ := h4
  obtain ⟨hep, -⟩ := maxEpoch_is st dest h2
  have hsus' := (hcg dest h2).1
  have hep' := hep dest h2
  have hloc :
      match mtr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert hm; rcases mtr.base with _ | _ <;> simp
  refine good_mc_suspect (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) mtr
    (CoreView.mergeNode st.nodes[dest]!.get!.first.second) (maxEpoch st) dt
      (bStar st + st.delay + 2) hloc
    ⟨hsus', hep', hsus⟩ ⟨ht, h5⟩ ?_
  intro he
  refine ⟨?_, ?_⟩
  · have hl : (mSt st).nodes.length = st.nodes.length := by
      simp [mSt]
    have hb : AbstractCore.bound (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
        (mSt st).extra.params (mSt st).nodes.length =
          ProtocolDefinitions.duration st.extra.first.second.second.params.vduration
          st.nodes.length (maxEpoch st) := by
      simp only [AbstractCore.bound, hparams, hl, he]
    rw [hb]
    have := hstat.2.2
    unfold Time at *
    leaf_norm at *
    omega
  · intro k hk
    have := h6 he k hk
    unfold Time at *
    leaf_norm at *
    omega

theorem good_all_committed {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (num : SeqNum)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    (AbstractLog.AllCommittedAfter (pcall0.first.first (logCodec codec)) crypto
        (logCodec codec) (lSt st) ltr num ↔
      AllDone (nextState wf pcall0 cparams crypto codec st tr qy) num) := by
  have hlog := good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hcs := child_step_frame wf pcall0 cparams crypto codec st tr qy (by
    revert h1; rcases tr.base with _ | _ <;> simp)
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hlog hcs ⊢
  obtain ⟨-, -, hltr⟩ := hlog
  obtain ⟨-, -, -, -, -, -, hlen, hsome, hnodes⟩ := hcs
  obtain ⟨⟨hl1, -, -⟩, hs, hg⟩ := nodes_honest st
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)
  set ltr :=
      lTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
  have key : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.first.done =
        (match ltr.base with
         | .local_ dest _ _ =>
           if i = dest then (AbstractLog.nextNodeLocal
                              (pcall0.first.first (logCodec codec)) crypto
             (logCodec codec) (lSt st) ltr (lSt st).nodes[i]!.get!).done
           else (lSt st).nodes[i]!.get!.done
         | .global _ => (lSt st).nodes[i]!.get!.done) := by
    intro i hi
    rw [(hnodes i hi).1, (hg i hi).1, hltr]
    simp only [AbstractLog.nextNode]
    split <;> rfl
  rw [AbstractLog.allCommittedAfter_iff]
  constructor
  · intro hall h hh
    have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨hlen ▸ hh.1, by rw [← hsome h (hlen ▸ hh.1)]; exact hh.2⟩
    rw [key h hh0]
    exact hall h ⟨by rw [hl1]; exact hh0.1, by rw [(hs h hh0.1).1]; exact hh0.2⟩
  · intro hall h hh
    have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨by rw [← hl1]; exact hh.1, by
           rw [← (hs h (by rw [← hl1]; exact hh.1)).1]; exact hh.2⟩
    have :=
        hall h ⟨by rw [hlen]; exact hh0.1, by rw [hsome h hh0.1]; exact hh0.2⟩
    rw [key h hh0] at this
    exact this

theorem good_log_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : st.stable = true ∧ CGVote st ∧ CGStable st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    let L := st.extra.first.first
    let L' := st'.extra.first.first
    let lpcall := pcall0.first.first (logCodec codec)
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    (∀ n : SeqNum, n ≥ maxLow st → (n, e) ∉ L'.unstable) ∧
    (∀ k, Dafny.IMap.Mem L.sent k ∧ k.1 ≥ maxLow st → Dafny.IMap.Mem L'.sent k ∧
        (L'.sent k).get! = (L.sent k).get!) ∧
    (∀ n : SeqNum,
      Dafny.IMap.Mem L'.sent (n, e) ∧ ¬ Dafny.IMap.Mem L.sent (n, e) →
      AbstractLog.HonestProposeAt lpcall (lSt st) ltr n e) ∧
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem L.sent (n, e) ∧
        Dafny.IMap.Mem L.deadlines (n, e) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem L'.deadlines (n, e) ∧
        (L'.deadlines (n, e)).get! ≤ (L.deadlines (n, e)).get! ∧
      (st.time ≤ (L.deadlines (n, e)).get! + 1 → st.time ≤
          (L'.deadlines (n, e)).get! + 1)) ∧
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem L'.sent (n, e) ∧
        ¬ Dafny.IMap.Mem L.sent (n, e) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem L'.deadlines (n, e) ∧
        st.time ≤ (L'.deadlines (n, e)).get! + 1 ∧
      (L'.deadlines (n, e)).get! ≤ st.time + 5 * st.delay + 6) := by
  have hlog := good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hstop :=
      good_stop_above wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hac := fun n => good_all_committed wf pcall0 cparams crypto codec st tr
      qy n h1 h2 h3 h4
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hlog hstop hac ⊢
  obtain ⟨hext, hctxs, hltr⟩ := hlog
  have hshape := gd_cCtx_stop (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec
      dest ctx l abs q
  simp only at hshape
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)
  set ltr :=
      lTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
  set evt :=
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)
  set lpcall := pcall0.first.first (logCodec codec)
  set e := maxEpoch st
  obtain ⟨hstab, hcgv, hcgs⟩ := h5
  have hnstop :
      ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
      (voting codec evt q) e = true := by
    have hep := gd_ep_qy_at wf pcall0 cparams crypto codec st dest evt q h3 h1
    obtain ⟨⟨-, -, -⟩, -, hget⟩ := nodes_honest st
    have hen : (eSt st).nodes[dest]!.get! = st.nodes[dest]!.get!.second :=
        (hget dest h1).2.2
    simp only [ReplicatedLogServiceImplementation.stop, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_le]
    refine ⟨fun hmv => ?_, fun hv => ?_⟩
    · rw [hep.2.1, hen] at hmv ⊢
      have hin := good_maxVoted_in _ _ hmv
      have hle := gd_voted_le_max wf pcall0 codec st h4 dest _ h1 hin
      have hne : (AbstractEpochs.maxVotedOf st.nodes[dest]!.get!.second
          (stepTop codec evt q)).get! ≠ e := fun he =>
          (hcgv dest h1).2
          (by rw [show maxEpoch st = e from rfl, ← he]; exact hin)
      omega
    · have hle := hstop.1 hv
      have hne := gd_voting_ne wf pcall0 cparams crypto codec st dest evt q
          h4 h1 h3 hcgv hv
      omega
  have hlow :
      (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first.low ≤
      maxLow st := by
    rw [cCtx_low wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial,
      (query_low_win wf pcall0 crypto codec st dest _ q h3 h1).1]
    exact (maxLow_is st).1 dest h1
  have hnr : ∀ n : SeqNum, n ≥ maxLow st →
      ¬ AbstractLog.Retires lpcall (lSt st).time ltr n := by
    intro n hn hr
    rw [hltr] at hr
    simp only [AbstractLog.Retires] at hr
    unfold SeqNum at *
    omega
  have hkeep : ∀ n : SeqNum, n ≥ maxLow st →
      AbstractLog.KeepsStable lpcall (lSt st) ltr n e := by
    intro n hn
    refine ⟨?_, ?_, Or.inl hstab⟩
    · rw [hltr]
      simp only
      rw [hshape.1]
      exact hnstop
    · rw [hltr]
      simp only
      unfold SeqNum at *
      omega
  have hunst : ∀ n : SeqNum, n ≥ maxLow st →
      (n, e) ∉ (AbstractLog.nextExtra lpcall crypto (logCodec codec) (lSt st)
          ltr).unstable := by
    intro n hn hn'
    simp only [AbstractLog.nextExtra, AbstractLog.nextUnstable,
        Set.mem_ofPred_eq] at hn'
    rcases hn'.1 with h | h
    · exact hcgs n hn h
    · exact h (hkeep n hn)
  have hLe : (lSt st).extra = st.extra.first.first := rfl
  have hnu : ∀ n : SeqNum, n ≥ maxLow st →
      (n, e) ∉ AbstractLog.nextUnstable lpcall (lSt st) ltr := hunst
  have hsent :
      (AbstractLog.nextExtra lpcall crypto (logCodec codec) (lSt st) ltr).sent =
      AbstractLog.nextSent lpcall (lSt st) ltr := by
    simp only [AbstractLog.nextExtra]
  have hnew : ∀ n : SeqNum, Dafny.IMap.Mem
        (AbstractLog.nextExtra lpcall crypto (logCodec codec) (lSt st) ltr).sent
        (n, e) ∧ ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
      AbstractLog.HonestProposeAt lpcall (lSt st) ltr n e := by
    intro n ⟨hn1, hn2⟩
    simp only [Dafny.IMap.Mem] at hn2
    rw [hsent] at hn1
    simp only [Dafny.IMap.Mem, AbstractLog.nextSent, hLe, hn2,
      Bool.false_eq_true, false_and, false_or] at hn1
    revert hn1
    split
    · rename_i hc; intro _; exact hc.1
    · simp
  rw [hext]
  refine ⟨hunst, ?_, hnew, ?_, ?_⟩
  · intro k ⟨hk, hk1⟩
    simp only [Dafny.IMap.Mem] at hk
    have hr := hnr k.1 hk1
    rw [hsent]
    simp only [Dafny.IMap.Mem, AbstractLog.nextSent, hLe, hk, hr, false_and,
      not_false_eq_true, true_or, ↓reduceIte, Option.isSome_some,
        Option.get!_some, and_self]
  · intro n ⟨hnl, hs, hd, hnd⟩
    have hnac : ¬ AbstractLog.AllCommittedAfter lpcall crypto (logCodec codec)
        (lSt st) ltr n := fun h => hnd ((hac n).1 h)
    simp only [Dafny.IMap.Mem] at hs hd
    simp only [AbstractLog.nextExtra, Dafny.IMap.Mem, AbstractLog.nextDeadlines,
      AbstractLog.nextDeadlineAt]
    generalize (if (ltr.abs.deadlines (n, e)).isSome = true then some
                                                                  (ltr.abs.deadlines (n, e)).get!
      else none) = w
    have c0 : ¬ AbstractLog.Retires lpcall (lSt st).time ltr n :=
      fun h => hnr n hnl h
    have c1 : ¬(AbstractLog.AllCommittedAfter lpcall crypto (logCodec codec)
          (lSt st) ltr n ∨
        (n, e) ∈ AbstractLog.nextUnstable lpcall (lSt st) ltr) := by
      simp only [not_or]; exact ⟨hnac, hnu n hnl⟩
    have c2 : ((lSt st).extra.deadlines (n, e)).isSome = true ∧
        ((lSt st).extra.sent (n, e)).isSome = true := ⟨hd, hs⟩
    rw [LeafStep.gd_ite_f _ _ c0, LeafStep.gd_ite_f _ _ c1, LeafStep.gd_ite_t _ _ c2]
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, true_and, hLe]
    have ht : (lSt st).time = st.time := rfl
    rw [ht]
    unfold Time at *
    split_ifs <;> omega
  · intro n ⟨hnl, hn1, hn2, hnd⟩
    have hnac : ¬ AbstractLog.AllCommittedAfter lpcall crypto (logCodec codec)
        (lSt st) ltr n := fun h => hnd ((hac n).1 h)
    have hhp := hnew n ⟨hn1, hn2⟩
    simp only [Dafny.IMap.Mem] at hn2
    have hn2' : st.extra.first.first.sent (n, e) = none :=
        Option.not_isSome_iff_eq_none.1 hn2
    simp only [AbstractLog.nextExtra, Dafny.IMap.Mem, AbstractLog.nextDeadlines,
      AbstractLog.nextDeadlineAt]
    generalize (if (ltr.abs.deadlines (n, e)).isSome = true then some
                                                                  (ltr.abs.deadlines (n, e)).get!
      else none) = w
    have c0 : ¬ AbstractLog.Retires lpcall (lSt st).time ltr n :=
      fun h => hnr n hnl h
    have c1 : ¬(AbstractLog.AllCommittedAfter lpcall crypto (logCodec codec)
          (lSt st) ltr n ∨
        (n, e) ∈ AbstractLog.nextUnstable lpcall (lSt st) ltr) := by
      simp only [not_or]; exact ⟨hnac, hnu n hnl⟩
    have c2 : ¬ (((lSt st).extra.deadlines (n, e)).isSome = true ∧
        ((lSt st).extra.sent (n, e)).isSome = true) := fun h => by
      rw [hLe, hn2'] at h; simp at h
    have c3 : AbstractLog.HonestProposeAt lpcall (lSt st) ltr n e ∧
        ¬((lSt st).extra.sent (n, e)).isSome = true ∧ (lSt st).stable = true :=
      ⟨hhp, by rw [hLe, hn2']; simp, hstab⟩
    rw [LeafStep.gd_ite_f _ _ c0, LeafStep.gd_ite_f _ _ c1, LeafStep.gd_ite_f _ _ c2, LeafStep.gd_ite_t _ _ c3]
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, true_and]
    have ht : (lSt st).time = st.time := rfl
    have hdl : (lSt st).delay = st.delay := rfl
    rw [ht, hdl]
    unfold Time at *
    by_cases hw : w.isSome = true ∧
        AbstractLog.ValidAcquire w.get! st.time st.delay
    · rw [LeafStep.gd_ite_t _ _ hw]; have :=
                             hw.2; simp only [AbstractLog.ValidAcquire] at this
      unfold Time at this; omega
    · rw [LeafStep.gd_ite_f _ _ hw]; omega

theorem good_covers {P1 P4 : Type} (lst : AbstractLog.State P1)
    (epcall : AbstractEpochs.PrivateCall P4) (est : AbstractEpochs.State P4)
    (log : LogAPI.Query) (mc : CoreAPI.Query)
    (ep : EpochMultiviewAPI.Query) (u : LogAPI.UnsealQ) (dest : NodeID)
    (stop : Nat → Bool) (fa : Partition.T) (num : SeqNum)
    (w : Nat) (x : ViewValue) (e : Nat) (cert : ViewProof)
    (h1 : IXFacts lst epcall est log mc ep u)
    (h2 : FlagsCounted lst est dest stop fa num w x) (h3 : w < e)
    (h4 : ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc)
      e cert () = true ∧ (ep.merge e cert).isSome = true) :
    num ≥ (ep.merge e cert).get!.low → num ∈ (ep.merge e cert).get!.m ∧
        ((ep.merge e cert).get!.m.get! num).epoch ≥ w := by
  obtain ⟨hl, hsome, hsup, -, -, -, -, hchk, hmerge, hsec, hcc, hvoted⟩ := h1
  obtain ⟨hfl, hmaj, hfa, hstop⟩ := h2
  set cp := ReplicatedLogServiceImplementation.checkSummary log mc
  have hck : epcall.Check est.extra.priv cp e cert := (hchk cp e cert).1 h4.1
  have hs := hsec cp e cert hck
  have he0 : e ≠ 0 := by omega
  simp only [he0, ↓reduceIte] at hs
  obtain ⟨hrs, hsm, hrec, hauth⟩ := hs
  set recs := (epcall.records est.extra.priv e cert).get!
  have hdec : ∀ i : Nat, i < recs.length →
      (SummaryCodec.decode (recs[i]!).2).isSome = true := by
    intro i hi
    have := (hrec i hi).2
    simp only [cp, ReplicatedLogServiceImplementation.checkSummary] at this
    revert this
    cases SummaryCodec.decode (recs[i]!).2 with
    | none => simp [RuntimeLibrary.futureFalse]
    | some _ => simp
  have hds := decodeSummaries_some recs hdec
  obtain ⟨hdl, hdi⟩ := decodeSummaries_facts recs hds
  set ss := (AbstractEpochs.decodeSummaries recs).get!
  have hom : ep.merge e cert = some (SummaryCodec.merge ss) := by
    rw [hmerge]
    simp only [AbstractEpochs.mergeOf, he0, ↓reduceIte]
    have : (epcall.records est.extra.priv e cert).isNone = false := by
      revert hrs; cases epcall.records est.extra.priv e cert <;> simp
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have : (AbstractEpochs.decodeSummaries recs).isNone = false := by
      revert hds; cases AbstractEpochs.decodeSummaries recs <;> simp
    simp only [recs] at this
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rfl
  obtain ⟨-, hmf, -, hckl, -⟩ := merge_facts ss
  obtain ⟨i, hi, hfi, hfa1⟩ := honest_voter lst est fa recs ⟨hl, hfl⟩
    (fun i hi => (hfa i hi).1) hsup hmaj hsm (fun i hi => (hrec i hi).1)
  set h := (recs[i]!).1
  have hlh : lst.nodes[h]!.isSome = true := (hfa h ⟨hfi, hfa1⟩).1
  have hhl : h < lst.nodes.length := by rw [← hfl]; exact hfi
  have heh : est.nodes[h]!.isSome = true := by rw [hsome h hhl]; exact hlh
  have hhe : h < est.nodes.length := by rw [hl]; exact hhl
  obtain ⟨hin, hget⟩ := hauth i ⟨hi, honestNode_iff_guard.2 ⟨hhe, heh⟩⟩
  have hev : e - 1 ∈ est.nodes[h]!.get!.voted :=
      hvoted (e - 1) h ⟨hhe, heh, hin⟩
  have hflag : (num, w, x) ∈ flags lst.nodes[h]!.get! := by
    rcases (hfa h ⟨hfi, hfa1⟩).2 with hf | ⟨hd, hns⟩
    · exact hf
    · exfalso
      apply hns
      subst hd
      exact hstop ⟨hhe, heh⟩ (e - 1) w ⟨hev, by omega⟩
  rw [hom]
  simp only [Option.get!_some]
  intro hnum
  obtain ⟨hos, hcov⟩ := hcc (e - 1) h ⟨hhl, hlh, hin⟩
  rw [hget] at hos hcov
  have hckp : num ≥ (SummaryCodec.decode (recs[i]!).2).get!.ckpt := by
    rw [hdi i hi]
    simp only [Option.get!_some]
    exact le_trans (hckl i (by rw [hdl]; exact hi)) hnum
  obtain ⟨k, hk, hks, hke⟩ :=
      hcov (num, w, x) ⟨hflag, by simp only; omega, hckp⟩
  rw [hdi i hi] at hk hks hke
  simp only [Option.get!_some] at hk hks hke
  have := hmf i k ⟨by rw [hdl]; exact hi, hk, by rw [hks]; exact hnum⟩
  rw [hks] at this
  exact ⟨this.1, le_trans hke this.2⟩

private theorem gd_log_qy_at {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt q.first.first ∧
      id < (lSt st).nodes.length ∧ (lSt st).nodes[id]!.isSome = true := by
  have hq := (gd_qy_unfold wf pcall0 cparams crypto codec st id evt q h1).1
  obtain ⟨⟨hl1, -, -⟩, hs1, -⟩ := nodes_honest st
  exact ⟨hq, by rw [hl1]; exact h2.1, by rw [(hs1 id h2.1).1]; exact h2.2⟩

private theorem gd_log_qv_flags_b {P M Nonce : Type}
    (pc0 : Codec.Bytes (SeqNum × M) →
        AbstractLog.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (SeqNum × M)) (lst : AbstractLog.State P)
    (id : NodeID) (evt : Event) (q : LogAPI.Query) (h : NodeID)
    (f : SeqNum × Nat × ViewValue)
    (h1 : AbstractLog.QueryValid (pc0 codec) codec lst id evt q)
    (h2 : id < lst.nodes.length ∧ lst.nodes[id]!.isSome = true)
    (h3 : h < lst.nodes.length ∧ lst.nodes[h]!.isSome = true ∧
      f ∈ lst.nodes[h]!.get!.flags ∧
      f.1 ∉ lst.nodes[h]!.get!.retired) : f.1 ∈ lst.nodes[h]!.get!.active := by
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!, h2.1, h2.2,
      and_self, ↓reduceIte] at h1
  exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h _ f
    (honestNode_iff_get!.2 ⟨h3.1, h3.2.1, rfl⟩) ⟨h3.2.2.1, h3.2.2.2⟩

private theorem gd_log_qv_flags {P M Nonce : Type}
    (pc0 : Codec.Bytes (SeqNum × M) →
        AbstractLog.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (SeqNum × M)) (lst : AbstractLog.State P)
    (id : NodeID) (evt : Event) (q : LogAPI.Query)
    (h1 : AbstractLog.QueryValid (pc0 codec) codec lst id evt q)
    (h2 : id < lst.nodes.length ∧ lst.nodes[id]!.isSome = true) :
      AllFlagsActive lst := by
  intro h hh f hf
  exact gd_log_qv_flags_b pc0 crypto codec lst id evt q h f h1 h2
      ⟨hh.1, hh.2, hf.1, hf.2⟩

theorem query_parts3 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractLog.LogFlagged (lSt st) ∧ AbstractLog.FlagsSent (lSt st) ∧
      AbstractLog.FlagsHeld (lSt st) ∧
    AbstractLog.FlagsProposed (lSt st) ∧
    AllFlagsActive (lSt st) := by
  obtain ⟨hq, hh⟩ :=
      gd_log_qy_at wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hf :=
    gd_log_qv_flags pcall0.first.first crypto (logCodec codec) (lSt st) id evt
    qy.first.first hq hh
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!, hh, and_self,
      ↓reduceIte] at hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, b, c, d, -⟩ := hq
  exact ⟨a, b, c, d, hf⟩

private theorem gd_ix_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) :
    IXFacts (lSt st) (pcall0.second (epochCodec codec)) (eSt st) q.first.first
      (mqy q) q.second (stateU (vouchedCheck (vouchedOf st))) := by
  have hix := h3.2.2.2.2.1
  obtain ⟨⟨hl1, -, hl3⟩, hs, hg⟩ := nodes_honest st
  have hep := gd_ep_qy_at wf pcall0 cparams crypto codec st id evt q h1 h2
  obtain ⟨hca, hcad⟩ :=
      log_ix_clauses wf pcall0 cparams crypto codec st id evt q h1 h2
  have hpf : PfsSealed (lSt st) q.first.first.checkCert (stateU (vouchedCheck (vouchedOf st)))
      (edgeCheckW q) (edgeMergeW q) := by
    intro p hp
    have hinv := h3.2.2.2.2.2.1 p hp
    simp only [] at hinv ⊢
    rw [step_checks_are_state wf pcall0 cparams crypto codec st id evt q _ p.1
        p.2.1 p.2.2.1 h1 h2]
    unfold stateUnseal at hinv
    exact hinv
  have hpp := propsSealed_at wf pcall0 cparams crypto codec st id evt q h1 h2 h3
  have hhp := honestPart_of st
  refine ⟨by rw [hl1, hl3], ?_, ?_, hca, hcad, hpf, hpp, hep.2.2.1, hep.2.2.2.1,
    hep.2.2.2.2.2.2.2.2.1, castCovers_of st hix.2.2.2.2, ?_⟩
  · intro i hi
    rw [hl1] at hi
    rw [(hs i hi).2.2, (hs i hi).1]
  · rw [hl1, hhp.1]; exact hix.1
  · intro e h ⟨hh1, hh2, hin⟩
    rw [hl3] at hh1
    rw [(hs h hh1).2.2] at hh2
    rw [(hg h ⟨hh1, hh2⟩).2.2]
    exact (hix.2.2.1 h e ⟨hh1, hh2⟩).1 hin

theorem merged_within {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event)
    (q : Query) (e : Nat) (cert : ViewProof)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : edgeCheckEpoch q e cert () = true ∧
        (edgeMerge q e cert).isSome = true) :
    (edgeMerge q e cert).get!.hi ≤ (edgeMerge q e cert).get!.low +
      st.extra.first.second.second.params.window := by
  have hix := gd_ix_at wf pcall0 cparams crypto codec st id evt q h1 h2 h3
  obtain ⟨-, -, -, -, -, -, -, hchk, hmerge, hsec, -, -⟩ := hix
  have hwin : q.first.second.first.window () = st.extra.first.second.second.params.window :=
    (query_low_win wf pcall0 crypto codec st id evt q h1 h2).2
  set cp := ReplicatedLogServiceImplementation.checkSummary
      q.first.first (mqy q)
  have hck :
      (pcall0.second (epochCodec codec)).Check (eSt st).extra.priv cp e cert :=
    (hchk cp e cert).1 h4.1
  have hm : edgeMerge q e cert =
      AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
        (eSt st).extra.priv e cert :=
    hmerge e cert
  have hs := hsec cp e cert hck
  by_cases he0 : e = 0
  · have hsm := h4.2
    rw [hm] at hsm ⊢
    simp only [AbstractEpochs.mergeOf, he0, ↓reduceIte] at hsm ⊢
    by_cases hc : cert = ByteArray.empty
    · simp only [hc, ↓reduceIte, Option.get!_some]
      exact Nat.zero_le _
    · simp [hc] at hsm
  simp only [he0, ↓reduceIte] at hs
  obtain ⟨hrs, -, hrec, -⟩ := hs
  set recs := ((pcall0.second (epochCodec codec)).records
      (eSt st).extra.priv e cert).get!
  have hdec : ∀ i : Nat, i < recs.length →
      (SummaryCodec.decode (recs[i]!).2).isSome = true := by
    intro i hi
    have := (hrec i hi).2
    simp only [cp, ReplicatedLogServiceImplementation.checkSummary] at this
    revert this
    cases SummaryCodec.decode (recs[i]!).2 with
    | none => simp [RuntimeLibrary.futureFalse]
    | some _ => simp
  have hds := decodeSummaries_some recs hdec
  obtain ⟨hdl, hdi⟩ := decodeSummaries_facts recs hds
  set ss := (AbstractEpochs.decodeSummaries recs).get!
  have hom : edgeMerge q e cert = some (SummaryCodec.merge ss) := by
    rw [hm]
    simp only [AbstractEpochs.mergeOf, he0, ↓reduceIte]
    have : ((pcall0.second (epochCodec codec)).records (eSt st).extra.priv e
        cert).isNone = false := by
      revert hrs; cases (pcall0.second (epochCodec codec)).records
          (eSt st).extra.priv e cert <;> simp
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have : (AbstractEpochs.decodeSummaries recs).isNone = false := by
      revert hds; cases AbstractEpochs.decodeSummaries recs <;> simp
    simp only [recs] at this
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hent : ∀ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length →
      ((ss[j]!).entries[i]!).slot < (ss[j]!).ckpt +
        st.extra.first.second.second.params.window := by
    intro j i ⟨hj, hi⟩
    have hjr : j < recs.length := by rw [← hdl]; exact hj
    have hc := (hrec j hjr).2
    have hd := hdi j hjr
    simp only [cp, ReplicatedLogServiceImplementation.checkSummary, hd] at hc
    simp
      only [Bool.and_eq_true, ReplicatedLogServiceImplementation.entriesCheck,
      decide_eq_true_eq] at hc
    have hce := (hc.2 i hi).2.1.2.1
    rw [getElem!_pos _ i hi, ← hwin]
    exact hce
  rw [hom]
  simp only [Option.get!_some]
  exact merge_hi_le ss _ hent

theorem good_ix_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) :
    IXFacts (lSt st) (pcall0.second (epochCodec codec)) (eSt st) q.first.first
      (mqy q) q.second (stateU (vouchedCheck (vouchedOf st))) :=
  gd_ix_at wf pcall0 cparams crypto codec st id evt q h1 h2 h3

theorem gd_unseal_check (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h : (epochUnseal checkCert u c m num e pf).isSome = true) :
    c e (EpochProofCodec.decode pf).get!.cert () = true := by
  revert h
  unfold epochUnseal
  dsimp only
  split_ifs with h1 h2 <;> simp_all

private theorem gd_checkWithin (ce : EpochMultiviewAPI.CheckEpochQ)
    (cc : CoreAPI.CheckCheckpointQ) (e : Nat) (pf : ViewProof)
    (h : ReplicatedLogServiceImplementation.checkWithin ce cc e pf () = true) :
    ∃ pv, RuntimeLibrary.unpackPair pf = some pv ∧ ce e pv.1 () = true := by
  unfold ReplicatedLogServiceImplementation.checkWithin at h
  revert h
  cases hp : RuntimeLibrary.unpackPair pf with
  | none => simp [RuntimeLibrary.futureFalse]
  | some pv =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact ⟨pv, rfl, h.1⟩

theorem good_decided_high {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query) (num : SeqNum) (w : Nat)
    (x : ViewValue) (h : NodeID)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        (num, w, x) ∈ st.nodes[h]!.get!.first.first.flags)
    (h5 : w > 0) :
    w ≤ maxEpoch st + 1 ∧
    ∃ hv : NodeID, hv < st.nodes.length ∧ st.nodes[hv]!.isSome = true ∧
      w - 1 ∈ st.nodes[hv]!.get!.second.voted := by
  obtain ⟨-, -, -, hfp, -⟩ :=
      query_parts3 wf pcall0 cparams crypto codec st id evt q h1 h2
  obtain ⟨⟨hl1, -, -⟩, hs, hg⟩ := nodes_honest st
  have hprop := (AbstractLog.flagsProposed_iff _).1 hfp h (num, w, x) ⟨by rw
                                                                           [hl1]; exact h4.1,
    by rw [(hs h h4.1).1]; exact h4.2.1, by rw [(hg h
                                                                           ⟨h4.1, h4.2.1⟩).1]; exact h4.2.2⟩
  have hps := propsSealed_at wf pcall0 cparams crypto codec st id evt q h1 h2 h3
  obtain ⟨pf, hr, -⟩ := hps (num, w, x) hprop
  have hc := gd_unseal_check _ _ _ _ _ _ _ hr
  have hpp := gd_checkWithin _ _ _ _ hc
  obtain ⟨pv, -, hce0⟩ := hpp
  have hix := h3.2.2.2.2.1
  obtain ⟨hsec, hce⟩ :=
      ep_checkAt wf pcall0 cparams crypto codec st id evt q h1 h2
  exact checked_below_max pcall0 codec st _ w _ hix
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsec h5 ((hce w _).1 hce0)

theorem gd_flagsCounted {P1 P4 : Type} (lst : AbstractLog.State P1)
    (est : AbstractEpochs.State P4) (num : SeqNum) (w : Nat) (x : ViewValue)
    (hl : est.nodes.length = lst.nodes.length)
    (h : Quorum.majority (Partition.count (AbstractLog.seqHonest lst.nodes))
      (Partition.count (AbstractLog.flaggedAt lst num w x)) = true) :
    FlagsCounted lst est lst.nodes.length (fun _ => false)
      (AbstractLog.flaggedAt lst num w x) num w x := by
  refine ⟨by simp [AbstractLog.flaggedAt], h, ?_, ?_⟩
  · intro i ⟨hi, hfa⟩
    have hi' : i < lst.nodes.length := by simpa [AbstractLog.flaggedAt] using hi
    rw [getElem!_pos _ i hi] at hfa
    simp only [AbstractLog.flaggedAt, Dafny.Seq.getElem_gen, Bool.and_eq_true,
      decide_eq_true_eq] at hfa
    rw [getElem!_pos _ i hi']
    exact ⟨hfa.1, Or.inl hfa.2⟩
  · intro hd
    have := hd.1
    rw [hl] at this
    exact absurd this (Nat.lt_irrefl _)

theorem good_decided_low {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event)
    (q : Query) (num : SeqNum) (w : Nat) (x : ViewValue) (e : Nat)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : w < e)
    (h5 : Quorum.majority
      (Partition.count (AbstractLog.seqHonest (lSt st).nodes))
      (Partition.count (AbstractLog.flaggedAt (lSt st) num w x)) = true) :
    ∀ cert : ViewProof,
      edgeCheckEpoch q e cert () = true ∧ (edgeMerge q e cert).isSome = true ∧
        num ≥ (edgeMerge q e cert).get!.low →
      num ∈ (edgeMerge q e cert).get!.m := by
  intro cert hc
  have hix := good_ix_at wf pcall0 cparams crypto codec st id evt q h1 h2 h3
  have hfc := gd_flagsCounted (lSt st) (eSt st) num w x hix.1 h5
  exact (good_covers (lSt st) (pcall0.second (epochCodec codec)) (eSt st)
    q.first.first (mqy q) q.second
    (stateU (vouchedCheck (vouchedOf st))) (lSt st).nodes.length (fun _ => false) _ num w x e
      cert hix hfc h4
    ⟨hc.1, hc.2.1⟩ hc.2.2).1

private theorem gd_flag_value {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query) (h : NodeID)
    (f : SeqNum × Nat × ViewValue)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        f ∈ st.nodes[h]!.get!.first.first.flags)
    (h5 : AbstractLog.LeaderHonest (lSt st) f.2.1 ∧
      ¬ AbstractLog.LeaderRetired (lSt st) f.1 f.2.1)
    (hci : CoreInvar codec st := by core_invar) :
    Dafny.IMap.Mem st.extra.first.first.sent (f.1, f.2.1) ∧
      (st.extra.first.first.sent (f.1, f.2.1)).get! = f.2.2 := by
  obtain ⟨-, hfs, -⟩ :=
      query_parts3 wf pcall0 cparams crypto codec st id evt q h1 h2
  obtain ⟨⟨hl1, -, -⟩, hs1, hg⟩ := nodes_honest st
  have := (AbstractLog.flagsSent_iff _).1 hfs h f ⟨by rw [hl1]; exact h4.1, by rw [(hs1 h h4.1).1]; exact h4.2.1,
    by rw [(hg h ⟨h4.1, h4.2.1⟩).1]; exact h4.2.2, h5.1, h5.2⟩
  exact this

theorem good_decided_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event)
    (q : Query) (num : SeqNum) (e : Nat)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : e ≥ maxEpoch st)
    (h5 : ∀ h : NodeID, h < st.nodes.length ∧
      st.nodes[h]!.isSome = true → e ∉ st.nodes[h]!.get!.second.voted)
    (h6 : AbstractLog.LeaderHonest (lSt st) e ∧ ¬ AbstractLog.LeaderRetired
        (lSt st) num e)
    (h7 : Dafny.IMap.Mem st.extra.first.first.log num) :
    let x := (st.extra.first.first.log num).get!
    (Dafny.IMap.Mem st.extra.first.first.sent (num, e) ∧
        (st.extra.first.first.sent (num, e)).get! = x) ∨
    (e > 0 ∧ ∀ cert : ViewProof,
      edgeCheckEpoch q e cert () = true ∧ (edgeMerge q e cert).isSome = true ∧
        num ≥ (edgeMerge q e cert).get!.low →
      num ∈ (edgeMerge q e cert).get!.m) := by
  intro x
  obtain ⟨hlf, -, -⟩ :=
      query_parts3 wf pcall0 cparams crypto codec st id evt q h1 h2
  obtain ⟨w, hw⟩ := hlf num h7
  have hx : x = ((lSt st).extra.log num).get! := rfl
  rw [← hx] at hw
  have hpos : Partition.count (AbstractLog.flaggedAt (lSt st) num w x) > 0 := by
    simp only [Quorum.majority, decide_eq_true_eq] at hw
    omega
  obtain ⟨h, hh, hfh⟩ := (Partition.count1 _).1 hpos
  have hhl :
      h < (lSt st).nodes.length := by simpa [AbstractLog.flaggedAt] using hh
  simp only [AbstractLog.flaggedAt, Dafny.Seq.getElem_gen, Bool.and_eq_true,
    decide_eq_true_eq] at hfh
  obtain ⟨⟨hl1, -, -⟩, hs, hg⟩ := nodes_honest st
  have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true := by
    refine ⟨by rw [← hl1]; exact hhl, ?_⟩
    rw [← (hs h (by rw [← hl1]; exact hhl)).1, getElem!_pos _ h hhl]
    exact hfh.1
  have hflag : (num, w, x) ∈ st.nodes[h]!.get!.first.first.flags := by
    rw [← (hg h hh0).1, getElem!_pos _ h hhl]
    exact hfh.2
  rcases Nat.lt_trichotomy e w with hlt | heq | hgt
  · exfalso
    obtain ⟨hle, hv, hhv1, hhv2, hvt⟩ :=
      good_decided_high wf pcall0 cparams crypto codec st id evt q num w x h
      h1 h2 h3 ⟨hh0.1, hh0.2, hflag⟩ (by omega)
    have : w - 1 = e := by omega
    rw [this] at hvt
    exact h5 hv ⟨hhv1, hhv2⟩ hvt
  · subst heq
    left
    exact gd_flag_value wf pcall0 cparams crypto codec st id evt q h
      (num, e, x) h1 h2 ⟨hh0.1, hh0.2, hflag⟩ h6
  · right
    exact ⟨by omega, good_decided_low wf pcall0 cparams crypto codec st id evt q
               num w x e h1 h2 h3
      hgt hw⟩

theorem good_decided {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query) (num : SeqNum)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : CGVote st ∧ GoodStatic st (maxEpoch st))
    (h5 : Dafny.IMap.Mem st.extra.first.first.log num)
    (h6 : num ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low) :
    let e := maxEpoch st
    let x := (st.extra.first.first.log num).get!
    (Dafny.IMap.Mem st.extra.first.first.sent (num, e) ∧
        (st.extra.first.first.sent (num, e)).get! = x) ∨
    (e > 0 ∧ ∀ cert : ViewProof,
      edgeCheckEpoch q e cert () = true ∧ (edgeMerge q e cert).isSome = true ∧
        num ≥ (edgeMerge q e cert).get!.low →
      num ∈ (edgeMerge q e cert).get!.m) := by
  obtain ⟨⟨hl1, -, -⟩, hs, hg⟩ := nodes_honest st
  have hgi : GoodInvar st := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlo : AbstractLog.leaderOf (lSt st) (maxEpoch st) = gLeader st := by
    simp only [AbstractLog.leaderOf, hl1, gLeader]
    rw [← hgi.1]; rfl
  obtain ⟨hst1, hst2, -⟩ := h4.2
  change gLeader st < st.nodes.length at hst1
  change st.nodes[gLeader st]!.isSome = true at hst2
  have hlh : AbstractLog.LeaderHonest (lSt st) (maxEpoch st) := by
    refine (AbstractLog.leaderHonest_iff _ _).2
        ⟨by rw [hlo, hl1]; exact hst1, ?_⟩
    rw [hlo, (hs _ hst1).1]; exact hst2
  have hnr : ¬ AbstractLog.LeaderRetired (lSt st) num (maxEpoch st) := by
    intro hlr
    obtain ⟨-, hin⟩ := (AbstractLog.leaderRetired_iff _ _ _).1 hlr
    have hret : RetiredBelow st := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
    rw [hlo, (hg _ ⟨hst1, hst2⟩).1] at hin
    have := hret _ _ ⟨hst1, hst2, hin⟩
    unfold SeqNum at *
    omega
  exact good_decided_at wf pcall0 cparams crypto codec st id evt q num
    (maxEpoch st) h1 h2 h3 (le_refl _) (fun h hh => (h4.1 h hh).2) ⟨hlh, hnr⟩ h5

theorem coreInvar_of_time {M P1 P2 P4 : Type} (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (hx : st'.extra = st.extra) (hn : st'.nodes = st.nodes)
    (ht : st.time ≤ st'.time) (h : CoreInvar codec st) : CoreInvar codec st' := by
  simp only [CoreInvar, CoreView.InvarS, coreSt, AbstractProtocol2Sum.state2,
    AbstractProtocol2Sum.state1, hx, hn] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, fun id hh => le_trans (h.2.2.2.1 id hh) ht,
    h.2.2.2.2⟩

theorem invar_byzantine {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h2 : InvarHelper wf pcall0 codec st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    InvarHelper wf pcall0 codec st' ∧
    st'.extra.first.first.log = st.extra.first.first.log ∧
    interpretParams st' = interpretParams st ∧
    st'.nodes = st.nodes := by
  intro st'
  obtain ⟨h1i, h3i, h4i, h5i, h6i, h7i, h8i, h9i, h10i, h11i, h12i,
    h13i, h14i, h15i, h16i, h17i, h18i, h19i, h20i⟩ := h2
  have hsame : st'.nodes = st.nodes ∧ st'.extra = st.extra := by
    obtain ⟨base, abs⟩ := tr
    cases base with
    | local_ dest ctx l =>
      have hb := byzantine_local wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1
      obtain ⟨hvv, hvc, hc, hn⟩ := hb
      refine ⟨hn, ?_⟩
      rw [show st'.extra = ⟨⟨st'.extra.first.first, st'.extra.first.second⟩,
          st'.extra.second⟩ from rfl, hvv, hvc, hc]
    | global g =>
      have hg := child_step_global wf pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy trivial
      obtain ⟨hn, -, -, hvc, -, hvv, hc⟩ := hg
      refine ⟨hn, ?_⟩
      rw [show st'.extra = ⟨⟨st'.extra.first.first, st'.extra.first.second⟩,
          st'.extra.second⟩ from rfl, hvv, hvc, hc]
  have hst : st' =
      { st with stable := st'.stable, delay := st'.delay, time := st'.time } :=
      by
    obtain ⟨hn, hx⟩ := hsame
    cases hs' : st'
    simp only [hs'] at hn hx
    subst hn hx
    rfl
  have hix := ixInvar_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h6i
  have hec :=
      ecertInvar_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h9i h7i h8i
  have hlv := liveInvar_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h12i
  have hhs := heldSub_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h13i
  have hhw := held_wf_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h14i
  have hep := epInvar_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h15i
  have hgd := goodInvar_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h16i
  have htm := timeInvar_nonlocal wf pcall0 cparams crypto codec st tr qy h1 h19i
  refine ⟨⟨?_, ?_, ?_, ?_, hix, hec.2.1, hec.2.2, hec.1, ?_, ?_, hlv,
    hhs, hhw, hep, hgd, ?_, ?_, htm, ?_⟩, ?_, ?_, hsame.1⟩
  all_goals (rw [hst]; try first | assumption | rfl)
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  simp only at hfr
  obtain ⟨-, -, -, -, htime⟩ := hfr
  have hle : st.time ≤ (nextState wf pcall0 cparams crypto codec st tr qy).time := by
    unfold Time at *
    split_ifs at htime <;> omega
  exact coreInvar_of_time codec st _ rfl rfl hle h20i

end ReplicatedLogServiceRestriction
