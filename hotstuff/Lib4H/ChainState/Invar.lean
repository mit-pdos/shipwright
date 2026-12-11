import Lib4H.ChainState.Interpretation
import Framework.Std.Lemmas
import Framework.Netaux.NetworkSimplificationProof
import Framework.Netaux.NodeNetwork

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ChainStateRemoveNetwork

noncomputable def stepRt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (dest : Nat) (ctx : ChainStateAPI.Context) :
    NodeRuntime.Input Buffer ChainStateAPI.Context LazySignature :=
  Runtime.Input.atNodes st.nodes[dest]!.get!.params.dir
    { sys := EnumeratedNetwork.procedures crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
      env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }

theorem nextState_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    ((nextOf crypto addr codec st tr).nodes = st.nodes ∧
      (nextOf crypto addr codec st tr).sched =
        (match tr with
          | .local_ _ _ (.message ..) | .local_ _ _ (.timeout _) =>
              EnumeratedNetwork.schedHandle st.sched tr
          | .local_ _ _ .interrupt => st.sched
          | .global .stabilize =>
            if EnumeratedNetwork.TransitionOk st tr then
              { st.sched with stable := true } else st.sched
          | .global .tick =>
            if EnumeratedNetwork.TransitionOk st tr then
              { st.sched with time := st.sched.time + 1 }
            else st.sched
          | .global .noop => st.sched)) ∨
    (∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (nextOf crypto addr codec st tr).nodes =
        st.nodes.set dest
          (some (ChainStateImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
      (nextOf crypto addr codec st tr).sched =
        EnumeratedNetwork.schedTransmit crypto addr
          (EnumeratedNetwork.schedHandle st.sched tr)
          (ChainStateImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).2 dest) := by
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · left
      cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
    · right
      have hok' := hok
      simp only [EnumeratedNetwork.TransitionOk] at hok'
      refine ⟨dest, ctx, l, rfl, hok'.1, hok'.2.1, hok, ?_, ?_⟩
      · simp only [nextOf, EnumeratedNetwork.nextState, hok, not_true_eq_false,
          dite_false, Option.get_eq_get!]
        rfl
      · simp only [nextOf, EnumeratedNetwork.nextState, hok, not_true_eq_false,
          dite_false, Option.get_eq_get!]
        rfl
  · left
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
    · cases l <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem nextNode_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) (i : Nat) :
    (nextOf crypto addr codec st tr).nodes[i]! = st.nodes[i]! ∨
    (∃ ctx l, tr = .local_ i ctx l ∧ i < st.nodes.length ∧
      st.nodes[i]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (nextOf crypto addr codec st tr).nodes[i]! =
        some (ChainStateImplementation.handleHelper codec st.nodes[i]!.get!
          (stepRt crypto st tr i ctx)).1) := by
  rcases nextState_step crypto addr codec st tr with
    ⟨hn, -⟩ | ⟨dest, ctx, l, htr, hd, hs, hok, hn, -⟩
  · left; rw [hn]
  · rw [hn]
    by_cases hi : i = dest
    · subst hi
      right
      refine ⟨ctx, l, htr, hd, hs, hok, ?_⟩
      rw [getElem!_pos _ i (by simpa using hd)]
      simp
    · left
      simp [List.getElem?_set_ne (Ne.symm hi)]

theorem next_length {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    (nextOf crypto addr codec st tr).nodes.length = st.nodes.length :=
  (NetworkSimplification.nextState_facts crypto addr _ st tr).2.2.1

theorem next_is_some {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) (i : Nat) :
    (nextOf crypto addr codec st tr).nodes[i]!.isSome = st.nodes[i]!.isSome := by
  rcases nextNode_at crypto addr codec st tr i with
    h | ⟨_, _, _, _, hs, _, h⟩ <;> rw [h]
  rw [hs]; rfl

theorem next_honest {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) (i : Nat) :
    (∃ n, HonestNode (nextOf crypto addr codec st tr).nodes i n) ↔
      ∃ n, HonestNode st.nodes i n := by
  simp only [honestNode_iff_getElem!, ← Option.isSome_iff_exists]
  rw [next_is_some]

theorem applyContext_keeps {β : Type} (g : ChainStateImplementation.Node → β)
    (hq : ∀ m cv, g (ChainStateImplementation.learnQC m cv) = g m)
    (hl : ∀ m cv, g (ChainStateImplementation.learnLock m cv) = g m)
    (hc : ∀ m cv, g (ChainStateImplementation.learnCommit m cv) = g m)
    (he : ∀ m wp, g (ChainStateImplementation.enter m wp) = g m)
    (n : ChainStateImplementation.Node) (ctx : ChainStateAPI.Context) :
    g (ChainStateImplementation.applyContext n ctx) = g n := by
  have ho : ∀ {α : Type}
      {f : ChainStateImplementation.Node → α → ChainStateImplementation.Node},
      (∀ m x, g (f m x) = g m) → ∀ m a,
      g (ChainStateImplementation.applyOpt f m a) = g m := by
    intro α f hf m a
    cases a <;> simp [ChainStateImplementation.applyOpt, hf]
  unfold ChainStateImplementation.applyContext
  rw [ho he, ho hq,
    ho (fun m c => by
      simp only [ChainStateImplementation.applyCommitted]; rw [hc, hl, hq]),
    ho (fun m c => by
      simp only [ChainStateImplementation.applyPrecommitted]; rw [hl, hq]),
    ho (fun m c => by
      simp only [ChainStateImplementation.applyPrepared]; rw [hq]),
    ho hq]

open ChainStateImplementation in
theorem applyContext_ptf (n : Node) (ctx : ChainStateAPI.Context) :
    (applyContext n ctx).params = n.params ∧
    (applyContext n ctx).time = n.time ∧
    (applyContext n ctx).fetching = n.fetching := by
  have h := applyContext_keeps (fun m => (m.params, m.time, m.fetching))
    (fun m cv => by
      unfold learnQC; cases HotStuffBlock.blockOfValue cv.2 <;> rfl)
    (fun m cv => by
      unfold learnLock; rcases m.lockedQC with _ | ⟨l, lv⟩
      · rfl
      · dsimp only; split_ifs <;> rfl)
    (fun m cv => by
      unfold learnCommit; rcases m.commitQC with _ | ⟨l, lv⟩
      · rfl
      · dsimp only; split_ifs <;> rfl)
    (fun m wp => by unfold enter; split_ifs <;> rfl) n ctx
  simp only [Prod.mk.injEq] at h
  exact h

open ChainStateImplementation in
theorem learnQC_keeps (m : Node) (cv : ValueCertificate × ViewValue) :
    (learnQC m cv).params = m.params ∧ (learnQC m cv).time = m.time ∧
    (learnQC m cv).fetching = m.fetching := by
  unfold learnQC
  cases HotStuffBlock.blockOfValue cv.2 <;> exact ⟨rfl, rfl, rfl⟩

open ChainStateImplementation in
theorem applyCommitted_keeps (m : Node) (c : View × ValueCertificate × ViewValue) :
    (applyCommitted m c).params = m.params ∧ (applyCommitted m c).time = m.time ∧
    (applyCommitted m c).fetching = m.fetching := by
  have hl : ∀ (m : Node) cv, (learnLock m cv).params = m.params ∧
      (learnLock m cv).time = m.time ∧ (learnLock m cv).fetching = m.fetching := by
    intro m cv
    unfold learnLock; rcases m.lockedQC with _ | ⟨l, lv⟩
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hc : ∀ (m : Node) cv, (learnCommit m cv).params = m.params ∧
      (learnCommit m cv).time = m.time ∧
      (learnCommit m cv).fetching = m.fetching := by
    intro m cv
    unfold learnCommit; rcases m.commitQC with _ | ⟨l, lv⟩
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  unfold applyCommitted
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [(hc _ _).1, (hc _ _).2.1, (hc _ _).2.2, (hl _ _).1,
      (hl _ _).2.1, (hl _ _).2.2, (learnQC_keeps _ _).1,
      (learnQC_keeps _ _).2.1, (learnQC_keeps _ _).2.2]

open ChainStateImplementation in
theorem applyLearned_keeps (m : Node) (c : View × ValueCertificate × ViewValue) :
    (applyLearned m c).params = m.params ∧ (applyLearned m c).time = m.time ∧
    (applyLearned m c).fetching = m.fetching := by
  have hc : ∀ (m : Node) cv, (learnCommit m cv).params = m.params ∧
      (learnCommit m cv).time = m.time ∧
      (learnCommit m cv).fetching = m.fetching := by
    intro m cv
    unfold learnCommit; rcases m.commitQC with _ | ⟨l, lv⟩
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  unfold applyLearned
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [(hc _ _).1, (hc _ _).2.1, (hc _ _).2.2,
      (learnQC_keeps _ _).1,
      (learnQC_keeps _ _).2.1, (learnQC_keeps _ _).2.2]

open ChainStateImplementation in
theorem learnPushed_keeps (m : Node) (ctx : ChainStateAPI.Context)
    (cert : ValueCertificate) :
    (learnPushed m ctx cert).params = m.params ∧
    (learnPushed m ctx cert).time = m.time ∧
    (learnPushed m ctx cert).fetching = m.fetching := by
  unfold learnPushed
  repeat' split
  all_goals
    first
    | exact ⟨rfl, rfl, rfl⟩
    | exact applyLearned_keeps _ _

open ChainStateImplementation in
theorem learnEntered_keeps (m : Node) (ctx : ChainStateAPI.Context) :
    (learnEntered m ctx).params = m.params ∧
    (learnEntered m ctx).time = m.time ∧
    (learnEntered m ctx).fetching = m.fetching := by
  unfold learnEntered
  split
  · exact learnPushed_keeps _ _ _
  · exact ⟨rfl, rfl, rfl⟩

open ChainStateImplementation in
theorem applyMessage_keeps {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature) :
    (applyMessage codec m rt).1.params = m.params ∧
    (applyMessage codec m rt).1.time = m.time ∧
    (applyMessage codec m rt).1.fetching = m.fetching := by
  unfold applyMessage
  repeat' split
  all_goals
    first
    | exact ⟨rfl, rfl, rfl⟩
    | exact learnQC_keeps _ _
    | exact learnPushed_keeps _ _ _

open ChainStateImplementation in
theorem sendFetch_keeps {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    (sendFetch codec m sys env time).1.params = m.params ∧
    (sendFetch codec m sys env time).1.time = m.time ∧
    ((sendFetch codec m sys env time).1.fetching = m.fetching ∨
      ∃ v, (sendFetch codec m sys env time).1.fetching = some (v, time)) := by
  unfold sendFetch
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, Or.inl rfl⟩
    | exact ⟨rfl, rfl, Or.inr ⟨_, rfl⟩⟩

open ChainStateImplementation in
theorem sendCommit_keeps {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    (sendCommit codec m sys env time).1.params = m.params ∧
    (sendCommit codec m sys env time).1.time = m.time ∧
    (sendCommit codec m sys env time).1.fetching = m.fetching := by
  unfold sendCommit
  repeat' split
  all_goals
    first
    | exact ⟨rfl, rfl, rfl⟩
    | (dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩)

open ChainStateImplementation in
theorem timeoutSend_keeps {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    (match sendFetch codec m sys env time with
      | (a, b) => sendCommit codec a sys b time).1.params = m.params ∧
    (match sendFetch codec m sys env time with
      | (a, b) => sendCommit codec a sys b time).1.time = m.time ∧
    ((match sendFetch codec m sys env time with
      | (a, b) => sendCommit codec a sys b time).1.fetching = m.fetching ∨
      ∃ v, (match sendFetch codec m sys env time with
        | (a, b) => sendCommit codec a sys b time).1.fetching =
          some (v, time)) := by
  have h := sendFetch_keeps codec m sys env time
  revert h
  rcases sendFetch codec m sys env time with ⟨a, b⟩
  intro h
  obtain ⟨c1, c2, c3⟩ := sendCommit_keeps codec a sys b time
  dsimp only at h ⊢
  rw [c1, c2, c3]
  exact h

open ChainStateImplementation in
theorem retargetI_keeps (m : Node) :
    (retarget m).params = m.params ∧ (retarget m).time = m.time ∧
      (retarget m).fetching = m.fetching := by
  have h1 : ∀ m : Node, (retargetOnce m).params = m.params ∧
      (retargetOnce m).time = m.time ∧
      (retargetOnce m).fetching = m.fetching := by
    intro m; unfold retargetOnce; split <;> exact ⟨rfl, rfl, rfl⟩
  unfold retarget
  obtain ⟨a1, a2, a3⟩ := h1 m
  obtain ⟨b1, b2, b3⟩ := h1 (retargetOnce m)
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

open ChainStateImplementation in
theorem handleStep_params {Env : Type} (codec : Codec.Bytes Message) (n : Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature) :
    (handleStep codec n rt).1.params = n.params := by
  have cp := (applyContext_ptf n rt.ctx).1
  have gen : ∀ (tm : Time) (fin : Node × Env → Node × Env),
      (∀ r, (fin r).1.params = r.1.params) → ∀ fr,
      (fin (applyMessage codec { applyContext n rt.ctx with
          time := tm, frontier := fr } rt)).1.params = n.params := by
    intro tm fin hfin fr
    rw [hfin, (applyMessage_keeps codec _ rt).1]
    exact cp
  unfold handleStep
  rcases hevt : rt.evt with _ | t | ⟨msg, sigs⟩
  · exact gen _ (fun r => (retarget (learnEntered r.1 rt.ctx), r.2))
      (fun r => (retargetI_keeps _).1.trans (learnEntered_keeps r.1 rt.ctx).1) _
  · exact gen _ (fun r => match sendFetch codec (retarget r.1) rt.sys r.2
        (if t > n.time then t else n.time) with
        | (a, b) => sendCommit codec a rt.sys b
            (if t > n.time then t else n.time))
      (fun r => (timeoutSend_keeps codec (retarget r.1) rt.sys r.2 _).1.trans
        (retargetI_keeps r.1).1) _
  · exact gen _ (fun r => if (codec.dec msg).isSome then (retarget r.1, r.2)
        else (retarget (learnEntered r.1 rt.ctx), r.2))
      (fun r => by
        split
        · exact (retargetI_keeps _).1
        · exact (retargetI_keeps _).1.trans (learnEntered_keeps r.1 rt.ctx).1) _

open ChainStateImplementation in
theorem handleStep_time {Env : Type} (codec : Codec.Bytes Message) (n : Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (T : Time) (hn : n.time ≤ T) (hc : rt.sys.clock () ≤ T)
    (ht : ∀ t, rt.evt = .timeout t → t ≤ T)
    (hf : ∀ v t, n.fetching = some (v, t) → t ≤ n.time) :
    (handleStep codec n rt).1.params = n.params ∧
    n.time ≤ (handleStep codec n rt).1.time ∧
    (handleStep codec n rt).1.time ≤ T ∧
    (∀ v t, (handleStep codec n rt).1.fetching = some (v, t) →
      t ≤ (handleStep codec n rt).1.time) := by
  obtain ⟨cp, ct, cf⟩ := applyContext_ptf n rt.ctx
  have hm : ∀ m r, applyMessage codec m rt = r → r.1.params = m.params ∧
      r.1.time = m.time ∧ r.1.fetching = m.fetching := by
    intro m r h; subst h; exact applyMessage_keeps codec m rt
  have gen : ∀ (tm : Time) (fin : Node × Env → Node × Env),
      tm ≤ T →
      (∀ r, (fin r).1.params = r.1.params ∧ (fin r).1.time = r.1.time ∧
        ((fin r).1.fetching = r.1.fetching ∨
          ∃ v, (fin r).1.fetching =
            some (v, if tm > n.time then tm else n.time))) →
      ∀ fr, let r := fin (applyMessage codec { applyContext n rt.ctx with
          time := if tm > n.time then tm else n.time, frontier := fr } rt)
      r.1.params = n.params ∧ n.time ≤ r.1.time ∧ r.1.time ≤ T ∧
      (∀ v t, r.1.fetching = some (v, t) → t ≤ r.1.time) := by
    intro tm fin htmT hfin fr
    obtain ⟨m1, m2, m3⟩ := applyMessage_keeps codec { applyContext n rt.ctx with
          time := if tm > n.time then tm else n.time, frontier := fr } rt
    obtain ⟨f1, f2, f3⟩ := hfin (applyMessage codec { applyContext n rt.ctx with
          time := if tm > n.time then tm else n.time, frontier := fr } rt)
    dsimp only at m1 m2 m3 f1 f2 f3 ⊢
    rw [f1, f2, m1, m2]
    refine ⟨cp, by split <;> (unfold Runtime.Time at *; omega),
      by split <;> (unfold Runtime.Time at *; omega), ?_⟩
    intro v t h
    rcases f3 with f3 | ⟨v', f3⟩
    · rw [f3, m3, cf] at h
      have := hf v t h
      split <;> (unfold Runtime.Time at *; omega)
    · rw [f3] at h; cases h; exact le_refl _
  unfold handleStep
  rcases hevt : rt.evt with _ | t | ⟨msg, sigs⟩
  · exact gen (rt.sys.clock ())
      (fun r => (retarget (learnEntered r.1 rt.ctx), r.2)) hc
      (fun r => ⟨(retargetI_keeps _).1.trans (learnEntered_keeps r.1 rt.ctx).1,
        (retargetI_keeps _).2.1.trans (learnEntered_keeps r.1 rt.ctx).2.1,
        Or.inl ((retargetI_keeps _).2.2.trans
          (learnEntered_keeps r.1 rt.ctx).2.2)⟩) _
  · exact gen t (fun r => match sendFetch codec (retarget r.1) rt.sys r.2
        (if t > n.time then t else n.time) with
        | (a, b) => sendCommit codec a rt.sys b
            (if t > n.time then t else n.time)) (ht t hevt)
      (fun r => by
        obtain ⟨T1, T2, T3⟩ := timeoutSend_keeps codec (retarget r.1) rt.sys r.2
          (if t > n.time then t else n.time)
        obtain ⟨K1, K2, K3⟩ := retargetI_keeps r.1
        exact ⟨T1.trans K1, T2.trans K2,
          T3.imp (fun h => h.trans K3) id⟩) _
  · exact gen (rt.sys.clock ()) (fun r => if (codec.dec msg).isSome
        then (retarget r.1, r.2)
        else (retarget (learnEntered r.1 rt.ctx), r.2)) hc
      (fun r => by
        split
        · exact ⟨(retargetI_keeps _).1, (retargetI_keeps _).2.1,
            Or.inl (retargetI_keeps _).2.2⟩
        · exact ⟨(retargetI_keeps _).1.trans (learnEntered_keeps r.1 rt.ctx).1,
            (retargetI_keeps _).2.1.trans (learnEntered_keeps r.1 rt.ctx).2.1,
            Or.inl ((retargetI_keeps _).2.2.trans
              (learnEntered_keeps r.1 rt.ctx).2.2)⟩) _

theorem handleHelper_params {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (n : ChainStateImplementation.Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature) :
    (ChainStateImplementation.handleHelper codec n rt).1.params = n.params := by
  unfold ChainStateImplementation.handleHelper
  split
  · split
    · rfl
    · exact handleStep_params codec n rt
  · exact handleStep_params codec n rt

theorem handleHelper_time {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (n : ChainStateImplementation.Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (T : Time) (hn : n.time ≤ T) (hc : rt.sys.clock () ≤ T)
    (ht : ∀ t, rt.evt = .timeout t → t ≤ T)
    (hf : ∀ v t, n.fetching = some (v, t) → t ≤ n.time) :
    n.time ≤ (ChainStateImplementation.handleHelper codec n rt).1.time ∧
    (ChainStateImplementation.handleHelper codec n rt).1.time ≤ T ∧
    (∀ v t, (ChainStateImplementation.handleHelper codec n rt).1.fetching =
      some (v, t) →
      t ≤ (ChainStateImplementation.handleHelper codec n rt).1.time) := by
  unfold ChainStateImplementation.handleHelper
  split
  · split
    · exact ⟨le_refl _, hn, hf⟩
    · exact (handleStep_time codec n rt T hn hc ht hf).2
  · exact (handleStep_time codec n rt T hn hc ht hf).2

theorem stepRt_clock {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (dest : Nat) (ctx : ChainStateAPI.Context) :
    (stepRt crypto st tr dest ctx).sys.clock () =
      if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0 := by
  rfl

theorem stepRt_ctx_evt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (dest : Nat) (ctx : ChainStateAPI.Context) :
    (stepRt crypto st tr dest ctx).ctx = ctx ∧
    (stepRt crypto st tr dest ctx).evt =
      EnumeratedNetwork.transitionEvent crypto tr ∧
    (stepRt crypto st tr dest ctx).env = ∅ :=
  ⟨rfl, rfl, rfl⟩

theorem stepRt_transmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (dest : Nat) (ctx : ChainStateAPI.Context)
    (hdir : st.nodes[dest]!.get!.params.dir.dir = (crypto.directory addr))
    (hsz : st.nodes[dest]!.get!.params.size = st.nodes.length) :
    (stepRt crypto st tr dest ctx).sys.transmit =
      EnumeratedNetwork.nodeTransmit st.nodes[dest]!.get!.params.dir := by
  have hlen : (EnumeratedNetwork.honestNodes st.nodes).length =
      st.nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  simp only [stepRt, Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto _ _ _ _ hdir.symm (by
    rw [hlen]; exact hsz)]
  rfl

theorem nextNode_params {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) (i : Nat) :
    (nextOf crypto addr codec st tr).nodes[i]!.get!.params =
      st.nodes[i]!.get!.params := by
  rcases nextNode_at crypto addr codec st tr i with
    h | ⟨ctx, _, _, _, _, _, h⟩ <;> rw [h]
  simp only [Option.get!_some]
  exact handleHelper_params ..

theorem interpretClocks_get (st : ChainNetwork.State) (id : NodeID)
    (h : st.nodes[id]!.isSome = true) :
    (interpretClocks st).get? id = st.sched.donet.get? id := by
  rw [interpretClocks, Dafny.Map.get?_filter]
  simp only [h, ↓reduceIte]

theorem clockAt_interpret (st : ChainNetwork.State)
    (ast : AbstractChainState.State Private)
    (hc : ast.extra.clocks = interpretClocks st) (id : NodeID)
    (h : st.nodes[id]!.isSome = true) :
    AbstractChainState.clockAt ast id =
      if id ∈ st.sched.donet then st.sched.donet.get! id else 0 := by
  have hg := interpretClocks_get st id h
  have hm : id ∈ interpretClocks st ↔ id ∈ st.sched.donet := by
    rw [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.mem_iff_get?_isSome, hg]
  unfold AbstractChainState.clockAt
  rw [hc]
  by_cases hd : id ∈ st.sched.donet
  · have hd' := hm.2 hd
    simp only [hd', ↓reduceDIte, hd, ↓reduceIte]
    have e1 := Dafny.Map.get_eq_get? _ _ hd'
    rw [hg] at e1
    simp only [Dafny.Map.get!]
    rw [e1]
    rfl
  · have hd' : id ∉ interpretClocks st := fun h' => hd (hm.1 h')
    simp only [hd', ↓reduceDIte, hd, ↓reduceIte]

theorem isSome_lt {T : Type} {nodes : List (Option T)} {i : Nat}
    (h : nodes[i]!.isSome = true) : i < nodes.length := by
  by_contra hc
  rw [getElem!_neg nodes i hc] at h
  cases h

theorem earliest_eq_some (pending : Finset EnumeratedNetwork.MessageEvent)
    (delay t : Time) :
    earliest pending delay = some t ↔
      ∃ e ∈ pending, t = e.created + delay ∧
        ∀ e' ∈ pending, e.created ≤ e'.created := by
  unfold earliest
  constructor
  · intro h
    split at h
    · rename_i hne
      have ht := (Option.some.inj h).symm
      obtain ⟨e, he, hc⟩ := Finset.mem_image.1 (Finset.min'_mem _
        (hne.image (fun e : EnumeratedNetwork.MessageEvent => e.created)))
      refine ⟨e, he, by rw [ht, hc], fun e' he' => ?_⟩
      rw [hc]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he')
    · cases h
  · rintro ⟨e, he, rfl, hmin⟩
    have hne : pending.Nonempty := ⟨e, he⟩
    simp only [hne, ↓reduceDIte]
    have hm : (pending.image (·.created)).min' (Finset.Nonempty.image ⟨e, he⟩ _)
        = e.created :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ he))
        (Finset.le_min' _ _ _ (by
          intro y hy
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy
          exact hmin e' he'))
    rw [hm]

theorem earliest_eq_none (pending : Finset EnumeratedNetwork.MessageEvent)
    (delay : Time) : earliest pending delay = none ↔ pending = ∅ := by
  unfold earliest
  split
  · rename_i hne
    simp only [reduceCtorEq, false_iff]
    exact hne.ne_empty
  · rename_i hne
    simp only [true_iff]
    exact Finset.not_nonempty_iff_eq_empty.1 hne

theorem earliest_union (pending new : Finset EnumeratedNetwork.MessageEvent)
    (delay time : Time) (hnew : new.Nonempty)
    (hc : ∀ e ∈ new, e.created = time) :
    earliest (pending ∪ new) delay =
      some (AbstractChainState.rearm (earliest pending delay)
        (time + delay)) := by
  obtain ⟨e1, he1⟩ := hnew
  rcases hp : earliest pending delay with _ | t0
  · have he : pending = ∅ := (earliest_eq_none pending delay).1 hp
    subst he
    rw [(earliest_eq_some _ delay _).2 ⟨e1, Finset.mem_union_right _ he1,
      by rw [hc e1 he1], fun e' he' => ?_⟩]
    · rfl
    · rcases Finset.mem_union.1 he' with h | h
      · simp at h
      · rw [hc e1 he1, hc e' h]
  · obtain ⟨e0, he0, rfl, hmin⟩ := (earliest_eq_some _ _ _).1 hp
    simp only [AbstractChainState.rearm]
    by_cases hlt : e0.created < time
    · have : e0.created + delay < time + delay := by
        unfold Runtime.Time at *; omega
      simp only [this, ↓reduceIte]
      refine (earliest_eq_some _ delay _).2 ⟨e0, Finset.mem_union_left _ he0,
        rfl, fun e' he' => ?_⟩
      rcases Finset.mem_union.1 he' with h | h
      · exact hmin e' h
      · rw [hc e' h]; exact Nat.le_of_lt hlt
    · have : ¬ e0.created + delay < time + delay := by
        unfold Runtime.Time at *; omega
      simp only [this, ↓reduceIte]
      refine (earliest_eq_some _ delay _).2 ⟨e1, Finset.mem_union_right _ he1,
        by rw [hc e1 he1], fun e' he' => ?_⟩
      rw [hc e1 he1]
      rcases Finset.mem_union.1 he' with h | h
      · have := hmin e' h
        unfold Runtime.Time at *; omega
      · rw [hc e' h]

theorem interpretFetchreach_window (st : ChainNetwork.State)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (hp : PendingInvar st) (k : NodeID × NodeID × View) (t : Time)
    (h : interpretFetchreach codec st k = some t) :
    st.sched.time ≤ t + 1 ∧ t ≤ st.sched.time + st.sched.delay := by
  unfold interpretFetchreach at h
  split at h
  · rename_i hh
    obtain ⟨e, he, rfl, -⟩ := (earliest_eq_some _ _ _).1 h
    simp only [pendingFetches, Finset.mem_filter] at he
    obtain ⟨hs, hc, hw⟩ := hp e he.1
    have hd := hw (by rw [he.2.1]; exact isSome_lt hh.2)
    constructor <;> (unfold Runtime.Time at *; omega)
  · cases h

theorem interpretBlockreach_window (st : ChainNetwork.State)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (hp : PendingInvar st)
    (k : NodeID × View × HotStuffBlock.Block × ValueCertificate) (t : Time)
    (h : interpretBlockreach codec st k = some t) :
    st.sched.time ≤ t + 1 ∧ t ≤ st.sched.time + st.sched.delay := by
  unfold interpretBlockreach at h
  split at h
  · rename_i hh
    obtain ⟨e, he, rfl, -⟩ := (earliest_eq_some _ _ _).1 h
    simp only [pendingBlocks, Finset.mem_filter] at he
    obtain ⟨hs, hc, hw⟩ := hp e he.1
    have hd := hw (by rw [he.2.1]; exact isSome_lt hh)
    constructor <;> (unfold Runtime.Time at *; omega)
  · cases h

theorem deadlines_ok (st : ChainNetwork.State)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (htick : EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    (∀ k t, interpretFetchreach codec st k = some t → st.sched.time ≤ t) ∧
    (∀ k t, interpretBlockreach codec st k = some t → st.sched.time ≤ t) := by
  constructor
  · intro k t h
    unfold interpretFetchreach at h
    split at h
    · rename_i hh
      obtain ⟨e, he, rfl, -⟩ := (earliest_eq_some _ _ _).1 h
      simp only [pendingFetches, Finset.mem_filter] at he
      exact htick.1 e ⟨he.1, by rw [he.2.1]; exact isSome_lt hh.2⟩
    · cases h
  · intro k t h
    unfold interpretBlockreach at h
    split at h
    · rename_i hh
      obtain ⟨e, he, rfl, -⟩ := (earliest_eq_some _ _ _).1 h
      simp only [pendingBlocks, Finset.mem_filter] at he
      exact htick.1 e ⟨he.1, by rw [he.2.1]; exact isSome_lt hh⟩
    · cases h

theorem clocks_ok (st : ChainNetwork.State)
    (htick : EnumeratedNetwork.TickOk st.sched st.nodes.length)
    (hs : st.sched.stable = true) (id : NodeID)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    ∃ h : id ∈ interpretClocks st,
      st.sched.time ≤ (interpretClocks st).get id h + st.sched.delay := by
  obtain ⟨hm, hle⟩ := htick.2 id ⟨hs, h.1⟩
  have hm' : id ∈ interpretClocks st := by
    simp only [interpretClocks, Dafny.Map.mem_filter]
    exact ⟨hm, h.2⟩
  refine ⟨hm', ?_⟩
  have e1 := Dafny.Map.get_eq_get? _ _ hm'
  rw [interpretClocks_get st id h.2] at e1
  have : st.sched.donet.get! id = (interpretClocks st).get id hm' := by
    simp only [Dafny.Map.get!]; rw [e1]; rfl
  rw [← this]
  exact hle

theorem schedHandle_sfacts {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : ChainNetwork.Transition Nonce) :
    (EnumeratedNetwork.schedHandle sched tr).stable = sched.stable ∧
    (EnumeratedNetwork.schedHandle sched tr).time = sched.time ∧
    (EnumeratedNetwork.schedHandle sched tr).pendingm ⊆ sched.pendingm ∧
    (∀ id ∈ (EnumeratedNetwork.schedHandle sched tr).donet,
      (EnumeratedNetwork.schedHandle sched tr).donet.get! id ≤ sched.time ∨
      (id ∈ sched.donet ∧ (EnumeratedNetwork.schedHandle sched tr).donet.get! id
        = sched.donet.get! id)) := by
  unfold EnumeratedNetwork.schedHandle
  split
  · exact ⟨rfl, rfl, Finset.sdiff_subset, fun id h => Or.inr ⟨h, rfl⟩⟩
  · rename_i dest ctx t
    split
    · rename_i hle
      split
      · refine ⟨rfl, rfl, subset_refl _, fun id h => ?_⟩
        by_cases hid : id = dest
        · subst hid
          left
          simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
          exact hle
        · right
          rw [Dafny.Map.mem_insert] at h
          refine ⟨h.resolve_left hid, ?_⟩
          simp only [Dafny.Map.get!]
          rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hid]
      · exact ⟨rfl, rfl, subset_refl _, fun id h => Or.inr ⟨h, rfl⟩⟩
    · exact ⟨rfl, rfl, subset_refl _, fun id h => Or.inr ⟨h, rfl⟩⟩
  · exact ⟨rfl, rfl, subset_refl _, fun id h => Or.inr ⟨h, rfl⟩⟩

theorem schedTransmit_sfacts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (sched : EnumeratedNetwork.Schedule) (buf : Buffer) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched buf src).stable =
      sched.stable ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched buf src).time = sched.time ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched buf src).donet = sched.donet ∧
    (∀ e ∈ (EnumeratedNetwork.schedTransmit crypto addr sched buf src).pendingm,
      e ∈ sched.pendingm ∨ (e.created = sched.time ∧ sched.stable = true)) := by
  unfold EnumeratedNetwork.schedTransmit
  split
  · rename_i hs
    refine ⟨rfl, rfl, rfl, fun e he => ?_⟩
    rcases Finset.mem_union.1 he with h | h
    · exact Or.inl h
    · right
      refine ⟨?_, hs⟩
      simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion] at h
      obtain ⟨x, -, hx⟩ := h
      split at hx
      · rw [Finset.mem_singleton] at hx
        rw [hx]
      · simp at hx
  · exact ⟨rfl, rfl, rfl, fun e he => Or.inl he⟩

theorem next_sched {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    (st.sched.stable = true → (nextOf crypto addr codec st tr).sched.stable = true) ∧
    (∀ e ∈ (nextOf crypto addr codec st tr).sched.pendingm,
      e ∈ st.sched.pendingm ∨
        (e.created = st.sched.time ∧ st.sched.stable = true)) ∧
    (∀ id ∈ (nextOf crypto addr codec st tr).sched.donet,
      (nextOf crypto addr codec st tr).sched.donet.get! id ≤ st.sched.time ∨
      (id ∈ st.sched.donet ∧ (nextOf crypto addr codec st tr).sched.donet.get! id
        = st.sched.donet.get! id)) ∧
    ((nextOf crypto addr codec st tr).sched.time = st.sched.time ∨
      (tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
        (nextOf crypto addr codec st tr).sched.time = st.sched.time + 1)) := by
  have keep : ∀ s : EnumeratedNetwork.Schedule, s = st.sched →
      (st.sched.stable = true → s.stable = true) ∧
      (∀ e ∈ s.pendingm, e ∈ st.sched.pendingm ∨
        (e.created = st.sched.time ∧ st.sched.stable = true)) ∧
      (∀ id ∈ s.donet, s.donet.get! id ≤ st.sched.time ∨
        (id ∈ st.sched.donet ∧ s.donet.get! id = st.sched.donet.get! id)) ∧
      (s.time = st.sched.time ∨ (tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
        s.time = st.sched.time + 1)) := by
    rintro s rfl
    exact ⟨id, fun e he => Or.inl he, fun id h => Or.inr ⟨h, rfl⟩, Or.inl rfl⟩
  have handle : ∀ s : EnumeratedNetwork.Schedule,
      s = EnumeratedNetwork.schedHandle st.sched tr →
      (st.sched.stable = true → s.stable = true) ∧
      (∀ e ∈ s.pendingm, e ∈ st.sched.pendingm ∨
        (e.created = st.sched.time ∧ st.sched.stable = true)) ∧
      (∀ id ∈ s.donet, s.donet.get! id ≤ st.sched.time ∨
        (id ∈ st.sched.donet ∧ s.donet.get! id = st.sched.donet.get! id)) ∧
      (s.time = st.sched.time ∨ (tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
        s.time = st.sched.time + 1)) := by
    rintro s rfl
    obtain ⟨h1, h2, h3, h4⟩ := schedHandle_sfacts st.sched tr
    exact ⟨fun h => h1.trans h, fun e he => Or.inl (h3 he), h4, Or.inl h2⟩
  rcases nextState_step crypto addr codec st tr with
    ⟨-, hs⟩ | ⟨dest, ctx, l, htr, -, -, -, -, hs⟩
  · rw [hs]
    split
    · exact handle _ rfl
    · exact handle _ rfl
    · exact keep _ rfl
    · split
      · exact ⟨fun _ => rfl, fun e he => Or.inl he,
          fun id h => Or.inr ⟨h, rfl⟩, Or.inl rfl⟩
      · exact keep _ rfl
    · split
      · rename_i hok
        exact ⟨id, fun e he => Or.inl he, fun id h => Or.inr ⟨h, rfl⟩,
          Or.inr ⟨rfl, hok trivial, rfl⟩⟩
      · exact keep _ rfl
    · exact keep _ rfl
  · rw [hs]
    obtain ⟨t1, t2, t3, t4⟩ := schedTransmit_sfacts crypto addr
      (EnumeratedNetwork.schedHandle st.sched tr)
      (ChainStateImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st tr dest ctx)).2 dest
    obtain ⟨h1, h2, h3, h4⟩ := schedHandle_sfacts st.sched tr
    refine ⟨fun h => t1.trans (h1.trans h), fun e he => ?_, ?_,
      Or.inl (t2.trans h2)⟩
    · rcases t4 e he with h | ⟨hc, hst⟩
      · exact Or.inl (h3 h)
      · exact Or.inr ⟨hc.trans h2, h1 ▸ hst⟩
    · rw [t3]; exact h4

theorem interpretParams_eq (cparams : List (Option ChainStateAPI.Parameters))
    (hag : ProofBuilder.Params.Agree
      (fun p : ChainStateAPI.Parameters => p.toPublicParameters) cparams)
    (i : Nat) (p : ChainStateAPI.Parameters) (hp : HonestNode cparams i p) :
    p.toPublicParameters = interpretParams cparams := by
  obtain ⟨pub, hpub⟩ := hag
  rw [show p.toPublicParameters = pub from hpub i p hp]
  unfold interpretParams
  rcases hf : cparams.find? Option.isSome with _ | x
  · rw [List.find?_eq_none] at hf
    have := hf (some p) (List.mem_of_getElem? hp)
    simp at this
  · have hx := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    rcases x with _ | q
    · simp at hx
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
      exact (hpub j q hj).symm

theorem invar_nodeInvar {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes ChainStateImplementation.Message}
    {cparams : List (Option ChainStateAPI.Parameters)}
    {st : ChainNetwork.State} (hinv : Invar crypto addr codec cparams st)
    {id : NodeID} {n : ChainStateImplementation.Node}
    (h : HonestNode st.nodes id n) : NodeInvar crypto addr cparams st id n :=
  hinv.1 id n h

theorem handleHelper_inv {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (htr : tr = .local_ dest ctx l) (hok : EnumeratedNetwork.TransitionOk st tr)
    (n : ChainStateImplementation.Node)
    (hd : st.nodes[dest]!.isSome = true)
    (hn : AbstractChainState.Inv (fun _ => True) (fun _ => True)
      (fun _ => True) (interpretNode n)) :
    AbstractChainState.Inv (fun _ => True) (fun _ => True) (fun _ => True)
      (interpretNode (ChainStateImplementation.handleHelper codec n
        (stepRt crypto st tr dest ctx)).1) := by
  let ex : AbstractChainState.ExtraState Private :=
    ⟨n.params.toPublicParameters, Private.mk, interpretClocks st,
      fun _ => none, fun _ => none, fun _ => none⟩
  let ast : AbstractChainState.State Private :=
    ⟨st.sched.stable, st.sched.delay, st.sched.time, ex, []⟩
  let atr : AbstractChainState.Transition Private Nonce :=
    ⟨tr, ⟨Private.mk, fun _ => none, fun _ => none, fun _ => none⟩⟩
  have hclock : (stepRt crypto st tr dest ctx).sys.clock () =
      AbstractChainState.clockAt ast dest := by
    rw [stepRt_clock, clockAt_interpret st ast rfl dest hd]
  have htime : ∀ t, l = .timeout t → t ≤ ast.time := by
    intro t hl
    subst htr hl
    exact hok.2.2
  rw [handleHelper_interpret crypto codec ast atr n
    (stepRt crypto st tr dest ctx) dest l htr rfl hclock rfl htime]
  exact (AbstractChainState.nextNodeLocal_inv (pcallOf codec) crypto ast atr
    _ hn (fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩,
      fun _ _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩)).1

theorem invar_init {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State)
    (hag : ProofBuilder.Params.Agree
      (fun p : ChainStateAPI.Parameters => p.toPublicParameters) cparams)
    (hI : ChainStateImplementation.implParamsOkAt (crypto.directory addr) cparams)
    (hinit : EnumeratedNetwork.Init
      (ChainStateImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).init cparams st) :
    Invar crypto addr codec cparams st := by
  obtain ⟨⟨ht, -, hpc, hdc⟩, hn⟩ := hinit
  have hlen : st.nodes.length = cparams.length := by
    rw [hn]; simp [EnumeratedNetwork.initNodes]
  refine ⟨?_, ?_, ?_⟩
  · intro id n h
    have h' : cparams[id]?.map (Option.map ChainStateImplementation.init) =
        some (some n) := by
      rw [← EnumeratedNetwork.initNodes_get]
      have : st.nodes[id]? = some (some n) := h
      rw [hn] at this
      exact this
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 h'
    rcases x with _ | p
    · simp at hxe
    · simp only [Option.map_some, Option.some.injEq] at hxe
      subst hxe
      have hp : HonestNode cparams id p := hx
      obtain ⟨hsz, hid⟩ := hI.1.1 id p hp
      refine ⟨interpretParams_eq cparams hag id p hp, by rw [hlen]; exact hsz,
        hid, hI.2 id p hp, by simp [ChainStateImplementation.init, ht],
        by simp [ChainStateImplementation.init], ?_⟩
      show AbstractChainState.Inv _ _ _
        (interpretNode (ChainStateImplementation.init p))
      rw [interpretNode_init]
      exact AbstractChainState.inv_initNode _ _ _
  · intro id h
    exfalso
    have hk : st.sched.donet.keys = ∅ :=
      Finset.card_eq_zero.1 (by rw [← Dafny.Map.size_eq_card_keys]; exact hdc)
    have := (Dafny.Map.mem_keys _ _).2 h
    rw [hk] at this
    simp at this
  · intro evt he
    exfalso
    rw [Finset.card_eq_zero.1 hpc] at he
    simp at he

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (hinv : Invar crypto addr codec cparams st) :
    Invar crypto addr codec cparams (nextOf crypto addr codec st tr) := by
  obtain ⟨hni, hci, hpi⟩ := hinv
  obtain ⟨s1, s2, s3, s4⟩ := next_sched crypto addr codec st tr
  have hlen := next_length crypto addr codec st tr
  have hdelay : (nextOf crypto addr codec st tr).sched.delay = st.sched.delay :=
    (NetworkSimplification.nextState_facts crypto addr _ st tr).2.1
  have htle : st.sched.time ≤ (nextOf crypto addr codec st tr).sched.time := by
    rcases s4 with h | ⟨-, -, h⟩ <;> rw [h]
    exact Nat.le_succ _
  refine ⟨?_, ?_, ?_⟩
  · intro id n' h'
    have hs' := HonestNode.isSome h'
    have hg' := honestNode_iff_getElem!.1 h'
    rw [next_is_some] at hs'
    obtain ⟨n, hgn⟩ := Option.isSome_iff_exists.1 hs'
    have hn : HonestNode st.nodes id n := honestNode_iff_getElem!.2 hgn
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hni id n hn
    rcases nextNode_at crypto addr codec st tr id with
      h | ⟨ctx, l, htr, hid, hsome, hok, h⟩
    · rw [h, hgn] at hg'
      cases hg'
      exact ⟨i1, by rw [hlen]; exact i2, i3, i4, Nat.le_trans i5 htle, i6, i7⟩
    · rw [h] at hg'
      cases hg'
      have hnn : st.nodes[id]!.get! = n := by rw [hgn]; rfl
      rw [hnn]
      have hp := handleHelper_params codec n (stepRt crypto st tr id ctx)
      have hT : (nextOf crypto addr codec st tr).sched.time = st.sched.time := by
        rcases s4 with h | ⟨htk, -, -⟩
        · exact h
        · rw [htk] at htr; cases htr
      obtain ⟨-, j2, j3⟩ := handleHelper_time codec n
        (stepRt crypto st tr id ctx) st.sched.time i5
        (by
          rw [stepRt_clock]
          split
          · rename_i hm
            have := hci id hm
            simp only [Dafny.Map.get!]
            rw [Dafny.Map.get_eq_get? _ _ hm]
            exact this
          · exact Nat.zero_le _)
        (by
          intro t ht
          rw [(stepRt_ctx_evt crypto st tr id ctx).2.1, htr] at ht
          rw [htr] at hok
          cases l with
          | timeout t' =>
            simp only [EnumeratedNetwork.transitionEvent, Event.timeout.injEq]
              at ht
            subst ht
            exact hok.2.2
          | interrupt => simp [EnumeratedNetwork.transitionEvent] at ht
          | message _ _ _ _ => simp [EnumeratedNetwork.transitionEvent] at ht)
        i6
      refine ⟨by rw [hp]; exact i1, by rw [hp, hlen]; exact i2,
        by rw [hp]; exact i3,
        by rw [hp]; exact i4, by rw [hT]; exact j2, j3, ?_⟩
      rw [← hnn]
      exact handleHelper_inv crypto codec st tr id ctx l htr hok _ hsome
        (by rw [hnn]; exact i7)
  · intro id h
    have := s3 id ((Dafny.Map.mem_iff_get?_isSome _ _).2
      ((Dafny.Map.mem_iff_get?_isSome _ _).1 h))
    have e1 := Dafny.Map.get_eq_get? _ _ h
    have hget : (nextOf crypto addr codec st tr).sched.donet.get id h =
        (nextOf crypto addr codec st tr).sched.donet.get! id := by
      simp only [Dafny.Map.get!]; rw [e1]; rfl
    rw [hget]
    rcases this with h1 | ⟨hm, h2⟩
    · exact Nat.le_trans h1 htle
    · rw [h2]
      have := hci id hm
      have e2 := Dafny.Map.get_eq_get? _ _ hm
      have : st.sched.donet.get! id ≤ st.sched.time := by
        simp only [Dafny.Map.get!]; rw [e2]; exact this
      exact Nat.le_trans this htle
  · intro evt he
    rw [hlen, hdelay]
    rcases s2 evt he with h | ⟨hc, hst⟩
    · obtain ⟨p1, p2, p3⟩ := hpi evt h
      refine ⟨s1 p1, Nat.le_trans p2 htle, fun hd => ?_⟩
      rcases s4 with ht | ⟨htk, htick, ht⟩
      · rw [ht]; exact p3 hd
      · rw [ht]
        have := htick.1 evt ⟨h, hd⟩
        unfold Runtime.Time at *
        omega
    · refine ⟨s1 hst, by rw [hc]; exact htle, fun _ => ?_⟩
      rw [hc]
      rcases s4 with ht | ⟨htk, -, ht⟩
      · rw [ht]; unfold Runtime.Time at *; omega
      · rw [ht]; unfold Runtime.Time at *; omega

end ChainStateRemoveNetwork
