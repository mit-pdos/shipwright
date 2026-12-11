import Lib4H.ChainState.Invar

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ChainStateRemoveNetwork

def FetchActive (st : ChainNetwork.State) (asker holder : NodeID)
    (view : View) : Prop :=
  st.sched.stable = true ∧
  (∃ a, HonestNode st.nodes asker a ∧
    ChainStateImplementation.missing a = some view) ∧
  (∃ h cv b, HonestNode st.nodes holder h ∧ h.certs.get? view = some cv ∧
    HotStuffBlock.blockOfValue cv.2 = some b ∧ h.store.get? view = some b)

noncomputable def answerMsg
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (holder : NodeID) (view : View) :
    Runtime.Message :=
  let cv := (st.nodes[holder]!.get!.certs.get? view).get!
  codec.enc (.block view (HotStuffBlock.blockOfValue cv.2).get! cv.1)

def fetchMsg (codec : Codec.Bytes ChainStateImplementation.Message)
    (asker : NodeID) (view : View) : Runtime.Message :=
  codec.enc (.fetch asker view)

def copyAt (created : Nat) (dest src : NodeID) (msg : Runtime.Message) :
    EnumeratedNetwork.MessageEvent :=
  { created := created, dest := dest, src := src, msg := msg, sigs := [] }

noncomputable def copies (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (dest src : NodeID) (msg : Runtime.Message) : Finset Nat :=
  (pendingm.filter (fun e => e.dest = dest ∧ e.src = src ∧ e.msg = msg ∧
    e.sigs = [])).image (·.created)

noncomputable def firstCopy (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (dest src : NodeID) (msg : Runtime.Message) :
    Option EnumeratedNetwork.MessageEvent :=
  if h : (copies pendingm dest src msg).Nonempty then
    some (copyAt ((copies pendingm dest src msg).min' h) dest src msg)
  else
    none

def fireTime (n : ChainStateImplementation.Node) (view : View) : Time :=
  match n.fetching with
  | some (v, t) => if v = view then t + n.params.duration + 1 else 0
  | none => 0

def timerMeasure (st : ChainNetwork.State) (asker : NodeID) (F : Time) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  if st.sched.time < F then
    ((4, F - st.sched.time), .tickF)
  else
    match st.sched.donet.get? asker with
    | some d =>
      if st.sched.time ≤ d then ((3, d + 2 - st.sched.time), .tickF)
      else ((3, F - d + 1), .timeoutF asker)
    | none => ((3, F + 2), .timeoutF asker)

noncomputable def fetchMeasure
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (asker holder : NodeID) (view : View) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  if FetchActive st asker holder view then
    match firstCopy st.sched.pendingm asker holder
        (answerMsg codec st holder view) with
    | some e => ((1, 0), .messageF e)
    | none =>
      match firstCopy st.sched.pendingm holder asker
          (fetchMsg codec asker view) with
      | some e => ((2, 0), .messageF e)
      | none =>
        timerMeasure st asker (fireTime st.nodes[asker]!.get! view)
  else
    ((0, 0), .stabilizeF)

def pushFire (n : ChainStateImplementation.Node) : Time :=
  match n.pushed with
  | some t => t + n.params.duration + 1
  | none => 0

def LearnActive (st : ChainNetwork.State) (holder : NodeID) : Prop :=
  st.sched.stable = true ∧
  ∃ h c, HonestNode st.nodes holder h ∧ h.commitQC = some c

noncomputable def learnMeasure (st : ChainNetwork.State) (holder : NodeID) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  if LearnActive st holder then
    timerMeasure st holder (pushFire st.nodes[holder]!.get!)
  else
    ((0, 0), .stabilizeF)

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (task : AbstractChainState.Task) (st : ChainNetwork.State) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  match task with
  | .fetchF asker holder view => fetchMeasure codec st asker holder view
  | .learnF _ holder => learnMeasure st holder

noncomputable def refinement {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) :
    AbstractChainState.Route Private ChainStateAPI.Parameters
      ChainStateImplementation.Node ChainStateImplementation.Message Nonce
      (Nat × Nat) :=
  refinementOf crypto addr (0, 0) Orders.NatNat measure_

theorem mem_copies (p : Finset EnumeratedNetwork.MessageEvent)
    (dest src : NodeID) (msg : Runtime.Message) (c : Nat) :
    c ∈ copies p dest src msg ↔ copyAt c dest src msg ∈ p := by
  simp only [copies, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hd, hs, hm, hg⟩, rfl⟩
    obtain ⟨c', d', s', m', g'⟩ := e
    simp only at hd hs hm hg
    subst hd hs hm hg
    exact he
  · intro h
    exact ⟨_, ⟨h, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem firstCopy_some {p : Finset EnumeratedNetwork.MessageEvent}
    {dest src : NodeID} {msg : Runtime.Message}
    {e : EnumeratedNetwork.MessageEvent}
    (h : firstCopy p dest src msg = some e) :
    e ∈ p ∧ e = copyAt e.created dest src msg ∧
      ∀ c ∈ copies p dest src msg, e.created ≤ c := by
  unfold firstCopy at h
  split at h
  · rename_i hn
    cases h
    refine ⟨(mem_copies _ _ _ _ _).1 (Finset.min'_mem _ hn), rfl, ?_⟩
    intro c hc
    exact Finset.min'_le _ _ hc
  · cases h

theorem firstCopy_none {p : Finset EnumeratedNetwork.MessageEvent}
    {dest src : NodeID} {msg : Runtime.Message}
    (h : firstCopy p dest src msg = none) (c : Nat) :
    copyAt c dest src msg ∉ p := by
  unfold firstCopy at h
  split at h
  · cases h
  · rename_i hn
    intro hc
    exact hn ⟨c, (mem_copies _ _ _ _ _).2 hc⟩

theorem firstCopy_of_mem {p : Finset EnumeratedNetwork.MessageEvent}
    {dest src : NodeID} {msg : Runtime.Message} {c : Nat}
    (h : copyAt c dest src msg ∈ p) :
    ∃ e, firstCopy p dest src msg = some e := by
  unfold firstCopy
  have hn : (copies p dest src msg).Nonempty :=
    ⟨c, (mem_copies _ _ _ _ _).2 h⟩
  simp only [hn, ↓reduceDIte]
  exact ⟨_, rfl⟩

theorem firstCopy_stays {p p' : Finset EnumeratedNetwork.MessageEvent}
    {dest src : NodeID} {msg : Runtime.Message}
    {e : EnumeratedNetwork.MessageEvent} {time : Nat}
    (h : firstCopy p dest src msg = some e) (he : e ∈ p')
    (hnew : ∀ x ∈ p', x ∈ p ∨ x.created = time)
    (hold : ∀ x ∈ p, x.created ≤ time) :
    firstCopy p' dest src msg = some e := by
  obtain ⟨hep, hec, hmin⟩ := firstCopy_some h
  have hmem : e.created ∈ copies p' dest src msg := by
    rw [mem_copies]; rw [← hec]; exact he
  unfold firstCopy
  have hn : (copies p' dest src msg).Nonempty := ⟨_, hmem⟩
  simp only [hn, ↓reduceDIte, Option.some.injEq]
  have hm : (copies p' dest src msg).min' hn = e.created := by
    apply le_antisymm (Finset.min'_le _ _ hmem)
    apply Finset.le_min'
    intro c hc
    rw [mem_copies] at hc
    rcases hnew _ hc with hc' | hc'
    · exact hmin c ((mem_copies _ _ _ _ _).2 hc')
    · simp only [copyAt] at hc'
      rw [hc']
      exact hold e hep
  rw [hm, ← hec]

section Handler
open ChainStateImplementation

theorem applyContext_pres (P : Node → Prop)
    (hq : ∀ m cv, P m → P (learnQC m cv))
    (hl : ∀ m cv, P m → P (learnLock m cv))
    (hc : ∀ m cv, P m → P (learnCommit m cv))
    (he : ∀ m wp, P m → P (enter m wp))
    (n : Node) (ctx : ChainStateAPI.Context) (hn : P n) :
    P (applyContext n ctx) := by
  have ho : ∀ {α : Type} {f : Node → α → Node},
      (∀ m x, P m → P (f m x)) → ∀ m a, P m → P (applyOpt f m a) := by
    intro α f hf m a hm
    cases a with
    | none => exact hm
    | some x => exact hf m x hm
  unfold applyContext
  refine ho he _ _ (ho hq _ _ (ho (fun m c h => ?_) _ _ (ho (fun m c h => ?_)
    _ _ (ho (fun m c h => ?_) _ _ (ho hq _ _ hn)))))
  · exact hc _ _ (hl _ _ (hq _ _ h))
  · exact hl _ _ (hq _ _ h)
  · exact hq _ _ h

theorem learnQC_certs (m : Node) (x : ValueCertificate × ViewValue) (v : View)
    (cv : ValueCertificate × ViewValue) (h : m.certs.get? v = some cv) :
    (learnQC m x).certs.get? v = some cv := by
  unfold learnQC
  rcases hb : HotStuffBlock.blockOfValue x.2 with _ | b
  · exact h
  · dsimp only
    split_ifs with hc
    · exact h
    · have hv : v ≠ x.1.view := by
        rintro rfl
        simp [Dafny.Map.contains, h] at hc
      rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hv]
      exact h

theorem applyContext_certs (n : Node) (ctx : ChainStateAPI.Context) (v : View)
    (cv : ValueCertificate × ViewValue) (h : n.certs.get? v = some cv) :
    (applyContext n ctx).certs.get? v = some cv := by
  refine applyContext_pres (fun m => m.certs.get? v = some cv)
    (fun m x hm => learnQC_certs m x v cv hm) (fun m x hm => ?_)
    (fun m x hm => ?_) (fun m x hm => ?_) n ctx h
  · unfold learnLock; split
    · exact hm
    · split_ifs <;> exact hm
  · unfold learnCommit; split
    · exact hm
    · split_ifs <;> exact hm
  · unfold enter; split_ifs <;> exact hm

theorem applyContext_fetching (n : Node) (ctx : ChainStateAPI.Context) :
    (applyContext n ctx).fetching = n.fetching := by
  refine applyContext_pres (fun m => m.fetching = n.fetching)
    (fun m x hm => ?_) (fun m x hm => ?_) (fun m x hm => ?_)
    (fun m x hm => ?_) n ctx rfl
  · unfold learnQC
    rcases HotStuffBlock.blockOfValue x.2 with _ | b <;> exact hm
  · unfold learnLock; split
    · exact hm
    · split_ifs <;> exact hm
  · unfold learnCommit; split
    · exact hm
    · split_ifs <;> exact hm
  · unfold enter; split_ifs <;> exact hm

def preNode (n : Node) (ctx : ChainStateAPI.Context) (T : Time) (F : Nat) :
    Node :=
  { applyContext n ctx with time := T, frontier := F }

theorem preNode_params (n : Node) (ctx : ChainStateAPI.Context) (T : Time)
    (F : Nat) : (preNode n ctx T F).params = n.params :=
  applyContext_params n ctx

theorem retargetT_eq (n : Node) : ∃ t d,
    retarget n = { n with target := t, decidedQC := d } := by
  have h1 : ∀ m : Node, ∃ t d,
      retargetOnce m = { m with target := t, decidedQC := d } := by
    intro m; unfold retargetOnce; split
    · exact ⟨m.target, m.decidedQC, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨t1, d1, e1⟩ := h1 n
  obtain ⟨t2, d2, e2⟩ := h1 (retargetOnce n)
  refine ⟨t2, d2, ?_⟩
  unfold retarget; rw [e2, e1]

theorem retargetT_pres {β : Type} (g : Node → β)
    (hg : ∀ m t d, g { m with target := t, decidedQC := d } = g m) (n : Node) :
    g (retarget n) = g n := by
  obtain ⟨t, d, e⟩ := retargetT_eq n
  rw [e, hg]

theorem retargetT_certs (n : Node) : (retarget n).certs = n.certs :=
  retargetT_pres (fun m => m.certs) (fun _ _ _ => rfl) n
theorem retargetT_store (n : Node) : (retarget n).store = n.store :=
  retargetT_pres (fun m => m.store) (fun _ _ _ => rfl) n
theorem retargetT_fetching (n : Node) : (retarget n).fetching = n.fetching :=
  retargetT_pres (fun m => m.fetching) (fun _ _ _ => rfl) n
theorem retargetT_params (n : Node) : (retarget n).params = n.params :=
  retargetT_pres (fun m => m.params) (fun _ _ _ => rfl) n

theorem handleHelper_timeout {Env : Type} (codec : Codec.Bytes Message)
    (n : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (t : Time) (hevt : rt.evt = .timeout t)
    (hne : empty n.params n = false) :
    handleHelper codec n rt =
      match sendFetch codec (retarget (preNode n rt.ctx
        (if t > n.time then t else n.time) n.frontier)) rt.sys rt.env
        (if t > n.time then t else n.time) with
      | (a, b) => sendCommit codec a rt.sys b
          (if t > n.time then t else n.time) := by
  unfold handleHelper handleStep
  rw [hevt]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hnd : nowDecidedOf n (Event.timeout t) (rt.ctx.committed ()) = none :=
    rfl
  have ham : ∀ m, applyMessage codec m rt = (m, rt.env) := by
    intro m
    unfold applyMessage
    rw [hevt]
  simp only [hnd, ham, ite_self, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte]
  rfl

theorem handleHelper_message {Env : Type} (codec : Codec.Bytes Message)
    (n : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (hevt : rt.evt = .message msg sigs) :
    ∃ T F, handleHelper codec n rt =
      if (codec.dec msg).isSome then
        (retarget (applyMessage codec (preNode n rt.ctx T F) rt).1,
          (applyMessage codec (preNode n rt.ctx T F) rt).2)
      else
        (retarget (learnEntered (applyMessage codec (preNode n rt.ctx T F)
            rt).1 rt.ctx),
          (applyMessage codec (preNode n rt.ctx T F) rt).2) := by
  unfold handleHelper handleStep
  rw [hevt]
  exact ⟨_, _, rfl⟩

theorem handleHelper_message_own {Env : Type} (codec : Codec.Bytes Message)
    (n : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (hevt : rt.evt = .message msg sigs) (hd : (codec.dec msg).isSome = true) :
    ∃ T F, handleHelper codec n rt =
      (retarget (applyMessage codec (preNode n rt.ctx T F) rt).1,
        (applyMessage codec (preNode n rt.ctx T F) rt).2) := by
  obtain ⟨T, F, h⟩ := handleHelper_message codec n rt msg sigs hevt
  simp only [hd, ↓reduceIte] at h
  exact ⟨T, F, h⟩

theorem handleHelper_interrupt {Env : Type} (codec : Codec.Bytes Message)
    (n : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (hevt : rt.evt = .interrupt) :
    ∃ T F, (handleHelper codec n rt).1 =
      retarget (learnEntered (preNode n rt.ctx T F) rt.ctx) := by
  unfold handleHelper handleStep
  rw [hevt]
  have ham : ∀ m, applyMessage codec m rt = (m, rt.env) := by
    intro m
    unfold applyMessage
    rw [hevt]
  simp only [ham]
  exact ⟨_, _, rfl⟩

theorem applyMessage_node {Env : Type} (codec : Codec.Bytes Message)
    (m : Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature) :
    (applyMessage codec m rt).1 = m ∨
      (∃ x, (applyMessage codec m rt).1 = learnQC m x) ∨
      ∃ c, (applyMessage codec m rt).1 = applyLearned m c := by
  unfold applyMessage learnPushed
  repeat' split
  all_goals
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem sendCommit_node {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (t : Time) :
    (sendCommit codec m sys env t).1 = m ∨
      (sendCommit codec m sys env t).1 = { m with pushed := some t } := by
  unfold sendCommit
  repeat' split
  all_goals
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (dsimp only; split <;> first | exact Or.inl rfl | exact Or.inr rfl)

theorem applyCommitted_pres (P : Node → Prop)
    (hq : ∀ m cv, P m → P (learnQC m cv))
    (hl : ∀ m cv, P m → P (learnLock m cv))
    (hc : ∀ m cv, P m → P (learnCommit m cv))
    (m : Node) (c : View × ValueCertificate × ViewValue) (hm : P m) :
    P (applyCommitted m c) :=
  hc _ _ (hl _ _ (hq _ _ hm))

theorem applyCommitted_certs (m : Node) (c : View × ValueCertificate × ViewValue)
    (v : View) (cv : ValueCertificate × ViewValue)
    (h : m.certs.get? v = some cv) :
    (applyCommitted m c).certs.get? v = some cv := by
  refine applyCommitted_pres (fun m => m.certs.get? v = some cv)
    (fun m x hm => learnQC_certs m x v cv hm) (fun m x hm => ?_)
    (fun m x hm => ?_) m c h
  · unfold learnLock; split
    · exact hm
    · split_ifs <;> exact hm
  · unfold learnCommit; split
    · exact hm
    · split_ifs <;> exact hm

theorem applyCommitted_fetching (m : Node)
    (c : View × ValueCertificate × ViewValue) :
    (applyCommitted m c).fetching = m.fetching := by
  refine applyCommitted_pres (fun x => x.fetching = m.fetching)
    (fun m x hm => ?_) (fun m x hm => ?_) (fun m x hm => ?_) m c rfl
  · unfold learnQC
    rcases HotStuffBlock.blockOfValue x.2 with _ | b <;> exact hm
  · unfold learnLock; split
    · exact hm
    · split_ifs <;> exact hm
  · unfold learnCommit; split
    · exact hm
    · split_ifs <;> exact hm

theorem applyLearned_certs (m : Node) (c : View × ValueCertificate × ViewValue)
    (v : View) (cv : ValueCertificate × ViewValue)
    (h : m.certs.get? v = some cv) :
    (applyLearned m c).certs.get? v = some cv := by
  have h1 := learnQC_certs m c.2 v cv h
  unfold applyLearned learnCommit; split
  · exact h1
  · split_ifs <;> exact h1

theorem applyLearned_fetching (m : Node)
    (c : View × ValueCertificate × ViewValue) :
    (applyLearned m c).fetching = m.fetching := by
  have h1 : (learnQC m c.2).fetching = m.fetching := by
    unfold learnQC
    rcases HotStuffBlock.blockOfValue c.2.2 with _ | b <;> rfl
  unfold applyLearned learnCommit; split
  · exact h1
  · split_ifs <;> exact h1

theorem learnEntered_node (m : Node) (ctx : ChainStateAPI.Context) :
    learnEntered m ctx = m ∨ ∃ c, learnEntered m ctx = applyLearned m c := by
  unfold learnEntered learnPushed
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

theorem learnEntered_certs (m : Node) (ctx : ChainStateAPI.Context) (v : View)
    (cv : ValueCertificate × ViewValue) (h : m.certs.get? v = some cv) :
    (learnEntered m ctx).certs.get? v = some cv := by
  rcases learnEntered_node m ctx with he | ⟨c, he⟩ <;> rw [he]
  · exact h
  · exact applyLearned_certs m c v cv h

theorem learnEntered_fetching (m : Node) (ctx : ChainStateAPI.Context) :
    (learnEntered m ctx).fetching = m.fetching := by
  rcases learnEntered_node m ctx with he | ⟨c, he⟩ <;> rw [he]
  rw [applyLearned_fetching]

theorem applyCommitted_store_back (m : Node)
    (c : View × ValueCertificate × ViewValue) (v : View) (b : HotStuffBlock.Block)
    (hv : v ≠ c.2.1.view)
    (h : (applyCommitted m c).store.get? v = some b) :
    m.store.get? v = some b := by
  have hl : ∀ (m : Node) x, (learnLock m x).store = m.store := by
    intro m x; unfold learnLock; split
    · rfl
    · split_ifs <;> rfl
  have hk : ∀ (m : Node) x, (learnCommit m x).store = m.store := by
    intro m x; unfold learnCommit; split
    · rfl
    · split_ifs <;> rfl
  unfold applyCommitted at h
  rw [hk, hl] at h
  unfold learnQC at h
  rcases hb : HotStuffBlock.blockOfValue c.2.2 with _ | b'
  · rw [hb] at h; exact h
  · rw [hb] at h
    dsimp only at h
    rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hv] at h
    exact h
theorem sendFetch_node {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (t : Time) :
    (sendFetch codec m sys env t).1 = m ∨
      ∃ v, (sendFetch codec m sys env t).1 = { m with fetching := some (v, t) }
    := by
  unfold sendFetch
  split
  · exact Or.inl rfl
  · dsimp only
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

theorem handleHelper_certs {Env : Type} (codec : Codec.Bytes Message)
    (n : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (v : View) (cv : ValueCertificate × ViewValue)
    (h : n.certs.get? v = some cv) :
    (handleHelper codec n rt).1.certs.get? v = some cv := by
  have hp : ∀ T F, (preNode n rt.ctx T F).certs.get? v = some cv :=
    fun T F => applyContext_certs n rt.ctx v cv h
  cases he : rt.evt with
  | timeout t =>
    by_cases hne : empty n.params n = true
    · unfold handleHelper; rw [he]; simp only [hne, ↓reduceIte]; exact h
    · rw [handleHelper_timeout codec n rt t he (by simpa using hne)]
      have h1 := sendFetch_node codec (retarget (preNode n rt.ctx
          (if t > n.time then t else n.time) n.frontier)) rt.sys rt.env
          (if t > n.time then t else n.time)
      have h0 : (retarget (preNode n rt.ctx (if t > n.time then t else n.time)
          n.frontier)).certs.get? v = some cv := by
        rw [retargetT_certs]; exact hp _ _
      revert h1
      rcases sendFetch codec (retarget (preNode n rt.ctx
          (if t > n.time then t else n.time) n.frontier)) rt.sys rt.env
          (if t > n.time then t else n.time) with ⟨a, b⟩
      intro h1
      dsimp only at h1 ⊢
      rcases sendCommit_node codec a rt.sys b
          (if t > n.time then t else n.time) with h2 | h2 <;> rw [h2] <;>
        rcases h1 with h1 | ⟨w, h1⟩ <;> subst h1 <;> exact h0
  | message msg sigs =>
    obtain ⟨T, F, h1⟩ := handleHelper_message codec n rt msg sigs he
    rw [h1]
    split
    all_goals dsimp only
    all_goals (try simp only [retargetT_certs, retargetT_fetching])
    all_goals first
      | apply learnEntered_certs
      | rw [learnEntered_fetching]
      | skip
    all_goals rcases applyMessage_node codec (preNode n rt.ctx T F) rt with
      h2 | ⟨x, h2⟩ | ⟨c, h2⟩ <;> rw [h2]
    · exact hp _ _
    · exact learnQC_certs _ x v cv (hp _ _)
    · exact applyLearned_certs _ c v cv (hp _ _)
    · exact hp _ _
    · exact learnQC_certs _ x v cv (hp _ _)
    · exact applyLearned_certs _ c v cv (hp _ _)
  | interrupt =>
    obtain ⟨T, F, h1⟩ := handleHelper_interrupt codec n rt he
    rw [h1]
    try simp only [retargetT_certs, retargetT_fetching]
    first
    | exact learnEntered_certs _ _ _ _ (hp _ _)
    | (rw [learnEntered_fetching]; exact hp _ _)

theorem handleHelper_fetching {Env : Type} (codec : Codec.Bytes Message)
    (n : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (hevt : ∀ t, rt.evt ≠ .timeout t) :
    (handleHelper codec n rt).1.fetching = n.fetching := by
  have hp : ∀ T F, (preNode n rt.ctx T F).fetching = n.fetching :=
    fun T F => applyContext_fetching n rt.ctx
  cases he : rt.evt with
  | timeout t => exact absurd he (hevt t)
  | message msg sigs =>
    obtain ⟨T, F, h1⟩ := handleHelper_message codec n rt msg sigs he
    rw [h1]
    split
    all_goals dsimp only
    all_goals (try simp only [retargetT_certs, retargetT_fetching])
    all_goals first
      | apply learnEntered_certs
      | rw [learnEntered_fetching]
      | skip
    all_goals rcases applyMessage_node codec (preNode n rt.ctx T F) rt with
      h2 | ⟨x, h2⟩ | ⟨c, h2⟩ <;> rw [h2]
    · exact hp _ _
    · rw [← hp T F]; unfold learnQC
      rcases HotStuffBlock.blockOfValue x.2 with _ | b <;> rfl
    · rw [applyLearned_fetching]; exact hp _ _
    · exact hp _ _
    · rw [← hp T F]; unfold learnQC
      rcases HotStuffBlock.blockOfValue x.2 with _ | b <;> rfl
    · rw [applyLearned_fetching]; exact hp _ _
  | interrupt =>
    obtain ⟨T, F, h1⟩ := handleHelper_interrupt codec n rt he
    rw [h1]
    try simp only [retargetT_certs, retargetT_fetching]
    first
    | exact learnEntered_certs _ _ _ _ (hp _ _)
    | (rw [learnEntered_fetching]; exact hp _ _)

end Handler

section Fetch
open ChainStateImplementation

theorem sendFetch_cases {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (t : Time) :
    ((sendFetch codec m sys env t).1 = m ∧
      (missing m = none ∨ ∃ v t', missing m = some v ∧
        m.fetching = some (v, t') ∧ ¬ t' + m.params.duration < t)) ∨
    ∃ v, missing m = some v ∧
      (sendFetch codec m sys env t).1 = { m with fetching := some (v, t) } ∧
      (sendFetch codec m sys env t).2 =
        RuntimeLibrary.transmitAll sys.transmit env
          (codec.enc (.fetch m.params.id v)) [] m.params.size := by
  unfold sendFetch
  rcases hm : missing m with _ | v
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · dsimp only
    rcases hf : m.fetching with _ | ⟨v', t'⟩
    · exact Or.inr ⟨v, rfl, rfl, rfl⟩
    · dsimp only
      by_cases hd : ((v' != v) || decide (t' + m.params.duration < t)) = true
      · simp only [hd, ↓reduceIte]
        exact Or.inr ⟨v, rfl, rfl, rfl⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
          not_or, not_not] at hd
        refine Or.inl ⟨trivial, Or.inr ⟨v, t', rfl, ?_, hd.2⟩⟩
        rw [hd.1]

theorem sendCommit_fst_eq {Env : Type} (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (t : Time) :
    (sendCommit codec m sys env t).1 =
      { m with pushed := (sendCommit codec m sys env t).1.pushed } := by
  rcases sendCommit_node codec m sys env t with h | h <;> rw [h]

theorem applyMessage_fetch {Env : Type} (codec : Codec.Bytes Message)
    (m : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (hevt : rt.evt = .message msg sigs) (asker : NodeID) (v : View)
    (hdec : codec.dec msg = some (.fetch asker v))
    (hlt : asker < m.params.size) (b : HotStuffBlock.Block)
    (cv : ValueCertificate × ViewValue) (hb : m.store.get? v = some b)
    (hc : m.certs.get? v = some cv) :
    applyMessage codec m rt =
      (m, rt.sys.transmit rt.env asker (codec.enc (.block v b cv.1)) []) := by
  unfold applyMessage
  rw [hevt]
  simp only [hdec, hlt, ↓reduceIte, hb, hc]

theorem applyMessage_fetch_node {Env : Type} (codec : Codec.Bytes Message)
    (m : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (hevt : rt.evt = .message msg sigs) (asker : NodeID) (v : View)
    (hdec : codec.dec msg = some (.fetch asker v)) :
    (applyMessage codec m rt).1 = m := by
  unfold applyMessage
  rw [hevt]
  simp only [hdec]
  split_ifs
  · split <;> rfl
  · rfl

end Fetch

theorem transmitAll_succ' {Env LazySig : Type}
    (t : NodeRuntime.Transmitter Env LazySig) (e : Env)
    (msg : Runtime.Message) (sigs : List LazySig) (n : Nat) :
    RuntimeLibrary.transmitAll t e msg sigs (n + 1) =
      RuntimeLibrary.transmitAll t (t e n msg sigs) msg sigs n := by
  rw [RuntimeLibrary.transmitAll]; simp

theorem transmitAll_mem' (k : Runtime.Directory.Indexed) (e : Buffer)
    (msg : Runtime.Message) (sigs : List LazySignature) (n : Nat) :
    e ⊆ RuntimeLibrary.transmitAll (EnumeratedNetwork.nodeTransmit k) e msg
        sigs n ∧
    ∀ i, i < n → i < k.size →
      ({ dest := k.address! i, msg := msg, sigs := sigs } :
          EnumeratedNetwork.Transmission) ∈
        RuntimeLibrary.transmitAll (EnumeratedNetwork.nodeTransmit k) e msg
          sigs n := by
  induction n generalizing e with
  | zero => exact ⟨by simp [RuntimeLibrary.transmitAll], fun i hi => by omega⟩
  | succ n ih =>
    rw [transmitAll_succ']
    have hsub : e ⊆ EnumeratedNetwork.nodeTransmit k e n msg sigs := by
      simp only [EnumeratedNetwork.nodeTransmit]
      split
      · simp [EnumeratedNetwork.transmit]
      · exact subset_refl _
    obtain ⟨ih1, ih2⟩ := ih (EnumeratedNetwork.nodeTransmit k e n msg sigs)
    refine ⟨hsub.trans ih1, fun i hi hk => ?_⟩
    by_cases h : i < n
    · exact ih2 i h hk
    · have : i = n := by omega
      subst this
      apply ih1
      simp [EnumeratedNetwork.nodeTransmit, EnumeratedNetwork.transmit, hk]

open ChainStateImplementation in
theorem sendCommit_sub (codec : Codec.Bytes Message) (m : Node)
    (sys : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (t : Time) (k : Runtime.Directory.Indexed)
    (hk : sys.transmit = EnumeratedNetwork.nodeTransmit k) :
    env ⊆ (sendCommit codec m sys env t).2 := by
  unfold sendCommit
  repeat' split
  all_goals
    first
    | exact subset_refl _
    | (rw [hk]; exact (transmitAll_mem' k _ _ _ _).1)
    | (dsimp only; split
       · rw [hk]; exact (transmitAll_mem' k _ _ _ _).1
       · exact subset_refl _)

theorem step_cases {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    (¬ EnumeratedNetwork.TransitionOk st tr ∧
      (nextOf crypto addr codec st tr).nodes = st.nodes ∧
      (nextOf crypto addr codec st tr).sched =
        (match tr with
          | .local_ _ _ (.message ..) | .local_ _ _ (.timeout _) =>
              EnumeratedNetwork.schedHandle st.sched tr
          | _ => st.sched)) ∨
    (∃ g, tr = .global g ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (nextOf crypto addr codec st tr).nodes = st.nodes ∧
      (nextOf crypto addr codec st tr).sched =
        (match g with
          | .stabilize => { st.sched with stable := true }
          | .tick => { st.sched with time := st.sched.time + 1 }
          | .noop => st.sched)) ∨
    (∃ dest ctx l, tr = .local_ dest ctx l ∧
      EnumeratedNetwork.TransitionOk st tr ∧
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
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
    · right; left
      refine ⟨g, rfl, hok, ?_, ?_⟩ <;>
        cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
    · right; right
      rcases nextState_step crypto addr codec st (.local_ dest ctx l) with
        ⟨hn, hs⟩ | ⟨d, c, l', htr, hd, hs, hok', hn, hsc⟩
      · have hok' := hok
        simp only [EnumeratedNetwork.TransitionOk] at hok'
        refine ⟨dest, ctx, l, rfl, hok, hok'.1, hok'.2.1, ?_, ?_⟩
        · simp only [nextOf, EnumeratedNetwork.nextState, hok,
            not_true_eq_false, dite_false, Option.get_eq_get!]
          rfl
        · simp only [nextOf, EnumeratedNetwork.nextState, hok,
            not_true_eq_false, dite_false, Option.get_eq_get!]
          rfl
      · cases htr
        exact ⟨dest, ctx, l, rfl, hok, hd, hs, hn, hsc⟩
  · left
    refine ⟨hok, ?_, ?_⟩
    · rcases tr with g | ⟨dest, ctx, l⟩
      · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
      · cases l <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
    · rcases tr with g | ⟨dest, ctx, l⟩
      · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
      · cases l <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem schedHandle_pendingm {Nonce : Type} (s : EnumeratedNetwork.Schedule)
    (tr : ChainNetwork.Transition Nonce) :
    (EnumeratedNetwork.schedHandle s tr).pendingm ⊆ s.pendingm := by
  unfold EnumeratedNetwork.schedHandle
  split
  · exact Finset.sdiff_subset
  · split_ifs <;> exact subset_refl _
  · exact subset_refl _

theorem schedHandle_time {Nonce : Type} (s : EnumeratedNetwork.Schedule)
    (tr : ChainNetwork.Transition Nonce) :
    (EnumeratedNetwork.schedHandle s tr).time = s.time ∧
      (EnumeratedNetwork.schedHandle s tr).stable = s.stable := by
  unfold EnumeratedNetwork.schedHandle
  split
  · exact ⟨rfl, rfl⟩
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem schedTransmit_facts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (s : EnumeratedNetwork.Schedule) (buf : Buffer) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr s buf src).time = s.time ∧
    (EnumeratedNetwork.schedTransmit crypto addr s buf src).stable = s.stable ∧
    (EnumeratedNetwork.schedTransmit crypto addr s buf src).donet = s.donet ∧
    s.pendingm ⊆ (EnumeratedNetwork.schedTransmit crypto addr s buf src).pendingm ∧
    (∀ x ∈ (EnumeratedNetwork.schedTransmit crypto addr s buf src).pendingm,
      x ∈ s.pendingm ∨ x.created = s.time) := by
  unfold EnumeratedNetwork.schedTransmit
  split
  · refine ⟨rfl, rfl, rfl, Finset.subset_union_left, fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact Or.inl h
    · right
      simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion] at h
      obtain ⟨xm, -, hx⟩ := h
      split at hx
      · simp only [Finset.mem_singleton] at hx
        rw [hx]
      · simp at hx
  · exact ⟨rfl, rfl, rfl, subset_refl _, fun x hx => Or.inl hx⟩

theorem schedTransmit_lands {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (s : EnumeratedNetwork.Schedule) (buf : Buffer) (src : Nat)
    (d : Runtime.Directory.Indexed) (hd : (crypto.directory addr) = d.dir)
    (i : NodeID) (hi : i < d.size) (msg : Runtime.Message)
    (sigs : List LazySignature)
    (hm : ({ dest := d.address! i, msg := msg, sigs := sigs } :
      EnumeratedNetwork.Transmission) ∈ buf)
    (hs : s.stable = true) :
    ({ created := s.time, dest := i, src := src, msg := msg, sigs := sigs } :
      EnumeratedNetwork.MessageEvent) ∈
      (EnumeratedNetwork.schedTransmit crypto addr s buf src).pendingm := by
  unfold EnumeratedNetwork.schedTransmit
  simp only [hs, ↓reduceIte]
  apply Finset.mem_union_right
  simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion]
  refine ⟨_, hm, ?_⟩
  simp only [EnumeratedNetwork.resolve_address! crypto addr d hd hi,
    Finset.mem_singleton]

def donetAfter {Nonce : Type} (st : ChainNetwork.State)
    (tr : ChainNetwork.Transition Nonce) (a : NodeID) : Option Time :=
  match tr with
  | .local_ d _ (.timeout lt) =>
    if d = a ∧ lt ≤ st.sched.time ∧
        (a ∉ st.sched.donet ∨ lt > st.sched.donet.get! a) then some lt
    else st.sched.donet.get? a
  | _ => st.sched.donet.get? a

theorem step_sched {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    let st' := nextOf crypto addr codec st tr
    (st'.sched.time =
      if tr = .global .tick ∧ EnumeratedNetwork.TransitionOk st tr then
        st.sched.time + 1
      else st.sched.time) ∧
    (st.sched.stable = true → st'.sched.stable = true) ∧
    (∀ x ∈ st'.sched.pendingm, x ∈ st.sched.pendingm ∨
      x.created = st.sched.time) ∧
    (∀ e ∈ st.sched.pendingm, ¬ SimpleNetwork.Fair (.messageF e) st tr →
      e ∈ st'.sched.pendingm) ∧
    (∀ a, st'.sched.donet.get? a = donetAfter st tr a) := by
  intro st'
  have hH : ∀ s : EnumeratedNetwork.Schedule, s = st.sched →
      (EnumeratedNetwork.schedHandle s tr).time = st.sched.time ∧
      (EnumeratedNetwork.schedHandle s tr).stable = st.sched.stable ∧
      (∀ e ∈ st.sched.pendingm, ¬ SimpleNetwork.Fair (.messageF e) st tr →
        e ∈ (EnumeratedNetwork.schedHandle s tr).pendingm) ∧
      (EnumeratedNetwork.schedHandle s tr).pendingm ⊆ st.sched.pendingm ∧
      (∀ a, (EnumeratedNetwork.schedHandle s tr).donet.get? a =
        donetAfter st tr a) := by
    rintro s rfl
    refine ⟨(schedHandle_time _ _).1, (schedHandle_time _ _).2, ?_,
      schedHandle_pendingm _ _, ?_⟩
    · intro e he hnf
      rcases tr with g | ⟨dest, ctx, l⟩
      · exact he
      · cases l with
        | interrupt => exact he
        | timeout lt =>
          simp only [EnumeratedNetwork.schedHandle]
          split_ifs <;> exact he
        | message created src msg presigs =>
          simp only [EnumeratedNetwork.schedHandle, Finset.mem_sdiff,
            Finset.mem_singleton]
          refine ⟨he, fun hc => hnf ?_⟩
          subst hc
          exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    · intro a
      unfold donetAfter
      rcases tr with g | ⟨dest, ctx, l⟩
      · rfl
      · cases l with
        | interrupt => rfl
        | message => rfl
        | timeout lt =>
          simp only [EnumeratedNetwork.schedHandle]
          by_cases h1 : lt ≤ st.sched.time
          · by_cases h2 : dest ∉ st.sched.donet ∨
                lt > st.sched.donet.get! dest
            · simp only [h1, h2, ↓reduceIte, true_and]
              by_cases hd : dest = a
              · subst hd
                simp only [Dafny.Map.get?_insert, true_and, h2, ↓reduceIte]
              · simp only [hd, false_and, ↓reduceIte]
                exact Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm hd)
            · simp only [h1, h2, ↓reduceIte, true_and]
              split_ifs with h3
              · obtain ⟨rfl, h4⟩ := h3
                exact absurd h4 h2
              · rfl
          · simp only [h1, ↓reduceIte, false_and, and_false]
  rcases step_cases crypto addr codec st tr with
    ⟨hok, hn, hs⟩ | ⟨g, rfl, hok, hn, hs⟩ |
      ⟨dest, ctx, l, rfl, hok, hd, hsm, hn, hs⟩
  ·
    have hnt : ¬ (tr = .global .tick ∧ EnumeratedNetwork.TransitionOk st tr) :=
      fun h => hok h.2
    simp only [st', hs, hnt, ↓reduceIte]
    rcases tr with g | ⟨dest, ctx, l⟩
    · refine ⟨rfl, id, fun x hx => Or.inl hx, fun e he _ => he,
        fun a => rfl⟩
    · cases l with
      | interrupt =>
        exact ⟨rfl, id, fun x hx => Or.inl hx, fun e he _ => he,
          fun a => rfl⟩
      | _ =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := hH st.sched rfl
        exact ⟨h1, fun h => h2.trans h, fun x hx => Or.inl (h4 hx), h3, h5⟩
  ·
    simp only [st', hs]
    cases g with
    | stabilize =>
      exact ⟨by simp, fun _ => rfl, fun x hx => Or.inl hx, fun e he _ => he,
        fun a => rfl⟩
    | tick =>
      exact ⟨by simp [hok], id, fun x hx => Or.inl hx, fun e he _ => he,
        fun a => rfl⟩
    | noop =>
      exact ⟨by simp, id, fun x hx => Or.inl hx, fun e he _ => he,
        fun a => rfl⟩
  ·
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH st.sched rfl
    obtain ⟨g1, g2, g3, g4, g5⟩ := schedTransmit_facts crypto addr
      (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
      (ChainStateImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).2 dest
    simp only [st', hs]
    refine ⟨by rw [g1, h1]; simp, fun h => by rw [g2, h2, h], ?_,
      fun e he hnf => g4 (h3 e he hnf), fun a => by rw [g3, h5]⟩
    intro x hx
    rcases g5 x hx with hx' | hx'
    · exact Or.inl (h4 hx')
    · exact Or.inr (hx'.trans h1)

macro "csomega" : tactic =>
  `(tactic| first | omega | ((try unfold Runtime.Time at *) <;>
    (try unfold Runtime.NodeID at *) <;> omega))

theorem timerMeasure_congr (st st' : ChainNetwork.State) (a : NodeID)
    (F : Time) (ht : st'.sched.time = st.sched.time)
    (hd : st'.sched.donet.get? a = st.sched.donet.get? a) :
    timerMeasure st' a F = timerMeasure st a F := by
  unfold timerMeasure; rw [ht, hd]

theorem fair_tickF {Nonce : Type} (st : ChainNetwork.State)
    (tr : ChainNetwork.Transition Nonce)
    (h : SimpleNetwork.Fair .tickF st tr) :
    tr = .global .tick ∧ EnumeratedNetwork.TransitionOk st tr := by
  rcases tr with g | ⟨_, _, _⟩
  · cases g <;> simp [SimpleNetwork.Fair, EnumeratedNetwork.TransitionOk] at h ⊢
    exact h
  · simp [SimpleNetwork.Fair] at h

theorem timer_step {Nonce : Type} (st st' : ChainNetwork.State)
    (tr : ChainNetwork.Transition Nonce) (a : NodeID) (F : Time)
    (ha : a < st.nodes.length)
    (htime : st'.sched.time =
      if tr = .global .tick ∧ EnumeratedNetwork.TransitionOk st tr then
        st.sched.time + 1
      else st.sched.time)
    (hdonet : st'.sched.donet.get? a = donetAfter st tr a)
    (hfire : ∀ ctx lt, tr = .local_ a ctx (.timeout lt) →
      lt ≤ st.sched.time → lt < F) :
    Orders.NatNat (timerMeasure st' a F).1 (timerMeasure st a F).1 ∨
      (¬ SimpleNetwork.Fair (timerMeasure st a F).2 st tr ∧
        (timerMeasure st a F).1 = (timerMeasure st' a F).1 ∧
        (timerMeasure st a F).2 = (timerMeasure st' a F).2) := by
  have hmem : a ∈ st.sched.donet ↔ (st.sched.donet.get? a).isSome :=
    Dafny.Map.mem_iff_get?_isSome _ _
  have hget : st.sched.donet.get! a = (st.sched.donet.get? a).get! := rfl
  by_cases htick : tr = .global .tick ∧ EnumeratedNetwork.TransitionOk st tr
  ·
    have ht' : st'.sched.time = st.sched.time + 1 := by
      rw [htime, if_pos htick]
    have hd' : st'.sched.donet.get? a = st.sched.donet.get? a := by
      rw [hdonet, htick.1]; rfl
    by_cases h3 : ¬ st.sched.time < F ∧
        ∀ d, st.sched.donet.get? a = some d → d < st.sched.time
    ·
      have heq : timerMeasure st' a F = timerMeasure st a F := by
        unfold timerMeasure
        rw [ht', hd']
        have h4 : ¬ st.sched.time + 1 < F := by csomega
        simp only [h3.1, h4, ↓reduceIte]
        rcases hg : st.sched.donet.get? a with _ | d
        · rfl
        · have h5 := h3.2 d hg
          have h6 : ¬ st.sched.time ≤ d := by csomega
          have h7 : ¬ st.sched.time + 1 ≤ d := by csomega
          simp only [h6, h7, ↓reduceIte]
      right
      refine ⟨?_, by rw [heq], by rw [heq]⟩
      intro hf
      unfold timerMeasure at hf
      simp only [h3.1, ↓reduceIte] at hf
      rw [htick.1] at hf
      rcases hg : st.sched.donet.get? a with _ | d <;> rw [hg] at hf
      · exact hf ⟨ha, fun h => by rw [hmem, hg] at h; simp at h⟩
      · have h5 := h3.2 d hg
        have h6 : ¬ st.sched.time ≤ d := by csomega
        simp only [h6, ↓reduceIte] at hf
        exact hf ⟨ha, fun _ => by rw [hget, hg]; simp; csomega⟩
    left
    unfold timerMeasure
    rw [ht', hd']
    rcases hg : st.sched.donet.get? a with _ | d
    · have h4 : st.sched.time < F := by
        by_contra h
        exact h3 ⟨h, fun d hd => by rw [hg] at hd; cases hd⟩
      dsimp only
      split_ifs <;>
        simp only [Orders.NatNat, Orders.NatNatLess, true_and, and_true,
          Nat.lt_irrefl, false_or, or_false] <;> csomega
    · have h4 : st.sched.time < F ∨ st.sched.time ≤ d := by
        by_contra h
        simp only [not_or, not_lt, not_le] at h
        exact h3 ⟨by csomega, fun d' hd => by
          rw [hg] at hd; cases hd; csomega⟩
      dsimp only
      split_ifs <;>
        simp only [Orders.NatNat, Orders.NatNatLess, true_and, and_true,
          Nat.lt_irrefl, false_or, or_false] <;> csomega
  have ht' : st'.sched.time = st.sched.time := by rw [htime, if_neg htick]
  by_cases hc : ∃ ctx lt, tr = .local_ a ctx (.timeout lt) ∧
      lt ≤ st.sched.time ∧
      (a ∉ st.sched.donet ∨ lt > st.sched.donet.get! a)
  ·
    obtain ⟨ctx, lt, rfl, hlt, hc⟩ := hc
    have hlF := hfire ctx lt rfl hlt
    have hd' : st'.sched.donet.get? a = some lt := by
      rw [hdonet]; simp only [donetAfter, true_and, hlt, hc, and_self,
        ↓reduceIte]
    unfold timerMeasure
    rw [ht', hd']
    by_cases h1 : st.sched.time < F
    · right
      simp only [h1, ↓reduceIte, SimpleNetwork.Fair, and_true, true_and]
      simp
    · left
      have h2 : ¬ st.sched.time ≤ lt := by csomega
      simp only [h1, h2, ↓reduceIte]
      rw [hmem, hget] at hc
      rcases hg : st.sched.donet.get? a with _ | d
      · dsimp only
        simp only [Orders.NatNat, Orders.NatNatLess, Nat.lt_irrefl,
          false_or, true_and]
        csomega
      · simp only [hg, Option.isSome_some, not_true_eq_false,
          Option.get!_some, false_or] at hc
        have h3 : ¬ st.sched.time ≤ d := by csomega
        dsimp only
        simp only [h3, ↓reduceIte, Orders.NatNat, Orders.NatNatLess,
          Nat.lt_irrefl, false_or, true_and]
        csomega
  ·
    have hd' : st'.sched.donet.get? a = st.sched.donet.get? a := by
      rw [hdonet]
      unfold donetAfter
      rcases tr with g | ⟨d, ctx, l⟩
      · rfl
      · cases l with
        | timeout lt =>
          dsimp only
          split_ifs with h
          · obtain ⟨rfl, h1, h2⟩ := h
            exact absurd ⟨ctx, lt, rfl, h1, h2⟩ hc
          · rfl
        | _ => rfl
    have heq := timerMeasure_congr st st' a F ht' hd'
    right
    refine ⟨?_, by rw [heq], by rw [heq]⟩
    intro hf
    unfold timerMeasure at hf
    split_ifs at hf with h1
    · exact htick (fair_tickF st tr hf)
    · rcases hg : st.sched.donet.get? a with _ | d <;> rw [hg] at hf
      · simp only [SimpleNetwork.Fair] at hf
        have hn : a ∉ st.sched.donet := by rw [hmem, hg]; simp
        have := hf ⟨ha, fun h => absurd h hn⟩
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact this.elim
        · cases l with
          | timeout lt =>
            obtain ⟨rfl, h2, -⟩ := this
            exact hc ⟨ctx, lt, rfl, h2, Or.inl hn⟩
          | _ => exact this.elim
      · dsimp only at hf
        split_ifs at hf with h2
        · exact htick (fair_tickF st tr hf)
        · simp only [SimpleNetwork.Fair] at hf
          have hm : a ∈ st.sched.donet := by rw [hmem, hg]; rfl
          have := hf ⟨ha, fun _ => by rw [hget, hg]; simp; csomega⟩
          rcases tr with g | ⟨dest, ctx, l⟩
          · exact this.elim
          · cases l with
            | timeout lt =>
              obtain ⟨rfl, h3, h4⟩ := this
              exact hc ⟨ctx, lt, rfl, h3, Or.inr (h4 hm)⟩
            | _ => exact this.elim

theorem timerMeasure_fst (st : ChainNetwork.State) (a : NodeID) (F : Time) :
    3 ≤ (timerMeasure st a F).1.1 := by
  unfold timerMeasure
  split_ifs
  · simp
  · split
    · split_ifs <;> simp
    · simp

structure TaskInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : ChainNetwork.State) : Prop where
  nodes : ∀ i n, HonestNode st.nodes i n →
    n.params.size = st.nodes.length ∧ n.params.id = i ∧
      n.params.dir.dir = (crypto.directory addr)
  certs : ∀ i n, HonestNode st.nodes i n → ∀ v cv,
    n.certs.get? v = some cv → cv.1.view = v
  created : ∀ e ∈ st.sched.pendingm, e.created ≤ st.sched.time

theorem taskInvar_of {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes ChainStateImplementation.Message}
    {cparams : List (Option ChainStateAPI.Parameters)}
    {st : ChainNetwork.State} (hinv : Invar crypto addr codec cparams st) :
    TaskInvar crypto addr st :=
  { nodes := fun i n h =>
      let hn := invar_nodeInvar hinv h
      ⟨hn.2.1, hn.2.2.1, hn.2.2.2.1⟩
    certs := fun i n h v cv hc =>
      ((invar_nodeInvar hinv h).2.2.2.2.2.2.1.certs v cv hc).1
    created := fun e he => (hinv.2.2 e he).2.1 }

theorem honest_get! {T : Type} [Inhabited T] {nodes : List (Option T)}
    {i : Nat} {n : T} (h : HonestNode nodes i n) : nodes[i]!.get! = n := by
  simp [HonestNode] at h
  simp [getElem!_def, h]

theorem honest_lt {T : Type} {nodes : List (Option T)} {i : Nat} {n : T}
    (h : HonestNode nodes i n) : i < nodes.length := by
  by_contra hc
  simp [HonestNode, List.getElem?_eq_none (by omega : nodes.length ≤ i)] at h

theorem honest_isSome {T : Type} {nodes : List (Option T)} {i : Nat} {n : T}
    (h : HonestNode nodes i n) : nodes[i]!.isSome = true := by
  simp [HonestNode] at h
  simp [getElem!_def, h]

theorem honest_unique {T : Type} {nodes : List (Option T)} {i : Nat}
    {n m : T} (h1 : HonestNode nodes i n) (h2 : HonestNode nodes i m) :
    n = m := by
  simp only [HonestNode] at h1 h2
  rw [h1] at h2
  simpa using h2

theorem next_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (i : NodeID) (n : ChainStateImplementation.Node)
    (h : HonestNode st.nodes i n) :
    (∀ ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
      HonestNode (nextOf crypto addr codec st tr).nodes i
        (ChainStateImplementation.handleHelper codec n
          (stepRt crypto st tr i ctx)).1 ∧
      (nextOf crypto addr codec st tr).sched =
        EnumeratedNetwork.schedTransmit crypto addr
          (EnumeratedNetwork.schedHandle st.sched tr)
          (ChainStateImplementation.handleHelper codec n
            (stepRt crypto st tr i ctx)).2 i) ∧
    ((¬ ∃ ctx l, tr = .local_ i ctx l ∧
        EnumeratedNetwork.TransitionOk st tr) →
      HonestNode (nextOf crypto addr codec st tr).nodes i n) := by
  have hg := honest_get! h
  have hl := honest_lt h
  rcases step_cases crypto addr codec st tr with
    ⟨hok, hn, -⟩ | ⟨g, rfl, hok, hn, -⟩ |
      ⟨dest, ctx, l, rfl, hok, hd, hsm, hn, hs⟩
  · exact ⟨fun _ _ _ h' => absurd h' hok, fun _ => by rw [hn]; exact h⟩
  · exact ⟨fun _ _ h' _ => (by cases h'), fun _ => by rw [hn]; exact h⟩
  · by_cases hi : dest = i
    · subst hi
      refine ⟨fun ctx' l' htr _ => ?_, fun hne => absurd ⟨ctx, l, rfl, hok⟩ hne⟩
      cases htr
      rw [hg] at hn hs
      refine ⟨?_, hs⟩
      rw [hn]
      simp [HonestNode, List.getElem?_set, hl]
    · refine ⟨fun ctx' l' htr _ => by cases htr; exact absurd rfl hi,
        fun _ => ?_⟩
      rw [hn]
      simp only [HonestNode] at h ⊢
      rw [List.getElem?_set_ne hi]
      exact h

theorem dec_enc (codec : Codec.Bytes ChainStateImplementation.Message)
    (hcodec : Codec.Invertible codec) (m : ChainStateImplementation.Message) :
    codec.dec (codec.enc m) = some m := by
  have := hcodec m
  simpa [Codec.invertibleFor] using this

theorem transitionOk_local {Nonce : Type} (st : ChainNetwork.State)
    (i : NodeID) (n : ChainStateImplementation.Node)
    (h : HonestNode st.nodes i n) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : ∀ t, l = .timeout t → t ≤ st.sched.time) :
    EnumeratedNetwork.TransitionOk st (.local_ i ctx l) := by
  refine ⟨honest_lt h, honest_isSome h, ?_⟩
  cases l with
  | timeout t => exact hl t rfl
  | _ => trivial

theorem fair_messageF {Nonce : Type} (st : ChainNetwork.State)
    (tr : ChainNetwork.Transition Nonce) (e : EnumeratedNetwork.MessageEvent)
    (he : e ∈ st.sched.pendingm) (h : SimpleNetwork.Fair (.messageF e) st tr) :
    ∃ ctx created src presigs, tr = .local_ e.dest ctx
      (.message created src e.msg presigs) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact (h he).elim
  · cases l with
    | message created src msg presigs =>
      obtain ⟨rfl, -, -, rfl, -⟩ := h he
      exact ⟨ctx, created, src, presigs, rfl⟩
    | _ => exact (h he).elim

theorem fetch_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (hcodec : Codec.Invertible codec) (st : ChainNetwork.State)
    (tr : ChainNetwork.Transition Nonce) (hti : TaskInvar crypto addr st)
    (asker holder : NodeID) (view : View)
    (a h : ChainStateImplementation.Node) (cv : ValueCertificate × ViewValue)
    (b : HotStuffBlock.Block) (hstab : st.sched.stable = true)
    (ha : HonestNode st.nodes asker a)
    (hmiss : ChainStateImplementation.missing a = some view)
    (hh : HonestNode st.nodes holder h) (hcv : h.certs.get? view = some cv)
    (hb : HotStuffBlock.blockOfValue cv.2 = some b)
    (hs : h.store.get? view = some b)
    (hchk : ∀ ctx l, tr = .local_ asker ctx l →
      ∃ val, ctx.checkCertificate cv.1 () = some val ∧
        HotStuffBlock.blockOfValue val = some b) :
    (match tr with
      | .local_ d ctx (.message ..) =>
        d = asker ∧ ∃ cv', AbstractChainState.acceptBlock (pcallOf codec) ctx
          (EnumeratedNetwork.transitionEvent crypto tr) = some cv' ∧
          cv'.1.view = view
      | _ => False) ∨
    Orders.NatNat
      (fetchMeasure codec (nextOf crypto addr codec st tr) asker holder view).1
      (fetchMeasure codec st asker holder view).1 ∨
    (¬ SimpleNetwork.Fair (fetchMeasure codec st asker holder view).2 st tr ∧
      (fetchMeasure codec st asker holder view).1 =
        (fetchMeasure codec (nextOf crypto addr codec st tr) asker holder view).1 ∧
      (fetchMeasure codec st asker holder view).2 =
        (fetchMeasure codec (nextOf crypto addr codec st tr) asker holder view).2)
    := by
  set st' := nextOf crypto addr codec st tr with hst'
  set ans := codec.enc (.block view b cv.1) with hans_def
  set fm := fetchMsg codec asker view with hfm
  have hA : FetchActive st asker holder view :=
    ⟨hstab, ⟨a, ha, hmiss⟩, ⟨h, cv, b, hh, hcv, hb, hs⟩⟩
  have hans : answerMsg codec st holder view = ans := by
    simp only [answerMsg, honest_get! hh, hcv, Option.get!_some, hb, hans_def]
  have hM : fetchMeasure codec st asker holder view =
      match firstCopy st.sched.pendingm asker holder ans with
      | some e => ((1, 0), .messageF e)
      | none =>
        match firstCopy st.sched.pendingm holder asker fm with
        | some e => ((2, 0), .messageF e)
        | none => timerMeasure st asker (fireTime a view) := by
    unfold fetchMeasure
    rw [if_pos hA, hans, honest_get! ha]
  obtain ⟨hT, hS, hNew, hKeep, hD⟩ := step_sched crypto addr codec st tr
  have hold := hti.created
  have hpos : 1 ≤ (fetchMeasure codec st asker holder view).1.1 := by
    rw [hM]
    split
    · simp
    · split
      · simp
      · have := timerMeasure_fst st asker (fireTime a view); omega
  by_cases hA' : ¬ FetchActive st' asker holder view
  · right; left
    have : fetchMeasure codec st' asker holder view = ((0, 0), .stabilizeF) :=
      by unfold fetchMeasure; rw [if_neg hA']
    rw [this]
    simp only [Orders.NatNat, Orders.NatNatLess]
    omega
  rw [not_not] at hA'
  obtain ⟨-, ⟨a', ha', hmiss'⟩, ⟨h', cv', b', hh', hcv', hb', hs'⟩⟩ := hA'
  have hhold := next_at crypto addr codec st tr holder h hh
  have hcvh' : h'.certs.get? view = some cv := by
    by_cases hacc : ∃ ctx l, tr = .local_ holder ctx l ∧
        EnumeratedNetwork.TransitionOk st tr
    · obtain ⟨ctx, l, htr, hok⟩ := hacc
      rw [honest_unique hh' (hhold.1 ctx l htr hok).1]
      exact handleHelper_certs codec h _ view cv hcv
    · rw [honest_unique hh' (hhold.2 hacc)]
      exact hcv
  have hcveq : cv' = cv := by rw [hcvh'] at hcv'; cases hcv'; rfl
  subst cv'
  have hbeq : b' = b := by rw [hb] at hb'; cases hb'; rfl
  subst b'
  have hans' : answerMsg codec st' holder view = ans := by
    simp only [answerMsg, honest_get! hh', hcv', Option.get!_some, hb,
      hans_def]
  have hM' : fetchMeasure codec st' asker holder view =
      match firstCopy st'.sched.pendingm asker holder ans with
      | some e => ((1, 0), .messageF e)
      | none =>
        match firstCopy st'.sched.pendingm holder asker fm with
        | some e => ((2, 0), .messageF e)
        | none => timerMeasure st' asker (fireTime a' view) := by
    unfold fetchMeasure
    rw [if_pos ⟨hS hstab, ⟨a', ha', hmiss'⟩, ⟨h', cv, b, hh', hcv', hb, hs'⟩⟩,
      hans', honest_get! ha']
  have hti_h := hti.nodes holder h hh
  have hti_a := hti.nodes asker a ha
  have hlenA := honest_lt ha
  have hlenH := honest_lt hh
  rcases hf1 : firstCopy st.sched.pendingm asker holder ans with _ | e
  · rcases hf2 : firstCopy st.sched.pendingm holder asker fm with _ | e
    ·
      rcases hf1' : firstCopy st'.sched.pendingm asker holder ans with _ | e1
      swap
      · right; left
        rw [hM, hM', hf1, hf2, hf1']
        have := timerMeasure_fst st asker (fireTime a view)
        simp only [Orders.NatNat, Orders.NatNatLess]
        omega
      rcases hf2' : firstCopy st'.sched.pendingm holder asker fm with _ | e2
      swap
      · right; left
        rw [hM, hM', hf1, hf2, hf1', hf2']
        have := timerMeasure_fst st asker (fireTime a view)
        simp only [Orders.NatNat, Orders.NatNatLess]
        omega
      rw [hM, hM', hf1, hf2, hf1', hf2']
      dsimp only
      have hasker := next_at crypto addr codec st tr asker a ha
      have key : fireTime a' view = fireTime a view ∧
          ∀ ctx lt, tr = .local_ asker ctx (.timeout lt) →
            lt ≤ st.sched.time → lt < fireTime a view := by
        by_cases hacc : ∃ ctx l, tr = .local_ asker ctx l ∧
            EnumeratedNetwork.TransitionOk st tr
        · obtain ⟨ctx, l, htr, hok⟩ := hacc
          obtain ⟨ha'', hsched⟩ := hasker.1 ctx l htr hok
          have ha'eq := honest_unique ha' ha''
          set rt := stepRt crypto st tr asker ctx with hrt
          obtain ⟨hrctx, hrevt, hrenv⟩ := stepRt_ctx_evt crypto st tr asker ctx
          have hpar := handleHelper_params codec a rt
          cases l with
          | timeout lt =>
            have hevt : rt.evt = .timeout lt := by
              rw [hrevt, htr]; rfl
            have hne : ChainStateImplementation.empty a.params a = false := by
              cases hem : ChainStateImplementation.empty a.params a
              · rfl
              · have := (empty_iff a).1 hem
                rw [missing_interpret, this] at hmiss
                simp [AbstractChainState.missing, AbstractChainState.initNode]
                  at hmiss
            have hH := handleHelper_timeout codec a rt lt hevt hne
            set T := if lt > a.time then lt else a.time with hTdef
            have hH' : ChainStateImplementation.handleHelper codec a rt =
                ChainStateImplementation.sendCommit codec
                  (ChainStateImplementation.sendFetch codec
                    (ChainStateImplementation.retarget
                      (preNode a rt.ctx T a.frontier)) rt.sys rt.env T).1
                  rt.sys
                  (ChainStateImplementation.sendFetch codec
                    (ChainStateImplementation.retarget
                      (preNode a rt.ctx T a.frontier)) rt.sys rt.env T).2
                  T := by
              rw [hH]
            set pre := ChainStateImplementation.retarget
              (preNode a rt.ctx T a.frontier) with hpre
            have hpp : pre.params = a.params :=
              (retargetT_params _).trans (preNode_params _ _ _ _)
            have hpf : pre.fetching = a.fetching :=
              (retargetT_fetching _).trans (applyContext_fetching a rt.ctx)
            rcases sendFetch_cases codec pre rt.sys rt.env T with
              ⟨hn1, hnd⟩ | ⟨v, hmv, hn1, hbuf⟩
            ·
              rw [hH', sendCommit_fst_eq, hn1] at ha'eq
              rw [ha'eq]
              have hmpre :
                  ChainStateImplementation.missing pre = some view := by
                rw [← hmiss', ha'eq]; rfl
              rcases hnd with hnd | ⟨v, t', hv, hf, hlt⟩
              · rw [hnd] at hmpre; cases hmpre
              · rw [hmpre] at hv; cases hv
                have hfa : a.fetching = some (view, t') := hpf ▸ hf
                refine ⟨by simp only [fireTime, hpf, hpp],
                  fun ctx' lt' htr' _ => ?_⟩
                rw [htr] at htr'
                cases htr'
                simp only [fireTime, hfa, ↓reduceIte]
                rw [hpp] at hlt
                have : lt ≤ T := by rw [hTdef]; split_ifs <;> csomega
                csomega
            ·
              exfalso
              rw [hH'] at ha'eq
              have hmv' : v = view := by
                have hm2 :
                    ChainStateImplementation.missing pre = some view := by
                  rw [← hmiss', ha'eq, sendCommit_fst_eq, hn1]; rfl
                rw [hmv] at hm2; cases hm2; rfl
              subst hmv'
              have htx := stepRt_transmit crypto addr st tr asker ctx
                (by rw [honest_get! ha]; exact hti_a.2.2)
                (by rw [honest_get! ha]; exact hti_a.1)
              rw [honest_get! ha] at htx
              have hsub := sendCommit_sub codec
                (ChainStateImplementation.sendFetch codec pre rt.sys rt.env T).1
                rt.sys
                (ChainStateImplementation.sendFetch codec pre rt.sys rt.env T).2
                T _ (by rw [hrt]; exact htx)
              rw [hrt] at hbuf
              rw [htx, hrenv, hpp] at hbuf
              have hmem := (transmitAll_mem' a.params.dir ∅
                (codec.enc (.fetch a.params.id v)) [] a.params.size).2 holder
                (by rw [hti_a.1]; exact hlenH) (by
                  have := hti_a.1; simp only [ChainStateAPI.Parameters.size]
                    at this; rw [this]; exact hlenH)
              rw [← hbuf] at hmem
              replace hmem := hsub hmem
              have hland := schedTransmit_lands crypto addr
                (EnumeratedNetwork.schedHandle st.sched tr) _ asker
                a.params.dir hti_a.2.2.symm holder (by
                  have := hti_a.1; simp only [ChainStateAPI.Parameters.size]
                    at this; rw [this]; exact hlenH) _ _ hmem
                (by rw [(schedHandle_time _ _).2]; exact hstab)
              rw [hH', hrenv] at hsched
              rw [hrenv] at hland
              rw [← hsched, (schedHandle_time _ _).1, hti_a.2.1] at hland
              exact firstCopy_none hf2' st.sched.time hland
          | message created src msg presigs =>
            have hf := handleHelper_fetching codec a rt (by
              intro t ht; rw [hrevt, htr] at ht; cases ht)
            rw [ha'eq]
            refine ⟨by simp only [fireTime]; rw [hf, hpar], ?_⟩
            intro ctx' lt' htr'; rw [htr] at htr'; cases htr'
          | interrupt =>
            have hf := handleHelper_fetching codec a rt (by
              intro t ht; rw [hrevt, htr] at ht; cases ht)
            rw [ha'eq]
            refine ⟨by simp only [fireTime]; rw [hf, hpar], ?_⟩
            intro ctx' lt' htr'; rw [htr] at htr'; cases htr'
        · rw [honest_unique ha' (hasker.2 hacc)]
          refine ⟨rfl, fun ctx lt htr hlt => ?_⟩
          exact absurd ⟨ctx, .timeout lt, htr, by
            rw [htr]; exact transitionOk_local st asker a ha ctx _
              (fun t ht => by cases ht; exact hlt)⟩ hacc
      rw [key.1]
      rcases timer_step st st' tr asker (fireTime a view) hlenA hT
          (hD asker) key.2 with hlt | ⟨hnf, he1, he2⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr ⟨hnf, he1, he2⟩)
    ·
      obtain ⟨hep, hec, -⟩ := firstCopy_some hf2
      rcases hf1' : firstCopy st'.sched.pendingm asker holder ans with _ | e1
      swap
      · right; left
        rw [hM, hM', hf1, hf2, hf1']
        simp only [Orders.NatNat, Orders.NatNatLess]
        omega
      by_cases hfair : SimpleNetwork.Fair (.messageF e) st tr
      ·
        exfalso
        obtain ⟨ctx, created, src, presigs, htr⟩ :=
          fair_messageF st tr e hep hfair
        rw [hec] at htr
        simp only [copyAt] at htr
        have hok := transitionOk_local st holder h hh ctx
          (.message created src fm presigs) (fun t ht => by cases ht)
        rw [← htr] at hok
        obtain ⟨hh'', hsched⟩ := hhold.1 ctx _ htr hok
        set rt := stepRt crypto st tr holder ctx with hrt
        obtain ⟨hrctx, hrevt, hrenv⟩ := stepRt_ctx_evt crypto st tr holder ctx
        have hevt : rt.evt = .message fm
            (EnumeratedNetwork.signMessages crypto presigs src) := by
          rw [hrevt, htr]; rfl
        have hdec : codec.dec fm = some (.fetch asker view) :=
          dec_enc codec hcodec _
        obtain ⟨T, F, hH⟩ := handleHelper_message_own codec h rt fm _ hevt
          (by rw [hdec]; rfl)
        have hnode := applyMessage_fetch_node codec (preNode h rt.ctx T F) rt
          fm _ hevt asker view hdec
        have hh'eq := honest_unique hh' hh''
        rw [hH, hnode] at hh'eq
        have hcv0 : (preNode h rt.ctx T F).certs.get? view = some cv :=
          applyContext_certs h rt.ctx view cv hcv
        have hs0 : (preNode h rt.ctx T F).store.get? view = some b := by
          rw [hh'eq] at hs'
          simpa only [retargetT_store] using hs'
        have hpp : (preNode h rt.ctx T F).params = h.params :=
          preNode_params _ _ _ _
        have hbuf := applyMessage_fetch codec (preNode h rt.ctx T F) rt fm _
          hevt asker view hdec (by rw [hpp, hti_h.1]; exact hlenA) b cv
          hs0 hcv0
        have htx := stepRt_transmit crypto addr st tr holder ctx
          (by rw [honest_get! hh]; exact hti_h.2.2)
          (by rw [honest_get! hh]; exact hti_h.1)
        rw [honest_get! hh] at htx
        have hsz : asker < h.params.dir.size := by
          have := hti_h.1; simp only [ChainStateAPI.Parameters.size] at this
          rw [this]; exact hlenA
        have hmem : (⟨h.params.dir.address! asker, ans, []⟩ :
            EnumeratedNetwork.Transmission) ∈
            (ChainStateImplementation.handleHelper codec h rt).2 := by
          rw [← hrt] at htx
          rw [hH, hbuf, htx, hrenv, EnumeratedNetwork.nodeTransmit_of_lt hsz]
          simp [EnumeratedNetwork.transmit, hans_def]
        have hland := schedTransmit_lands crypto addr
          (EnumeratedNetwork.schedHandle st.sched tr) _ holder
          h.params.dir hti_h.2.2.symm asker hsz _ _ hmem
          (by rw [(schedHandle_time _ _).2]; exact hstab)
        rw [← hsched, (schedHandle_time _ _).1] at hland
        exact firstCopy_none hf1' st.sched.time hland
      ·
        have he' := hKeep e hep hfair
        have hf2' := firstCopy_stays hf2 he' hNew hold
        right; right
        rw [hM, hM', hf1, hf2, hf1', hf2']
        exact ⟨hfair, rfl, rfl⟩
  ·
    obtain ⟨hep, hec, -⟩ := firstCopy_some hf1
    by_cases hfair : SimpleNetwork.Fair (.messageF e) st tr
    ·
      left
      obtain ⟨ctx, created, src, presigs, htr⟩ :=
        fair_messageF st tr e hep hfair
      rw [hec] at htr
      simp only [copyAt] at htr
      obtain ⟨val, hval, hbv⟩ := hchk ctx _ htr
      have hview := hti.certs holder h hh view cv hcv
      subst htr
      refine ⟨rfl, (cv.1, val), ?_, hview⟩
      simp only [AbstractChainState.acceptBlock,
        EnumeratedNetwork.transitionEvent, pcallOf, hans_def,
        dec_enc codec hcodec, hview, ↓reduceIte, hval, hbv]
    ·
      have he' := hKeep e hep hfair
      have hf1' := firstCopy_stays hf1 he' hNew hold
      right; right
      rw [hM, hM', hf1, hf1']
      exact ⟨hfair, rfl, rfl⟩

theorem honest_interpret
    {codec : Codec.Bytes ChainStateImplementation.Message}
    {cparams : List (Option ChainStateAPI.Parameters)}
    {st : ChainNetwork.State} {i : NodeID} {x : AbstractChainState.Node}
    (h : HonestNode (ProofBuilder.interpretNodes interpretNodeAt codec cparams
      st) i x) :
    ∃ n, HonestNode st.nodes i n ∧ x = interpretNode n := by
  simp only [HonestNode, ProofBuilder.interpretNodes, Dafny.Seq.gen,
    List.getElem?_ofFn] at h ⊢
  by_cases hi : i < st.nodes.length
  · rw [dif_pos hi, Option.some.injEq] at h
    have hg : st.nodes[i]? = some st.nodes[i] := List.getElem?_eq_getElem hi
    rcases hn : st.nodes[i] with _ | n
    · simp only [Fin.getElem_fin, hn] at h; cases h
    · simp only [Fin.getElem_fin, hn, Option.some.injEq] at h
      exact ⟨n, by rw [hg, hn], h.symm⟩
  · simp [hi] at h

def LearnTaskOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters)) : Prop :=
  ∀ (learner holder : NodeID) st tr,
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams Orders.NatNat
      interpretExtra interpretNodeAt (fun _ => interpretTransition crypto addr) measure_
      (Invar crypto addr) (ProofBuilder.networkProgram ChainStateImplementation.leaf)
      ((AbstractChainState.spec (Private := Private)
        (Message := ChainStateImplementation.Message) (Nonce := Nonce)).Fair
        crypto codec pcallOf)
      (ProofBuilder.ContextStepAt (S := AbstractChainState.sig
        (Codec.Bytes ChainStateImplementation.Message →
          AbstractChainState.PrivateCall) Private
        ChainStateImplementation.Message) none crypto codec pcallOf)
      (.learnF learner holder) st tr

theorem reachable_task {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (hcodec : Codec.Invertible codec)
    (hlearn : LearnTaskOk crypto addr codec cparams) :
    ProofBuilder.ReducedConditionsTask crypto addr codec cparams Orders.NatNat
      interpretExtra interpretNodeAt (fun _ => interpretTransition crypto addr) measure_
      (Invar crypto addr) (ProofBuilder.networkProgram ChainStateImplementation.leaf)
      ((AbstractChainState.spec (Private := Private)
        (Message := ChainStateImplementation.Message) (Nonce := Nonce)).Fair
        crypto codec pcallOf)
      (ProofBuilder.ContextStepAt (S := AbstractChainState.sig
        (Codec.Bytes ChainStateImplementation.Message →
          AbstractChainState.PrivateCall) Private
        ChainStateImplementation.Message) none crypto codec pcallOf) := by
  intro atask st tr
  cases atask
  case learnF learner holder => exact hlearn learner holder st tr
  rename_i asker holder view
  rintro ⟨hinv, -⟩
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNodeAt st with hast
  by_cases hfe : AbstractChainState.FetchEnabled ast
    { base := NetworkAbstraction.filterTransition st tr,
      abs := interpretTransition crypto addr codec cparams st tr } asker holder view
  swap
  · left
    intro h
    exact absurd h hfe
  obtain ⟨an, hn, b, cv, hA, hH, hmiss, hs, hcv, hb, hctx, hstab⟩ := hfe
  obtain ⟨a, ha, rfl⟩ := honest_interpret hA
  obtain ⟨h, hh, rfl⟩ := honest_interpret hH
  rw [← missing_interpret] at hmiss
  have hchk : ∀ ctx l, tr = .local_ asker ctx l →
      ∃ val, ctx.checkCertificate cv.1 () = some val ∧
        HotStuffBlock.blockOfValue val = some b := by
    intro ctx l htr
    subst htr
    simp only [NetworkAbstraction.filterTransition, reduceCtorEq, and_false,
      ↓reduceIte] at hctx
    exact hctx trivial
  rcases fetch_step crypto addr codec hcodec st tr (taskInvar_of hinv) asker
      holder view a h cv b hstab ha hmiss hh hcv hb hs hchk with
    hX | hlt | ⟨hnf, he1, he2⟩
  · left
    intro _
    rcases tr with g | ⟨d, ctx, l⟩
    · exact hX.elim
    · simp only [NetworkAbstraction.filterTransition, reduceCtorEq, and_false,
        ↓reduceIte]
      cases l with
      | message => exact hX
      | _ => exact hX.elim
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr ⟨hnf, he1, he2⟩)

end ChainStateRemoveNetwork
