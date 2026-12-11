import Lib4H.ChainState.Spec

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChainState

variable {Private Nonce : Type}

def QCLe (a b : Option QC) : Prop :=
  ∀ x, a = some x → ∃ y, b = some y ∧ x.1.view ≤ y.1.view

theorem QCLe.refl (a : Option QC) : QCLe a a := by
  intro x hx
  exact ⟨x, hx, Nat.le_refl _⟩

theorem QCLe.trans {a b c : Option QC} (h1 : QCLe a b) (h2 : QCLe b c) :
    QCLe a c := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h1 x hx
  obtain ⟨z, hz, hyz⟩ := h2 y hy
  exact ⟨z, hz, Nat.le_trans hxy hyz⟩

def LockBelowPrepare (node : Node) : Prop :=
  QCLe node.lockedQC node.prepareQC

def raise (old : Option QC) (cv : QC) : Option QC :=
  match old with
  | none => some cv
  | some (p, _) => if cv.1.view > p.view then some cv else old

theorem raise_spec (old : Option QC) (cv : QC) :
    (raise old cv = old ∨ raise old cv = some cv) ∧
    QCLe old (raise old cv) ∧ QCLe (some cv) (raise old cv) := by
  rcases old with _ | ⟨p, pv⟩
  · refine ⟨Or.inr rfl, ?_, QCLe.refl _⟩
    intro x hx; cases hx
  · by_cases hv : cv.1.view > p.view
    · have e : raise (some (p, pv)) cv = some cv := by
        simp [raise, hv]
      rw [e]
      refine ⟨Or.inr rfl, ?_, QCLe.refl _⟩
      intro x hx
      cases hx
      exact ⟨cv, rfl, Nat.le_of_lt hv⟩
    · have e : raise (some (p, pv)) cv = some (p, pv) := by
        simp [raise, hv]
      rw [e]
      refine ⟨Or.inl rfl, QCLe.refl _, ?_⟩
      intro x hx
      cases hx
      exact ⟨(p, pv), rfl, Nat.le_of_not_gt hv⟩

theorem learnQC_eq (n : Node) (cv : QC) : learnQC n cv =
    match HotStuffBlock.blockOfValue cv.2 with
    | none => { n with prepareQC := raise n.prepareQC cv }
    | some b =>
      { n with prepareQC := raise n.prepareQC cv,
               store := n.store.insert cv.1.view b,
               certs := if n.certs.contains cv.1.view then n.certs
                        else n.certs.insert cv.1.view cv } := rfl

theorem learnLock_eq (n : Node) (cv : QC) :
    learnLock n cv = { n with lockedQC := raise n.lockedQC cv } := by
  obtain ⟨t, c, e, ce, pq, lq, s, cs, cq, f, fe⟩ := n
  rcases lq with _ | ⟨l, lv⟩
  · rfl
  · unfold learnLock raise
    dsimp only
    split_ifs <;> rfl

theorem learnCommit_eq (n : Node) (cv : QC) :
    learnCommit n cv = { n with commitQC := raise n.commitQC cv } := by
  obtain ⟨t, c, e, ce, pq, lq, s, cs, cq, f, fe⟩ := n
  rcases cq with _ | ⟨l, lv⟩
  · rfl
  · unfold learnCommit raise
    dsimp only
    split_ifs <;> rfl

theorem learnQC_get (n : Node) (cv : QC) (v : View) :
    (learnQC n cv).store.get? v =
      (match HotStuffBlock.blockOfValue cv.2 with
       | some b => if v = cv.1.view then some b else n.store.get? v
       | none => n.store.get? v) ∧
    (learnQC n cv).certs.get? v =
      (match HotStuffBlock.blockOfValue cv.2 with
       | some _ =>
         if v = cv.1.view ∧ n.certs.get? v = none then some cv
         else n.certs.get? v
       | none => n.certs.get? v) := by
  rw [learnQC_eq]
  cases hb : HotStuffBlock.blockOfValue cv.2 with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    by_cases hv : v = cv.1.view
    · subst hv
      refine ⟨by simp, ?_⟩
      by_cases hc : n.certs.get? cv.1.view = none
      · have : n.certs.contains cv.1.view = false := by
          simp [Dafny.Map.contains, hc]
        simp [this, hc]
      · have : n.certs.contains cv.1.view = true := by
          simpa [Dafny.Map.contains, Option.isSome_iff_ne_none] using hc
        simp [this, hc]
    · refine ⟨by simp [hv, Dafny.Map.get?_insert_of_ne _ _ _ _ hv], ?_⟩
      by_cases hc : n.certs.contains cv.1.view
      · simp [hc, hv]
      · simp [hc, hv, Dafny.Map.get?_insert_of_ne _ _ _ _ hv]

structure Coherent (n : Node) : Prop where
  certs : ∀ v cv, n.certs.get? v = some cv →
    cv.1.view = v ∧ (HotStuffBlock.blockOfValue cv.2).isSome
  domain : ∀ v, (n.store.get? v).isSome = (n.certs.get? v).isSome
  lock : LockBelowPrepare n

def DecidedOk (P PL PC : QC → Prop) (n : Node) : Prop :=
  (∀ cv, n.target = some cv → P cv ∧ PL cv ∧ PC cv) ∧
  (∀ cv, n.decidedQC = some cv → P cv ∧ PL cv ∧ PC cv) ∧
  QCLe n.decidedQC n.target ∧ QCLe n.target n.commitQC

theorem DecidedOk.keep {P PL PC : QC → Prop} {n m : Node}
    (h : DecidedOk P PL PC n) (ht : m.target = n.target)
    (hd : m.decidedQC = n.decidedQC) (hc : QCLe n.commitQC m.commitQC) :
    DecidedOk P PL PC m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht]; exact h1
  · rw [hd]; exact h2
  · rw [ht, hd]; exact h3
  · rw [ht]; exact h4.trans hc

structure Learned (P PL PC : QC → Prop) (n : Node) : Prop where
  prepareQC : ∀ cv, n.prepareQC = some cv → P cv
  lockedQC : ∀ cv, n.lockedQC = some cv → P cv ∧ PL cv
  commitQC : ∀ cv, n.commitQC = some cv → P cv ∧ PL cv ∧ PC cv
  certs : ∀ v cv, n.certs.get? v = some cv → P cv
  store : ∀ v b, n.store.get? v = some b →
    ∃ cv, P cv ∧ cv.1.view = v ∧ HotStuffBlock.blockOfValue cv.2 = some b
  decided : DecidedOk P PL PC n

structure ContextLearns (P PL PC : QC → Prop) (ctx : ChainStateAPI.Context) :
    Prop where
  proposalQC : ∀ cv, ctx.proposalQC () = some cv → P cv
  prepared : ∀ c, ctx.prepared () = some c → P c.2
  precommitted : ∀ c, ctx.precommitted () = some c → P c.2 ∧ PL c.2
  committed : ∀ c, ctx.committed () = some c → P c.2 ∧ PL c.2 ∧ PC c.2
  enteredQC : ∀ cv, ctx.enteredQC () = some cv → P cv
  checked : ∀ c val, ctx.checkCertificate c () = some val → P (c, val)
  commitChecked : C4 (fun cv => P cv ∧ PL cv ∧ PC cv) ctx

def Inv (P PL PC : QC → Prop) (n : Node) : Prop :=
  Coherent n ∧ Learned P PL PC n

theorem inv_initNode (P PL PC : QC → Prop) : Inv P PL PC initNode := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [initNode, Dafny.Map.empty, LockBelowPrepare, QCLe, DecidedOk]

structure Grows (n n' : Node) : Prop where
  curView : n.curView ≤ n'.curView
  frontier : n.frontier ≤ n'.frontier
  prepareQC : QCLe n.prepareQC n'.prepareQC
  lockedQC : QCLe n.lockedQC n'.lockedQC
  commitQC : QCLe n.commitQC n'.commitQC
  certs : ∀ v cv, n.certs.get? v = some cv → n'.certs.get? v = some cv
  stored : ∀ v, (n.store.get? v).isSome → (n'.store.get? v).isSome

theorem Grows.refl (n : Node) : Grows n n :=
  ⟨Nat.le_refl _, Nat.le_refl _, QCLe.refl _, QCLe.refl _, QCLe.refl _,
    fun _ _ h => h, fun _ h => h⟩

theorem Grows.trans {a b c : Node} (h1 : Grows a b) (h2 : Grows b c) :
    Grows a c :=
  ⟨Nat.le_trans h1.curView h2.curView, Nat.le_trans h1.frontier h2.frontier,
    h1.prepareQC.trans h2.prepareQC, h1.lockedQC.trans h2.lockedQC,
    h1.commitQC.trans h2.commitQC,
    fun v cv h => h2.certs v cv (h1.certs v cv h),
    fun v h => h2.stored v (h1.stored v h)⟩

theorem learnQC_inv {P PL PC : QC → Prop} {n : Node} {cv : QC}
    (hn : Inv P PL PC n) (hp : P cv) : Inv P PL PC (learnQC n cv) ∧
      Grows n (learnQC n cv) := by
  obtain ⟨⟨hcerts, hdom, hlock⟩, hlr⟩ := hn
  obtain ⟨hpq, hle1, hle2⟩ := raise_spec n.prepareQC cv
  have hp' : (learnQC n cv).prepareQC = raise n.prepareQC cv := by
    rw [learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  have hother : (learnQC n cv).lockedQC = n.lockedQC ∧
      (learnQC n cv).commitQC = n.commitQC ∧
      (learnQC n cv).curView = n.curView ∧
      (learnQC n cv).frontier = n.frontier ∧
      (learnQC n cv).target = n.target ∧
      (learnQC n cv).decidedQC = n.decidedQC := by
    rw [learnQC_eq]
    cases HotStuffBlock.blockOfValue cv.2 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hl, hcm, hcv, hfr, htg, hdq⟩ := hother
  rw [← hp'] at hpq hle1 hle2
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_,
    hlr.decided.keep htg hdq (by rw [hcm]; exact QCLe.refl _)⟩⟩,
    ⟨by rw [hcv], by rw [hfr], hle1, by rw [hl]; exact QCLe.refl _,
      by rw [hcm]; exact QCLe.refl _, ?_, ?_⟩⟩
  · intro v x hx
    rw [(learnQC_get n cv v).2] at hx
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => rw [hb] at hx; exact hcerts v x hx
    | some b =>
      rw [hb] at hx
      dsimp only at hx
      split_ifs at hx with hc
      · cases hx; exact ⟨hc.1.symm, by simp [hb]⟩
      · exact hcerts v x hx
  · intro v
    obtain ⟨hs, hc⟩ := learnQC_get n cv v
    rw [hs, hc]
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => exact hdom v
    | some b =>
      dsimp only
      by_cases hv : v = cv.1.view
      · subst hv
        cases n.certs.get? cv.1.view <;> simp
      · simp [hv]; exact hdom v
  · unfold LockBelowPrepare
    rw [hl]
    exact hlock.trans hle1
  · intro x hx
    rcases hpq with h | h
    · exact hlr.prepareQC x (h ▸ hx)
    · rw [h] at hx; cases hx; exact hp
  · intro x hx; exact hlr.lockedQC x (hl ▸ hx)
  · intro x hx; exact hlr.commitQC x (hcm ▸ hx)
  · intro v x hx
    rw [(learnQC_get n cv v).2] at hx
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => rw [hb] at hx; exact hlr.certs v x hx
    | some b =>
      rw [hb] at hx
      dsimp only at hx
      split_ifs at hx
      · cases hx; exact hp
      · exact hlr.certs v x hx
  · intro v b hb'
    rw [(learnQC_get n cv v).1] at hb'
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => rw [hb] at hb'; exact hlr.store v b hb'
    | some b0 =>
      rw [hb] at hb'
      dsimp only at hb'
      split_ifs at hb' with hv
      · cases hb'; exact ⟨cv, hp, hv.symm, hb⟩
      · exact hlr.store v b hb'
  · intro v x hx
    rw [(learnQC_get n cv v).2]
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => exact hx
    | some b =>
      dsimp only
      simp [hx]
  · intro v h
    rw [(learnQC_get n cv v).1]
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => exact h
    | some b =>
      dsimp only
      split_ifs
      · rfl
      · exact h

theorem learnLock_inv {P PL PC : QC → Prop} {n : Node} {cv : QC}
    (hn : Inv P PL PC n) (hp : P cv) (hl : PL cv)
    (hle : QCLe (some cv) n.prepareQC) :
    Inv P PL PC (learnLock n cv) ∧ Grows n (learnLock n cv) := by
  rw [learnLock_eq]
  obtain ⟨hlk, hle1, _⟩ := raise_spec n.lockedQC cv
  obtain ⟨⟨hcerts, hdom, hlock⟩, hlr⟩ := hn
  refine ⟨⟨⟨hcerts, hdom, ?_⟩, ⟨hlr.prepareQC, ?_, hlr.commitQC, hlr.certs,
    hlr.store, hlr.decided⟩⟩, ⟨Nat.le_refl _, Nat.le_refl _, QCLe.refl _, hle1,
    QCLe.refl _, fun _ _ h => h, fun _ h => h⟩⟩
  · unfold LockBelowPrepare
    dsimp only
    rcases hlk with h | h
    · rw [h]; exact hlock
    · rw [h]; exact hle
  · intro x hx
    dsimp only at hx
    rcases hlk with h | h
    · exact hlr.lockedQC x (h ▸ hx)
    · rw [h] at hx; cases hx; exact ⟨hp, hl⟩

theorem learnCommit_inv {P PL PC : QC → Prop} {n : Node} {cv : QC}
    (hn : Inv P PL PC n) (hp : P cv) (hl : PL cv) (hc : PC cv) :
    Inv P PL PC (learnCommit n cv) ∧ Grows n (learnCommit n cv) := by
  rw [learnCommit_eq]
  obtain ⟨hcm, hle1, _⟩ := raise_spec n.commitQC cv
  obtain ⟨⟨hcerts, hdom, hlock⟩, hlr⟩ := hn
  refine ⟨⟨⟨hcerts, hdom, hlock⟩, ⟨hlr.prepareQC, hlr.lockedQC, ?_,
    hlr.certs, hlr.store, hlr.decided.keep rfl rfl hle1⟩⟩,
    ⟨Nat.le_refl _, Nat.le_refl _, QCLe.refl _,
    QCLe.refl _, hle1, fun _ _ h => h, fun _ h => h⟩⟩
  intro x hx
  dsimp only at hx
  rcases hcm with h | h
  · exact hlr.commitQC x (h ▸ hx)
  · rw [h] at hx; cases hx; exact ⟨hp, hl, hc⟩

theorem enter_spec (n : Node) (wp : View × ViewProof) :
    ((enter n wp).curView = n.curView ∧ (enter n wp).entry = n.entry) ∨
      ((enter n wp).curView = wp.1 ∧ (enter n wp).entry = wp.2 ∧
        n.curView < wp.1) := by
  unfold enter
  split_ifs with hw
  · exact Or.inr ⟨rfl, rfl, hw⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem enter_inv {P PL PC : QC → Prop} {n : Node} {wp : View × ViewProof}
    (hn : Inv P PL PC n) :
    Inv P PL PC (enter n wp) ∧ Grows n (enter n wp) := by
  have hcv : n.curView ≤ (enter n wp).curView := by
    rcases enter_spec n wp with h | h
    · rw [h.1]
    · rw [h.1]; exact Nat.le_of_lt h.2.2
  unfold enter at hcv ⊢
  split_ifs with hw
  · simp only [hw, ↓reduceIte] at hcv
    obtain ⟨⟨hcerts, hdom, hlock⟩, hlr⟩ := hn
    exact ⟨⟨⟨hcerts, hdom, hlock⟩, ⟨hlr.prepareQC, hlr.lockedQC,
      hlr.commitQC, hlr.certs, hlr.store, hlr.decided⟩⟩, ⟨hcv, Nat.le_refl _,
      QCLe.refl _, QCLe.refl _, QCLe.refl _, fun _ _ h => h, fun _ h => h⟩⟩
  · exact ⟨hn, Grows.refl _⟩

theorem applyCommitted_inv {P PL PC : QC → Prop} {n : Node}
    {c : View × QC} (hn : Inv P PL PC n) (hc : P c.2 ∧ PL c.2 ∧ PC c.2) :
    Inv P PL PC (applyCommitted n c) ∧ Grows n (applyCommitted n c) := by
  unfold applyCommitted
  have hle : QCLe (some c.2) (learnQC n c.2).prepareQC := by
    have hp' : (learnQC n c.2).prepareQC = raise n.prepareQC c.2 := by
      rw [learnQC_eq]; cases HotStuffBlock.blockOfValue c.2.2 <;> rfl
    rw [hp']; exact (raise_spec _ _).2.2
  obtain ⟨h1, g1⟩ := learnQC_inv (cv := c.2) hn hc.1
  obtain ⟨h2, g2⟩ := learnLock_inv h1 hc.1 hc.2.1 hle
  obtain ⟨h3, g3⟩ := learnCommit_inv h2 hc.1 hc.2.1 hc.2.2
  exact ⟨h3, g1.trans (g2.trans g3)⟩

theorem applyLearned_inv {P PL PC : QC → Prop} {n : Node}
    {c : View × QC} (hn : Inv P PL PC n) (hc : P c.2 ∧ PL c.2 ∧ PC c.2) :
    Inv P PL PC (applyLearned n c) ∧ Grows n (applyLearned n c) := by
  unfold applyLearned
  obtain ⟨h1, g1⟩ := learnQC_inv (cv := c.2) hn hc.1
  obtain ⟨h3, g3⟩ := learnCommit_inv h1 hc.1 hc.2.1 hc.2.2
  exact ⟨h3, g1.trans g3⟩

theorem applyPrecommitted_inv {P PL PC : QC → Prop} {n : Node}
    {c : View × QC} (hn : Inv P PL PC n) (hc : P c.2 ∧ PL c.2) :
    Inv P PL PC (applyPrecommitted n c) ∧
      Grows n (applyPrecommitted n c) := by
  unfold applyPrecommitted
  have hle : QCLe (some c.2) (learnQC n c.2).prepareQC := by
    have hp' : (learnQC n c.2).prepareQC = raise n.prepareQC c.2 := by
      rw [learnQC_eq]; cases HotStuffBlock.blockOfValue c.2.2 <;> rfl
    rw [hp']; exact (raise_spec _ _).2.2
  obtain ⟨h1, g1⟩ := learnQC_inv (cv := c.2) hn hc.1
  obtain ⟨h2, g2⟩ := learnLock_inv h1 hc.1 hc.2 hle
  exact ⟨h2, g1.trans g2⟩

theorem applyOpt_inv {α : Type} {P PL PC : QC → Prop} {f : Node → α → Node}
    {n : Node} {a : Option α} (Q : α → Prop)
    (hf : ∀ m x, Inv P PL PC m → Q x →
      Inv P PL PC (f m x) ∧ Grows m (f m x))
    (hn : Inv P PL PC n) (ha : ∀ x, a = some x → Q x) :
    Inv P PL PC (applyOpt f n a) ∧ Grows n (applyOpt f n a) := by
  cases a with
  | none => exact ⟨hn, Grows.refl _⟩
  | some x => exact hf n x hn (ha x rfl)

theorem applyContext_inv {P PL PC : QC → Prop} {n : Node}
    {ctx : ChainStateAPI.Context} (hn : Inv P PL PC n)
    (hctx : ContextLearns P PL PC ctx) :
    Inv P PL PC (applyContext n ctx) ∧ Grows n (applyContext n ctx) := by
  unfold applyContext
  obtain ⟨h1, g1⟩ := applyOpt_inv (f := learnQC) P
    (fun _ _ hm hx => learnQC_inv hm hx) hn hctx.proposalQC
  obtain ⟨h2, g2⟩ := applyOpt_inv (f := applyPrepared) (fun c => P c.2)
    (fun _ _ hm hx => learnQC_inv hm hx) h1 hctx.prepared
  obtain ⟨h3, g3⟩ := applyOpt_inv (f := applyPrecommitted)
    (fun c => P c.2 ∧ PL c.2)
    (fun _ _ hm hx => applyPrecommitted_inv hm hx) h2 hctx.precommitted
  obtain ⟨h4, g4⟩ := applyOpt_inv (f := applyCommitted)
    (fun c => P c.2 ∧ PL c.2 ∧ PC c.2)
    (fun _ _ hm hx => applyCommitted_inv hm hx) h3 hctx.committed
  obtain ⟨h5, g5⟩ := applyOpt_inv (f := learnQC) P
    (fun _ _ hm hx => learnQC_inv hm hx) h4 hctx.enteredQC
  obtain ⟨h6, g6⟩ := applyOpt_inv (f := enter) (fun _ => True)
    (fun _ _ hm _ => enter_inv hm) h5 (fun _ _ => trivial)
  exact ⟨h6, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6))))⟩

theorem clerical_inv {P PL PC : QC → Prop} {n : Node} (t : Time) (f : Nat)
    (fe : Option (View × Time)) (hn : Inv P PL PC n) (hf : n.frontier ≤ f) :
    Inv P PL PC { n with time := t, frontier := f, fetching := fe } ∧
      Grows n { n with time := t, frontier := f, fetching := fe } := by
  obtain ⟨⟨hcerts, hdom, hlock⟩, hlr⟩ := hn
  exact ⟨⟨⟨hcerts, hdom, hlock⟩, ⟨hlr.prepareQC, hlr.lockedQC, hlr.commitQC,
    hlr.certs, hlr.store, hlr.decided⟩⟩, ⟨Nat.le_refl _, hf, QCLe.refl _, QCLe.refl _,
    QCLe.refl _, fun _ _ h => h, fun _ h => h⟩⟩

theorem sameCore_inv {P PL PC : QC → Prop} {n m : Node} (hn : Inv P PL PC n)
    (hcv : m.curView = n.curView) (hf : n.frontier ≤ m.frontier)
    (hp : m.prepareQC = n.prepareQC) (hl : m.lockedQC = n.lockedQC)
    (hc : m.commitQC = n.commitQC) (hce : m.certs = n.certs)
    (hs : m.store = n.store) (ht : m.target = n.target)
    (hd : m.decidedQC = n.decidedQC) : Inv P PL PC m ∧ Grows n m := by
  obtain ⟨⟨hcerts, hdom, hlock⟩, hlr⟩ := hn
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_,
    hlr.decided.keep ht hd (by rw [hc]; exact QCLe.refl _)⟩⟩,
    ⟨?_, hf, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hce]; exact hcerts
  · rw [hce, hs]; exact hdom
  · unfold LockBelowPrepare at *; rw [hp, hl]; exact hlock
  · rw [hp]; exact hlr.prepareQC
  · rw [hl]; exact hlr.lockedQC
  · rw [hc]; exact hlr.commitQC
  · rw [hce]; exact hlr.certs
  · rw [hs]; exact hlr.store
  · exact Nat.le_of_eq hcv.symm
  · rw [hp]; exact QCLe.refl _
  · rw [hl]; exact QCLe.refl _
  · rw [hc]; exact QCLe.refl _
  · rw [hce]; exact fun _ _ h => h
  · rw [hs]; exact fun _ h => h

theorem grows_after {P PL PC : QC → Prop} {n n' m : Node} (g : Grows n n')
    (h : Inv P PL PC m ∧ Grows n' m) : Inv P PL PC m ∧ Grows n m :=
  ⟨h.1, g.trans h.2⟩

theorem fetchedNode_core (d : Time) (n : Node) (t : Time) :
    (fetchedNode d n t).curView = n.curView ∧
    (fetchedNode d n t).frontier = n.frontier ∧
    (fetchedNode d n t).prepareQC = n.prepareQC ∧
    (fetchedNode d n t).lockedQC = n.lockedQC ∧
    (fetchedNode d n t).commitQC = n.commitQC ∧
    (fetchedNode d n t).certs = n.certs ∧
    (fetchedNode d n t).store = n.store ∧
    (fetchedNode d n t).target = n.target ∧
    (fetchedNode d n t).decidedQC = n.decidedQC := by
  unfold fetchedNode; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fetchedNode_entry (d : Time) (n : Node) (t : Time) :
    (fetchedNode d n t).entry = n.entry := by
  unfold fetchedNode; split <;> rfl

theorem acceptCommit_checked {pcall : PrivateCall}
    {ctx : ChainStateAPI.Context} {n : Node} {evt : Event} {c : View × QC}
    (h : acceptCommit pcall ctx n evt = some c) :
    ctx.checkCommit c.2.1 () = some c.2.2 := by
  unfold acceptCommit at h
  split at h
  · split at h
    · rename_i cert _
      split at h
      · rename_i val hval
        split at h
        · cases h; exact hval
        · cases h
      · cases h
    · cases h
  · cases h

theorem acceptEntered_checked
    {ctx : ChainStateAPI.Context} {n : Node} {c : View × QC}
    (h : acceptEntered ctx n = some c) :
    ctx.checkCommit c.2.1 () = some c.2.2 := by
  unfold acceptEntered at h
  cases hE : ctx.enteredCommit () with
  | none => rw [hE] at h; cases h
  | some cert =>
    rw [hE] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i val hval
      split at h
      · cases h; exact hval
      · cases h
    · cases h

theorem acceptBlock_checked {pcall : PrivateCall}
    {ctx : ChainStateAPI.Context} {evt : Event} {cv : QC}
    (h : acceptBlock pcall ctx evt = some cv) :
    ctx.checkCertificate cv.1 () = some cv.2 ∧
    ∃ msg sigs v b, evt = .message msg sigs ∧
      pcall.block msg = some (v, b, cv.1) ∧ cv.1.view = v ∧
      HotStuffBlock.blockOfValue cv.2 = some b := by
  unfold acceptBlock at h
  split at h
  · rename_i msg sigs
    split at h
    · rename_i v b cert hb
      split at h
      · rename_i hv
        split at h
        · rename_i val hval
          split at h
          · rename_i hbv
            cases h
            exact ⟨hval, msg, sigs, v, b, rfl, hb, hv, hbv⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem applyOpt_frontier {α : Type} {f : Node → α → Node}
    (hf : ∀ m x, (f m x).frontier = m.frontier) (n : Node) (a : Option α) :
    (applyOpt f n a).frontier = n.frontier := by
  cases a <;> simp [applyOpt, hf]

theorem applyContext_frontier (n : Node) (ctx : ChainStateAPI.Context) :
    (applyContext n ctx).frontier = n.frontier := by
  have hq : ∀ m cv, (learnQC m cv).frontier = m.frontier := by
    intro m cv; rw [learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  have hl : ∀ m cv, (learnLock m cv).frontier = m.frontier := by
    intro m cv; rw [learnLock_eq]
  have hc : ∀ m cv, (learnCommit m cv).frontier = m.frontier := by
    intro m cv; rw [learnCommit_eq]
  have he : ∀ m wp, (enter m wp).frontier = m.frontier := by
    intro m wp; unfold enter; split_ifs <;> rfl
  unfold applyContext
  rw [applyOpt_frontier he, applyOpt_frontier hq,
    applyOpt_frontier (fun m c => by
      simp only [applyCommitted]; rw [hc, hl, hq]),
    applyOpt_frontier (fun m c => by
      simp only [applyPrecommitted]; rw [hl, hq]),
    applyOpt_frontier (fun m c => by simp only [applyPrepared]; rw [hq]),
    applyOpt_frontier hq]

theorem higherQC_spec (cur new : Option QC) (h : QCLe cur new) :
    (higherQC cur new = cur ∨ higherQC cur new = new) ∧
      QCLe cur (higherQC cur new) ∧ QCLe (higherQC cur new) new := by
  have hor : higherQC cur new = cur ∨ higherQC cur new = new := by
    unfold higherQC
    split
    · split <;> simp
    · simp
    · simp
  refine ⟨hor, ?_, ?_⟩ <;> rcases hor with e | e <;> rw [e] <;>
    first | exact h | exact QCLe.refl _

theorem retargetOnce_eq (n : Node) : ∃ t d,
    retargetOnce n = { n with target := t, decidedQC := d } := by
  unfold retargetOnce; split
  · exact ⟨n.target, n.decidedQC, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem retarget_eq (n : Node) : ∃ t d,
    retarget n = { n with target := t, decidedQC := d } := by
  obtain ⟨t1, d1, e1⟩ := retargetOnce_eq n
  obtain ⟨t2, d2, e2⟩ := retargetOnce_eq (retargetOnce n)
  refine ⟨t2, d2, ?_⟩
  unfold retarget; rw [e2, e1]

theorem retarget_pres {β : Type} (g : Node → β)
    (hg : ∀ m t d, g { m with target := t, decidedQC := d } = g m) (n : Node) :
    g (retarget n) = g n := by
  obtain ⟨t, d, e⟩ := retarget_eq n
  rw [e, hg]

theorem retarget_frontier (n : Node) : (retarget n).frontier = n.frontier :=
  retarget_pres (fun m => m.frontier) (fun _ _ _ => rfl) n

theorem retargetOnce_inv {P PL PC : QC → Prop} {n : Node}
    (hn : Inv P PL PC n) :
    Inv P PL PC (retargetOnce n) ∧ Grows n (retargetOnce n) := by
  unfold retargetOnce; split
  · exact ⟨hn, Grows.refl _⟩
  · obtain ⟨hco, hlr⟩ := hn
    have hC := hlr.commitQC
    obtain ⟨h1, h2, h3, h4⟩ := hlr.decided
    refine ⟨⟨⟨hco.certs, hco.domain, hco.lock⟩, ⟨hlr.prepareQC, hlr.lockedQC, hlr.commitQC, hlr.certs,
      hlr.store, ?_⟩⟩, ⟨Nat.le_refl _, Nat.le_refl _, QCLe.refl _,
      QCLe.refl _, QCLe.refl _, fun _ _ h => h, fun _ h => h⟩⟩
    unfold DecidedOk; dsimp only
    obtain ⟨hor, hle1, hle2⟩ := higherQC_spec n.target n.commitQC h4
    generalize n.target = T at *
    generalize n.decidedQC = D at *
    refine ⟨?_, ?_, ?_, hle2⟩
    · rcases hor with e | e <;> rw [e]
      · exact h1
      · exact hC
    · cases T with
      | some t => intro cv hcv; cases hcv; exact h1 _ rfl
      | none => exact h2
    · cases T with
      | some t => exact hle1
      | none =>
        intro x hx
        obtain ⟨y, hy, _⟩ := h3 x hx
        cases hy

theorem retarget_inv {P PL PC : QC → Prop} {n : Node}
    (hn : Inv P PL PC n) :
    Inv P PL PC (retarget n) ∧ Grows n (retarget n) :=
  grows_after (retargetOnce_inv hn).2 (retargetOnce_inv (retargetOnce_inv hn).1)

theorem nextNodeLocal_inv {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node)
    (hn : Inv P PL PC node)
    (hctx : ∀ dest ctx l, tr.base = .local_ dest ctx l →
      ContextLearns P PL PC ctx) :
    Inv P PL PC (nextNodeLocal pcall crypto st tr node) ∧
      Grows node (nextNodeLocal pcall crypto st tr node) := by
  unfold nextNodeLocal
  split
  · rename_i dest ctx l hb
    have hc := hctx dest ctx l hb
    obtain ⟨h1, g1⟩ := applyContext_inv hn hc
    have hfr := applyContext_frontier node ctx
    dsimp only
    split
    · rename_i ltime
      split
      · exact ⟨hn, Grows.refl _⟩
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := fetchedNode_core
          st.extra.params.duration
          (timeoutNode node ctx (if ltime > node.time then ltime else node.time))
          (if ltime > node.time then ltime else node.time)
        have hT : Inv P PL PC (timeoutNode node ctx
              (if ltime > node.time then ltime else node.time)) ∧
            Grows node (timeoutNode node ctx
              (if ltime > node.time then ltime else node.time)) := by
          unfold timeoutNode
          have hX := sameCore_inv (n := applyContext node ctx)
            (m := { applyContext node ctx with
              time := (if ltime > node.time then ltime else node.time) })
            h1 rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
          exact grows_after g1 (grows_after hX.2 (retarget_inv hX.1))
        split
        · exact grows_after hT.2
            (sameCore_inv hT.1 e1 (Nat.le_of_eq e2.symm) e3 e4 e5 e6 e7 e8 e9)
        · exact grows_after hT.2
            (sameCore_inv hT.1 e1 (Nat.le_of_eq e2.symm) e3 e4 e5 e6 e7 e8 e9)
    · obtain ⟨h2, g2⟩ := sameCore_inv (m := stepNode node ctx
          (EnumeratedNetwork.transitionEvent crypto tr.base)
          (if clockAt st dest > node.time then clockAt st dest else node.time))
        h1 rfl (by simp only [stepNode]; rw [hfr]; split_ifs <;> omega)
        rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨h3, g3⟩ := applyOpt_inv (f := learnQC) P
        (fun _ _ hm hx => learnQC_inv hm hx) h2
        (fun cv hcv => hc.checked cv.1 cv.2 (acceptBlock_checked hcv).1)
      obtain ⟨h4, g4⟩ := applyOpt_inv (f := applyLearned)
        (fun c => P c.2 ∧ PL c.2 ∧ PC c.2)
        (fun _ _ hm hx => applyLearned_inv hm hx) h3
        (fun c hc' => hc.commitChecked c.2.1 c.2.2 (acceptCommit_checked hc'))
      by_cases hown : ownMessage pcall
          (EnumeratedNetwork.transitionEvent crypto tr.base) = true
      · rw [if_pos hown]
        exact grows_after (g1.trans (g2.trans (g3.trans g4))) (retarget_inv h4)
      · rw [if_neg hown]
        obtain ⟨h5, g5⟩ := applyOpt_inv (f := applyLearned)
          (fun c => P c.2 ∧ PL c.2 ∧ PC c.2)
          (fun _ _ hm hx => applyLearned_inv hm hx) h4
          (fun c hc' => hc.commitChecked c.2.1 c.2.2 (acceptEntered_checked hc'))
        exact grows_after (g1.trans (g2.trans (g3.trans (g4.trans g5))))
          (retarget_inv h5)
  · exact ⟨hn, Grows.refl _⟩

theorem nextNode_inv {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node)
    (hn : Inv P PL PC node)
    (hctx : ∀ dest ctx l, tr.base = .local_ dest ctx l → id = dest →
      ContextLearns P PL PC ctx) :
    Inv P PL PC (nextNode pcall crypto st tr id node) ∧
      Grows node (nextNode pcall crypto st tr id node) := by
  unfold nextNode
  split
  · rename_i dest ctx l hb
    split_ifs with hid
    · exact nextNodeLocal_inv pcall crypto st tr node hn
        (fun d c l' h => by
          rw [hb] at h
          cases h
          exact hctx dest ctx l hb hid)
    · exact ⟨hn, Grows.refl _⟩
  · exact ⟨hn, Grows.refl _⟩

theorem applyOpt_pres {α β : Type} {f : Node → α → Node} (g : Node → β)
    (hf : ∀ m x, g (f m x) = g m) (n : Node) (a : Option α) :
    g (applyOpt f n a) = g n := by
  cases a <;> simp [applyOpt, hf]

theorem learnQC_view (m : Node) (cv : QC) :
    ((learnQC m cv).curView, (learnQC m cv).entry) = (m.curView, m.entry) := by
  rw [learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem applyLearned_view (m : Node) (c : View × QC) :
    ((applyLearned m c).curView, (applyLearned m c).entry) =
      (m.curView, m.entry) := by
  unfold applyLearned
  rw [learnCommit_eq]
  exact learnQC_view m c.2

theorem applyCommitted_view (m : Node) (c : View × QC) :
    ((applyCommitted m c).curView, (applyCommitted m c).entry) =
      (m.curView, m.entry) := by
  unfold applyCommitted
  rw [learnCommit_eq, learnLock_eq]
  exact learnQC_view m c.2

theorem applyPrecommitted_view (m : Node) (c : View × QC) :
    ((applyPrecommitted m c).curView, (applyPrecommitted m c).entry) =
      (m.curView, m.entry) := by
  unfold applyPrecommitted
  rw [learnLock_eq]
  exact learnQC_view m c.2

theorem applyContext_entry (n : Node) (ctx : ChainStateAPI.Context) :
    ((applyContext n ctx).curView = n.curView ∧
      (applyContext n ctx).entry = n.entry) ∨
    (ctx.entered () = some ((applyContext n ctx).curView,
        (applyContext n ctx).entry) ∧
      n.curView < (applyContext n ctx).curView) := by
  let g := fun m : Node => (m.curView, m.entry)
  let n5 := applyOpt learnQC (applyOpt applyCommitted
    (applyOpt applyPrecommitted (applyOpt applyPrepared
      (applyOpt learnQC n (ctx.proposalQC ())) (ctx.prepared ()))
      (ctx.precommitted ())) (ctx.committed ())) (ctx.enteredQC ())
  have h5 : g n5 = g n := by
    simp only [n5]
    rw [applyOpt_pres g (fun m x => learnQC_view m x),
      applyOpt_pres g (fun m x => applyCommitted_view m x),
      applyOpt_pres g (fun m x => applyPrecommitted_view m x),
      applyOpt_pres g (fun m x => learnQC_view m x.2),
      applyOpt_pres g (fun m x => learnQC_view m x)]
  have he : applyContext n ctx = applyOpt enter n5 (ctx.entered ()) := rfl
  simp only [g, Prod.mk.injEq] at h5
  rw [he]
  cases hent : ctx.entered () with
  | none => exact Or.inl h5
  | some wp =>
    simp only [applyOpt]
    rcases enter_spec n5 wp with h | h
    · exact Or.inl ⟨h.1.trans h5.1, h.2.trans h5.2⟩
    · right
      refine ⟨by rw [h.1, h.2.1], ?_⟩
      rw [h.1, ← h5.1]; exact h.2.2

theorem nextNodeLocal_entry (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (dest : NodeID)
    (ctx : ChainStateAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) :
    ((nextNodeLocal pcall crypto st tr node).curView = node.curView ∧
      (nextNodeLocal pcall crypto st tr node).entry = node.entry) ∨
    (ctx.entered () = some ((nextNodeLocal pcall crypto st tr node).curView,
        (nextNodeLocal pcall crypto st tr node).entry) ∧
      node.curView < (nextNodeLocal pcall crypto st tr node).curView) := by
  have hv : ((nextNodeLocal pcall crypto st tr node).curView,
      (nextNodeLocal pcall crypto st tr node).entry) = (node.curView,
        node.entry) ∨
      ((nextNodeLocal pcall crypto st tr node).curView,
      (nextNodeLocal pcall crypto st tr node).entry) =
        ((applyContext node ctx).curView, (applyContext node ctx).entry) := by
    unfold nextNodeLocal
    rw [hb]
    dsimp only
    split
    · split
      · exact Or.inl rfl
      · split <;> exact Or.inr (by
          simp only [Prod.mk.injEq]
          exact ⟨(fetchedNode_core _ _ _).1.trans
              (retarget_pres (fun m => m.curView) (fun _ _ _ => rfl) _),
            (fetchedNode_entry _ _ _).trans
              (retarget_pres (fun m => m.entry) (fun _ _ _ => rfl) _)⟩)
    · right
      split
      · refine (retarget_pres (fun m => (m.curView, m.entry))
          (fun _ _ _ => rfl) _).trans ?_
        exact (applyOpt_pres (fun m => (m.curView, m.entry)) applyLearned_view
          _ _).trans (applyOpt_pres (fun m => (m.curView, m.entry)) learnQC_view _ _)
      · refine (retarget_pres (fun m => (m.curView, m.entry))
          (fun _ _ _ => rfl) _).trans ?_
        exact (applyOpt_pres (fun m => (m.curView, m.entry)) applyLearned_view
          _ _).trans ((applyOpt_pres (fun m => (m.curView, m.entry))
          applyLearned_view _ _).trans
        (applyOpt_pres (fun m => (m.curView, m.entry)) learnQC_view _ _))
  rcases hv with h | h <;> simp only [Prod.mk.injEq] at h
  · exact Or.inl h
  · rw [h.1, h.2]
    exact applyContext_entry node ctx

theorem applyCommitted_frontier (m : Node) (c : Option (View × QC)) :
    (applyOpt applyCommitted m c).frontier = m.frontier := by
  apply applyOpt_frontier
  intro m c
  unfold applyCommitted
  rw [learnCommit_eq, learnLock_eq, learnQC_eq]
  cases HotStuffBlock.blockOfValue c.2.2 <;> rfl

theorem applyLearned_frontier (m : Node) (c : Option (View × QC)) :
    (applyOpt applyLearned m c).frontier = m.frontier := by
  apply applyOpt_frontier
  intro m c
  unfold applyLearned
  rw [learnCommit_eq, learnQC_eq]
  cases HotStuffBlock.blockOfValue c.2.2 <;> rfl

theorem nextNodeLocal_frontier (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (dest : NodeID)
    (ctx : ChainStateAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) :
    (nextNodeLocal pcall crypto st tr node).frontier =
      if (if ctx.runs () then
          nowDecided node (EnumeratedNetwork.transitionEvent crypto tr.base)
          (ctx.committed ()) else none).isSome then node.frontier + 1
      else node.frontier := by
  have hq : ∀ m cv, (learnQC m cv).frontier = m.frontier := by
    intro m cv; rw [learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  unfold nextNodeLocal
  rw [hb]
  dsimp only
  split
  · rename_i ltime
    have hnd : nowDecided node
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.timeout ltime))) (ctx.committed ()) = none := rfl
    rw [hnd]
    simp only [ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;>
        exact (fetchedNode_core _ _ _).2.1.trans
          ((retarget_frontier _).trans (applyContext_frontier node ctx))
  · have hf : ∀ m c, (applyOpt applyLearned m c).frontier = m.frontier :=
      applyLearned_frontier
    rw [apply_ite (fun m : Node => m.frontier)]
    simp only [retarget_frontier, hf, ite_self]
    all_goals cases acceptBlock pcall ctx _ with
    | none => rfl
    | some cv => exact hq _ cv

theorem heightViewFrom_some (store : Dafny.Map View Block) (v : View)
    (blk : Block) (h : Nat) (w : View) :
    heightViewFrom store v blk h = some w ↔
      (blk.height = h ∧ w = v) ∨
      (h < blk.height ∧ ∃ pv pb, blk.parentView = some pv ∧
        store.get? pv = some pb ∧ pb.height + 1 = blk.height ∧
        heightViewFrom store pv pb h = some w) := by
  rw [heightViewFrom]
  by_cases h1 : blk.height = h
  · simp only [h1, ↓reduceIte, Option.some.injEq]
    constructor
    · intro e; exact Or.inl ⟨trivial, e.symm⟩
    · rintro (⟨_, e⟩ | ⟨hlt, _⟩)
      · exact e.symm
      · omega
  · simp only [h1, ↓reduceIte, false_and, false_or]
    by_cases h2 : blk.height < h
    · simp only [h2, ↓reduceIte]
      constructor
      · intro e; cases e
      · rintro ⟨hlt, _⟩; omega
    · simp only [h2, ↓reduceIte]
      have hlt : h < blk.height := by omega
      simp only [hlt, true_and]
      cases hp : blk.parentView with
      | none => simp
      | some pv =>
        cases hs : store.get? pv with
        | none => simp [hs]
        | some pb =>
          by_cases hh : pb.height + 1 = blk.height
          · simp [hs, hh]
          · simp [hs, hh]

theorem heightViewFrom_end (store : Dafny.Map View Block) (v : View)
    (blk : Block) (h : Nat) (w : View)
    (hw : heightViewFrom store v blk h = some w) :
    (w = v ∧ blk.height = h) ∨
      ∃ b, store.get? w = some b ∧ b.height = h := by
  induction hn : blk.height using Nat.strong_induction_on generalizing v blk
    with
  | _ n ih =>
    rcases (heightViewFrom_some store v blk h w).1 hw with ⟨e, e'⟩ | ⟨_, pv,
      pb, _, hs, hh, hw'⟩
    · exact Or.inl ⟨e', by omega⟩
    · rcases ih pb.height (by omega) pv pb hw' rfl with ⟨e, e'⟩ | hb
      · exact Or.inr ⟨pb, e ▸ hs, e'⟩
      · exact Or.inr hb

theorem nowDecided_some (node : Node) (evt : Event)
    (committed : Option (View × QC)) (n : Nat) (b : Block)
    (h : nowDecided node evt committed = some (n, b)) :
    n = node.frontier ∧ (∀ t, evt ≠ .timeout t) ∧
    ∃ c val cb w,
      (applyOpt applyCommitted node committed).decidedQC = some (c, val) ∧
      HotStuffBlock.blockOfValue val = some cb ∧
      node.frontier ≤ cb.height ∧
      heightViewFrom (applyOpt applyCommitted node committed).store c.view
        cb node.frontier = some w ∧
      (applyOpt applyCommitted node committed).store.get? w = some b := by
  have hfr := applyCommitted_frontier node committed
  unfold nowDecided at h
  split at h
  · cases h
  · rename_i hev
    generalize hm : applyOpt applyCommitted node committed = m at h hfr ⊢
    unfold decidedAt at h
    split at h
    · cases h
    · rename_i c val hc
      split at h
      · cases h
      · rename_i cb hcb
        split at h
        · rename_i hle
          unfold heightView at h
          rw [hc] at h
          simp only [hcb] at h
          split at h
          · cases h
          · rename_i w hw
            split at h
            · cases h
            · rename_i b' hb'
              cases h
              refine ⟨hfr, fun t e => hev t e, c, val, cb, w, hc, hcb,
                by omega, ?_, hb'⟩
              rw [hfr] at hw
              exact hw
        · cases h

end AbstractChainState
