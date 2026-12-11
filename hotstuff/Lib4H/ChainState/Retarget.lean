import Lib4H.ChainState.Safety

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChainState

variable {Private Nonce : Type}

theorem higherQC_ge_cur (t c : Option QC) : QCLe t (higherQC t c) := by
  intro x hx
  subst hx
  cases c with
  | none => exact ⟨x, rfl, Nat.le_refl _⟩
  | some y =>
    unfold higherQC
    by_cases h : y.1.view > x.1.view
    · exact ⟨y, by simp [h], Nat.le_of_lt h⟩
    · exact ⟨x, by simp [h], Nat.le_refl _⟩

theorem higherQC_ge_new (t c : Option QC) : QCLe c (higherQC t c) := by
  intro y hy
  subst hy
  cases t with
  | none => exact ⟨y, rfl, Nat.le_refl _⟩
  | some x =>
    unfold higherQC
    by_cases h : y.1.view > x.1.view
    · exact ⟨y, by simp [h], Nat.le_refl _⟩
    · exact ⟨x, by simp [h], Nat.le_of_not_lt h⟩

theorem higherQC_idem (t c : Option QC) :
    higherQC (higherQC t c) c = higherQC t c := by
  cases t with
  | none =>
    cases c with
    | none => rfl
    | some y => simp [higherQC]
  | some x =>
    cases c with
    | none => rfl
    | some y =>
      by_cases h : y.1.view > x.1.view
      · simp [higherQC, h]
      · simp [higherQC, h]

theorem higherQC_none {t c : Option QC} (h : higherQC t c = none) : t = none := by
  cases t with
  | none => rfl
  | some x =>
    cases c with
    | none => simp [higherQC] at h
    | some y =>
      by_cases hv : y.1.view > x.1.view <;> simp [higherQC, hv] at h

theorem retargetOnce_some {n : Node} (h : missing n ≠ none) : retargetOnce n = n := by
  unfold retargetOnce
  cases hm : missing n with
  | none => exact absurd hm h
  | some _ => rfl

theorem retargetOnce_none {n : Node} (h : missing n = none) :
    retargetOnce n = { n with
      decidedQC := match n.target with
        | some t => some t
        | none => n.decidedQC,
      target := higherQC n.target n.commitQC } := by
  unfold retargetOnce; rw [h]; rfl

theorem retargetOnce_target_le (n : Node) : QCLe n.target (retargetOnce n).target := by
  by_cases h : missing n = none
  · rw [retargetOnce_none h]; exact higherQC_ge_cur _ _
  · rw [retargetOnce_some h]; exact QCLe.refl _

theorem retargetOnce_dec_target (n : Node) (h : missing n = none) :
    QCLe n.target (retargetOnce n).decidedQC := by
  rw [retargetOnce_none h]
  cases ht : n.target with
  | none => intro x hx; cases hx
  | some t => exact QCLe.refl _

theorem retargetOnce_dec_le {n : Node} (hd : QCLe n.decidedQC n.target) :
    QCLe n.decidedQC (retargetOnce n).decidedQC := by
  by_cases h : missing n = none
  · exact hd.trans (retargetOnce_dec_target n h)
  · rw [retargetOnce_some h]; exact QCLe.refl _

theorem retargetOnce_dt {n : Node} (hd : QCLe n.decidedQC n.target) :
    QCLe (retargetOnce n).decidedQC (retargetOnce n).target := by
  by_cases h : missing n = none
  · rw [retargetOnce_none h]
    dsimp only
    cases ht : n.target with
    | none =>
      rw [ht] at hd
      intro x hx
      obtain ⟨y, hy, _⟩ := hd x hx
      cases hy
    | some t => exact higherQC_ge_cur _ _
  · rw [retargetOnce_some h]; exact hd

theorem retarget_target_le (n : Node) : QCLe n.target (retarget n).target :=
  (retargetOnce_target_le n).trans (retargetOnce_target_le _)

theorem retarget_dec_le {n : Node} (hd : QCLe n.decidedQC n.target) :
    QCLe n.decidedQC (retarget n).decidedQC :=
  (retargetOnce_dec_le hd).trans (retargetOnce_dec_le (retargetOnce_dt hd))

theorem retarget_moved {n : Node} (hd : QCLe n.decidedQC n.target)
    (hm : (retarget n).target ≠ n.target) :
    QCLe n.target (retarget n).decidedQC := by
  unfold retarget at *
  by_cases h1 : missing n = none
  · exact (retargetOnce_dec_target n h1).trans
      (retargetOnce_dec_le (retargetOnce_dt hd))
  · rw [retargetOnce_some h1, retargetOnce_some h1] at hm
    exact absurd rfl hm

def RetargetOk (n : Node) : Prop :=
  missing n = none → n.decidedQC = n.target ∧ QCLe n.commitQC n.target

theorem retargetOk_retarget {n : Node} (hd : QCLe n.decidedQC n.target) :
    RetargetOk (retarget n) := by
  intro hz
  unfold retarget at *
  have hy : missing (retargetOnce n) = none := by
    by_contra hy
    rw [retargetOnce_some hy] at hz
    exact hy hz
  have hx : missing n = none := by
    by_contra hx
    rw [retargetOnce_some hx] at hy
    exact hx hy
  have hdt := retargetOnce_dt hd
  rw [retargetOnce_none hy]
  have ht : (retargetOnce n).target = higherQC n.target n.commitQC := by
    rw [retargetOnce_none hx]
  have hc : (retargetOnce n).commitQC = n.commitQC := by
    rw [retargetOnce_none hx]
  dsimp only
  rw [ht, hc, higherQC_idem]
  refine ⟨?_, higherQC_ge_new _ _⟩
  rw [← ht]
  cases hT : (retargetOnce n).target with
  | some t => rfl
  | none =>
    rw [hT] at hdt
    cases hD : (retargetOnce n).decidedQC with
    | none => rfl
    | some x =>
      obtain ⟨y, hy, _⟩ := hdt x hD
      cases hy

theorem retargetOk_initNode : RetargetOk initNode := by
  intro _
  exact ⟨rfl, QCLe.refl _⟩

def TD (a b : Node) : Prop := a.target = b.target ∧ a.decidedQC = b.decidedQC

theorem TD.trans {a b c : Node} (h1 : TD a b) (h2 : TD b c) : TD a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem learnQC_td (n : Node) (cv : QC) : TD (learnQC n cv) n := by
  unfold learnQC; dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem learnLock_td (n : Node) (cv : QC) : TD (learnLock n cv) n := by
  unfold learnLock; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem learnCommit_td (n : Node) (cv : QC) : TD (learnCommit n cv) n := by
  unfold learnCommit; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem enter_td (n : Node) (wp : View × ViewProof) : TD (enter n wp) n := by
  unfold enter; split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem applyOpt_td {α : Type} {f : Node → α → Node} (hf : ∀ m a, TD (f m a) m)
    (n : Node) (o : Option α) : TD (applyOpt f n o) n := by
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some a => exact hf n a

theorem applyCommitted_td (n : Node) (c : View × QC) : TD (applyCommitted n c) n :=
  (learnCommit_td _ _).trans ((learnLock_td _ _).trans (learnQC_td _ _))

theorem applyLearned_td (n : Node) (c : View × QC) : TD (applyLearned n c) n :=
  (learnCommit_td _ _).trans (learnQC_td _ _)

theorem applyPrecommitted_td (n : Node) (c : View × QC) :
    TD (applyPrecommitted n c) n :=
  (learnLock_td _ _).trans (learnQC_td _ _)

theorem applyPrepared_td (n : Node) (c : View × QC) : TD (applyPrepared n c) n :=
  learnQC_td _ _

theorem applyContext_td (n : Node) (ctx : ChainStateAPI.Context) :
    TD (applyContext n ctx) n := by
  unfold applyContext; dsimp only
  exact (applyOpt_td enter_td _ _).trans ((applyOpt_td learnQC_td _ _).trans
    ((applyOpt_td applyCommitted_td _ _).trans
    ((applyOpt_td applyPrecommitted_td _ _).trans
    ((applyOpt_td applyPrepared_td _ _).trans (applyOpt_td learnQC_td _ _)))))

theorem stepNode_td (n : Node) (ctx : ChainStateAPI.Context) (evt : Event)
    (now : Time) : TD (stepNode n ctx evt now) n := by
  unfold stepNode; exact applyContext_td n ctx

structure SameR (a b : Node) : Prop where
  target : a.target = b.target
  decidedQC : a.decidedQC = b.decidedQC
  commitQC : a.commitQC = b.commitQC
  store : a.store = b.store
  frontier : a.frontier = b.frontier

theorem SameR.refl (a : Node) : SameR a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameR.missing_eq {a b : Node} (h : SameR a b) : missing a = missing b := by
  unfold missing; rw [h.target, h.store, h.frontier]

theorem SameR.retargetOk {a b : Node} (h : SameR a b) (hb : RetargetOk b) :
    RetargetOk a := by
  intro hm
  rw [h.missing_eq] at hm
  rw [h.decidedQC, h.target, h.commitQC]
  exact hb hm

def Stored (n : Node) : Prop :=
  (∀ c val cb, n.commitQC = some (c, val) →
    HotStuffBlock.blockOfValue val = some cb → (n.store.get? c.view).isSome) ∧
  (∀ c val cb, n.target = some (c, val) →
    HotStuffBlock.blockOfValue val = some cb → (n.store.get? c.view).isSome)

theorem raise_cases (o : Option QC) (cv : QC) : raise o cv = o ∨ raise o cv = some cv := by
  unfold raise
  split
  · exact Or.inr rfl
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem higherQC_or (t c : Option QC) : higherQC t c = t ∨ higherQC t c = c := by
  unfold higherQC
  split
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem learnQC_grows (n : Node) (cv : QC) (v : View)
    (h : (n.store.get? v).isSome) : ((learnQC n cv).store.get? v).isSome := by
  rw [(learnQC_get n cv v).1]
  cases HotStuffBlock.blockOfValue cv.2 with
  | none => exact h
  | some b => dsimp only; split_ifs <;> simp_all

theorem learnQC_stores (n : Node) (cv : QC) (b : Block)
    (hb : HotStuffBlock.blockOfValue cv.2 = some b) :
    ((learnQC n cv).store.get? cv.1.view).isSome := by
  rw [(learnQC_get n cv _).1, hb]; simp

theorem learnQC_stored {n : Node} (cv : QC) (h : Stored n) : Stored (learnQC n cv) := by
  have hc : (learnQC n cv).commitQC = n.commitQC := by
    rw [learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  have ht := (learnQC_td n cv).1
  refine ⟨fun c val cb e hb => ?_, fun c val cb e hb => ?_⟩
  · rw [hc] at e; exact learnQC_grows n cv _ (h.1 c val cb e hb)
  · rw [ht] at e; exact learnQC_grows n cv _ (h.2 c val cb e hb)

theorem learnLock_stored {n : Node} (cv : QC) (h : Stored n) : Stored (learnLock n cv) := by
  rw [learnLock_eq]; exact h

theorem enter_stored {n : Node} (wp : View × ViewProof) (h : Stored n) :
    Stored (enter n wp) := by
  unfold enter; split
  · exact h
  · exact h

theorem learnCommit_stored {n : Node} (cv : QC) (h : Stored n)
    (hcv : ∀ b, HotStuffBlock.blockOfValue cv.2 = some b →
      (n.store.get? cv.1.view).isSome) : Stored (learnCommit n cv) := by
  rw [learnCommit_eq]
  refine ⟨fun c val cb e hb => ?_, h.2⟩
  dsimp only at e ⊢
  rcases raise_cases n.commitQC cv with r | r <;> rw [r] at e
  · exact h.1 c val cb e hb
  · cases e; exact hcv cb hb

theorem applyLearned_stored {n : Node} (c : View × QC) (h : Stored n) :
    Stored (applyLearned n c) := by
  unfold applyLearned
  apply learnCommit_stored _ (learnQC_stored _ h)
  intro b hb
  exact learnQC_stores n c.2 b hb

theorem applyCommitted_stored {n : Node} (c : View × QC) (h : Stored n) :
    Stored (applyCommitted n c) := by
  unfold applyCommitted
  apply learnCommit_stored _ (learnLock_stored _ (learnQC_stored _ h))
  intro b hb
  rw [learnLock_eq]; exact learnQC_stores n c.2 b hb

theorem applyOpt_stored {α : Type} {f : Node → α → Node}
    (hf : ∀ m a, Stored m → Stored (f m a)) (n : Node) (o : Option α)
    (h : Stored n) : Stored (applyOpt f n o) := by
  cases o with
  | none => exact h
  | some a => exact hf n a h

theorem applyContext_stored {n : Node} (ctx : ChainStateAPI.Context) (h : Stored n) :
    Stored (applyContext n ctx) := by
  unfold applyContext; dsimp only
  exact applyOpt_stored (fun m a hm => enter_stored a hm) _ _
    (applyOpt_stored (fun m a hm => learnQC_stored a hm) _ _
    (applyOpt_stored (fun m a hm => applyCommitted_stored a hm) _ _
    (applyOpt_stored (fun m a hm => learnLock_stored _ (learnQC_stored _ hm)) _ _
    (applyOpt_stored (fun m a hm => learnQC_stored _ hm) _ _
    (applyOpt_stored (fun m a hm => learnQC_stored a hm) _ _ h)))))

theorem retargetOnce_stored {n : Node} (h : Stored n) : Stored (retargetOnce n) := by
  by_cases hm : missing n = none
  · rw [retargetOnce_none hm]
    refine ⟨h.1, fun c val cb e hb => ?_⟩
    dsimp only at e ⊢
    rcases higherQC_or n.target n.commitQC with r | r <;> rw [r] at e
    · exact h.2 c val cb e hb
    · exact h.1 c val cb e hb
  · rw [retargetOnce_some hm]; exact h

theorem retarget_stored {n : Node} (h : Stored n) : Stored (retarget n) :=
  retargetOnce_stored (retargetOnce_stored h)

theorem SameR.stored {a b : Node} (h : SameR a b) (hb : Stored b) : Stored a := by
  refine ⟨fun c val cb e hc => ?_, fun c val cb e hc => ?_⟩
  · rw [h.commitQC] at e; rw [h.store]; exact hb.1 c val cb e hc
  · rw [h.target] at e; rw [h.store]; exact hb.2 c val cb e hc

theorem stored_initNode : Stored initNode :=
  ⟨fun _ _ _ e _ => (nomatch e), fun _ _ _ e _ => (nomatch e)⟩

theorem nextNodeLocal_shape (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) :
    nextNodeLocal pcall crypto st tr node = node ∨
      ∃ X, TD X node ∧ SameR (nextNodeLocal pcall crypto st tr node) (retarget X) ∧
        (Stored node → Stored X) := by
  unfold nextNodeLocal
  split
  · rename_i dest ctx l hb
    dsimp only
    split
    · rename_i ltime
      split
      · exact Or.inl rfl
      · right
        refine ⟨{ applyContext node ctx with
          time := (if ltime > node.time then ltime else node.time) },
          applyContext_td node ctx, ?_, fun h => applyContext_stored ctx h⟩
        obtain ⟨-, e2, -, -, e5, -, e7, e8, e9⟩ := fetchedNode_core
          st.extra.params.duration
          (timeoutNode node ctx (if ltime > node.time then ltime else node.time))
          (if ltime > node.time then ltime else node.time)
        split
        · exact ⟨e8, e9, e5, e7, e2⟩
        · exact ⟨e8, e9, e5, e7, e2⟩
    · right
      by_cases hown : ownMessage pcall
          (EnumeratedNetwork.transitionEvent crypto tr.base) = true
      · rw [if_pos hown]
        refine ⟨_, ?_, SameR.refl _, fun h => ?_⟩
        · exact (applyOpt_td applyLearned_td _ _).trans
            ((applyOpt_td learnQC_td _ _).trans (stepNode_td _ _ _ _))
        · exact applyOpt_stored (fun m a hm => applyLearned_stored a hm) _ _
            (applyOpt_stored (fun m a hm => learnQC_stored a hm) _ _
            (applyContext_stored ctx h))
      · rw [if_neg hown]
        refine ⟨_, ?_, SameR.refl _, fun h => ?_⟩
        · exact (applyOpt_td applyLearned_td _ _).trans
            ((applyOpt_td applyLearned_td _ _).trans
            ((applyOpt_td learnQC_td _ _).trans (stepNode_td _ _ _ _)))
        · exact applyOpt_stored (fun m a hm => applyLearned_stored a hm) _ _
            (applyOpt_stored (fun m a hm => applyLearned_stored a hm) _ _
            (applyOpt_stored (fun m a hm => learnQC_stored a hm) _ _
            (applyContext_stored ctx h)))
  · exact Or.inl rfl

theorem nextNodeLocal_retargetOk {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (hn : Inv P PL PC node)
    (hr : RetargetOk node) : RetargetOk (nextNodeLocal pcall crypto st tr node) := by
  rcases nextNodeLocal_shape pcall crypto st tr node with e | ⟨X, ⟨ht, hd⟩, hs, -⟩
  · rw [e]; exact hr
  · apply hs.retargetOk
    apply retargetOk_retarget
    rw [ht, hd]; exact hn.2.decided.2.2.1

theorem nextNode_retargetOk {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node)
    (hn : Inv P PL PC node) (hr : RetargetOk node) :
    RetargetOk (nextNode pcall crypto st tr id node) := by
  unfold nextNode
  split
  · split
    · exact nextNodeLocal_retargetOk pcall crypto st tr node hn hr
    · exact hr
  · exact hr

theorem nextNodeLocal_target_le (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) :
    QCLe node.target (nextNodeLocal pcall crypto st tr node).target := by
  rcases nextNodeLocal_shape pcall crypto st tr node with e | ⟨X, ⟨ht, _⟩, hs, -⟩
  · rw [e]; exact QCLe.refl _
  · rw [hs.target, ← ht]; exact retarget_target_le X

theorem nextNodeLocal_decided_le {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (hn : Inv P PL PC node) :
    QCLe node.decidedQC (nextNodeLocal pcall crypto st tr node).decidedQC := by
  rcases nextNodeLocal_shape pcall crypto st tr node with e | ⟨X, ⟨ht, hd⟩, hs, -⟩
  · rw [e]; exact QCLe.refl _
  · rw [hs.decidedQC, ← hd]
    apply retarget_dec_le
    rw [ht, hd]; exact hn.2.decided.2.2.1

theorem nextNodeLocal_target_moved {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (hn : Inv P PL PC node)
    (hm : (nextNodeLocal pcall crypto st tr node).target ≠ node.target) :
    QCLe node.target (nextNodeLocal pcall crypto st tr node).decidedQC := by
  rcases nextNodeLocal_shape pcall crypto st tr node with e | ⟨X, ⟨ht, hd⟩, hs, -⟩
  · rw [e] at hm; exact absurd rfl hm
  · rw [hs.decidedQC, ← ht]
    rw [hs.target, ← ht] at hm
    apply retarget_moved _ hm
    rw [ht, hd]; exact hn.2.decided.2.2.1

def BlockOk (store : Dafny.Map View Block) (b : Block) : Prop :=
  0 < b.height → ∃ pv, b.parentView = some pv ∧
    ∀ pb, store.get? pv = some pb → pb.height + 1 = b.height

def StoreOk (store : Dafny.Map View Block) : Prop :=
  ∀ v b, store.get? v = some b → BlockOk store b

theorem heightViewFrom_of_missing (store : Dafny.Map View Block)
    (hs : StoreOk store) : ∀ (k : Nat) (blk : Block) (v : View) (h : Nat),
    blk.height = k → BlockOk store blk → h ≤ blk.height →
    missingFrom store blk h = none →
    ∃ v', heightViewFrom store v blk h = some v' ∧
      (v' = v ∨ (store.get? v').isSome) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro blk v h hk hb hh hm
  by_cases he : blk.height = h
  · refine ⟨v, ?_, Or.inl rfl⟩
    unfold heightViewFrom; simp [he]
  · have hlt : h < blk.height := Nat.lt_of_le_of_ne hh (Ne.symm he)
    obtain ⟨pv, hpv, hpar⟩ := hb (by omega)
    unfold missingFrom at hm
    rw [if_neg (by omega)] at hm
    cases hg : store.get? pv with
    | none => simp [hpv, hg] at hm
    | some pb =>
      have hph := hpar pb hg
      simp only [hpv, hg, hph, ↓reduceDIte] at hm
      obtain ⟨v', h1, h2⟩ := ih pb.height (by omega) pb pv h rfl (hs pv pb hg)
        (by omega) hm
      refine ⟨v', ?_, ?_⟩
      · unfold heightViewFrom
        rw [if_neg he, if_neg (by omega)]
        simp only [hpv, hg, hph, ↓reduceDIte]
        exact h1
      · rcases h2 with e | e
        · right; rw [e, hg]; rfl
        · exact Or.inr e

def DecidedComplete (n : Node) : Prop :=
  ∀ c val cb, n.decidedQC = some (c, val) →
    HotStuffBlock.blockOfValue val = some cb →
    missingFrom n.store cb n.frontier = none ∧ (n.store.get? c.view).isSome

theorem decidedComplete_initNode : DecidedComplete initNode := by
  intro c val cb h; cases h

theorem decidedAt_some {n : Node} (hdc : DecidedComplete n)
    (hs : StoreOk n.store) {c : ValueCertificate} {val : ViewValue} {cb : Block}
    (hd : n.decidedQC = some (c, val))
    (hb : HotStuffBlock.blockOfValue val = some cb) (hcb : BlockOk n.store cb)
    (hle : n.frontier ≤ cb.height) : (decidedAt n).isSome := by
  obtain ⟨hm, hst⟩ := hdc c val cb hd hb
  obtain ⟨v', h1, h2⟩ :=
    heightViewFrom_of_missing n.store hs _ cb c.view n.frontier rfl hcb hle hm
  have hv : (n.store.get? v').isSome := by
    rcases h2 with e | e
    · rw [e]; exact hst
    · exact e
  unfold decidedAt heightView
  simp only [hd, hb, if_pos hle, h1]
  cases hg : n.store.get? v' with
  | none => rw [hg] at hv; cases hv
  | some b => rfl

theorem missingFrom_mono (s s' : Dafny.Map View Block)
    (hs : ∀ v b, s.get? v = some b → s'.get? v = some b) :
    ∀ (k : Nat) (b : Block) (h h' : Nat), b.height = k → h ≤ h' →
    missingFrom s b h = none → missingFrom s' b h' = none := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro b h h' hk hh hm
  unfold missingFrom at hm ⊢
  by_cases hb : b.height ≤ h'
  · rw [if_pos hb]
  · rw [if_neg hb]
    rw [if_neg (by omega)] at hm
    cases hp : b.parentView with
    | none => rfl
    | some pv =>
      simp only [hp] at hm ⊢
      cases hg : s.get? pv with
      | none => simp [hg] at hm
      | some pb =>
        have hg' := hs pv pb hg
        simp only [hg] at hm
        simp only [hg']
        by_cases hph : pb.height + 1 = b.height
        · simp only [hph, ↓reduceDIte] at hm ⊢
          exact ih pb.height (by omega) pb h h' rfl hh hm
        · simp only [hph, ↓reduceDIte]

theorem DecidedComplete.mono {n m : Node} (h : DecidedComplete n)
    (hd : m.decidedQC = n.decidedQC)
    (hs : ∀ v b, n.store.get? v = some b → m.store.get? v = some b)
    (hf : n.frontier ≤ m.frontier) : DecidedComplete m := by
  intro c val cb e hb
  rw [hd] at e
  obtain ⟨h1, h2⟩ := h c val cb e hb
  refine ⟨missingFrom_mono _ _ hs _ cb _ _ rfl hf h1, ?_⟩
  cases hg : n.store.get? c.view with
  | none => rw [hg] at h2; cases h2
  | some b => rw [hs _ _ hg]; rfl

theorem SameR.decidedComplete {a b : Node} (h : SameR a b) (hb : DecidedComplete b) :
    DecidedComplete a := by
  intro c val cb e hc
  rw [h.decidedQC] at e
  rw [h.store, h.frontier]
  exact hb c val cb e hc

theorem retargetOnce_decidedComplete {n : Node} (h : DecidedComplete n)
    (hS : Stored n) : DecidedComplete (retargetOnce n) := by
  by_cases hm : missing n = none
  · rw [retargetOnce_none hm]
    intro c val cb e hb
    dsimp only at e ⊢
    cases ht : n.target with
    | none => rw [ht] at e; exact h c val cb e hb
    | some t =>
      rw [ht] at e
      dsimp only at e
      cases e
      refine ⟨?_, hS.2 c val cb ht hb⟩
      unfold missing at hm
      rw [ht] at hm
      simp only [hb] at hm
      exact hm
  · rw [retargetOnce_some hm]; exact h

theorem retarget_decidedComplete {n : Node} (h : DecidedComplete n)
    (hS : Stored n) : DecidedComplete (retarget n) :=
  retargetOnce_decidedComplete (retargetOnce_decidedComplete h hS)
    (retargetOnce_stored hS)

theorem nextNodeLocal_stored (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (hS : Stored node) :
    Stored (nextNodeLocal pcall crypto st tr node) := by
  rcases nextNodeLocal_shape pcall crypto st tr node with e | ⟨X, -, hs, hX⟩
  · rw [e]; exact hS
  · exact hs.stored (retarget_stored (hX hS))

theorem nextNode_stored (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID) (node : Node)
    (hS : Stored node) : Stored (nextNode pcall crypto st tr id node) := by
  unfold nextNode
  split
  · split
    · exact nextNodeLocal_stored pcall crypto st tr node hS
    · exact hS
  · exact hS

theorem nextNodeLocal_decidedComplete {P PL PC : QC → Prop} (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (hn : Inv P PL PC node)
    (hctx : ∀ dest ctx l, tr.base = .local_ dest ctx l →
      ContextLearns P PL PC ctx)
    (hS : Stored node) (h : DecidedComplete node)
    (hstab : ∀ v b, node.store.get? v = some b →
      (nextNodeLocal pcall crypto st tr node).store.get? v = some b) :
    DecidedComplete (nextNodeLocal pcall crypto st tr node) := by
  have hf := (nextNodeLocal_inv pcall crypto st tr node hn hctx).2.frontier
  rcases nextNodeLocal_shape pcall crypto st tr node with e | ⟨X, ⟨_, hd⟩, hs, hX⟩
  · rw [e]; exact h
  · have hXs : X.store = (nextNodeLocal pcall crypto st tr node).store := by
      rw [hs.store]
      exact (retarget_pres (fun m => m.store) (fun _ _ _ => rfl) X).symm
    have hXf : X.frontier = (nextNodeLocal pcall crypto st tr node).frontier := by
      rw [hs.frontier, retarget_frontier]
    have hdX : DecidedComplete X :=
      h.mono hd (by rw [hXs]; exact hstab) (by rw [hXf]; exact hf)
    exact hs.decidedComplete (retarget_decidedComplete hdX (hX hS))

end AbstractChainState
