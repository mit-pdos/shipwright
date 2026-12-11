import Lib4H.HotStuffLogService.EntryFresh2
import Lib4H.HotStuffLogService.FailureBound

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction
namespace EntryFresh3
open HotStuffLogServiceImplementation

theorem entry_arms {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message3 M CS CL)) (evt : Event) (q : Query3) (chk : ReplicatedLogServiceAPI.CheckQ) {w : View} {p : ViewProof}
    (h : (readings wf codec evt q chk).entered = some (w, p)) :
    q.first.second.curView () < w ∧
    ((∃ v c val, (readings wf codec evt q chk).committed = some (v, c, val) ∧ w = v + 1) ∨
    (∃ v vp pl, (readings wf codec evt q chk).nowVC = some (v, vp, pl) ∧ w = v + 1 ∧
      (readings wf codec evt q chk).enteredQC = pl) ∨
    ((readings wf codec evt q chk).nowEnter = some (w, p) ∧
      (readings wf codec evt q chk).enteredQC =
        match HotStuffBlock.decodeEntry p with
        | some (.viewChange vc) =>
          if w = 0 then none else (q.first.first.highQCOf (w-1) vc ()).bind id
        | some (.commit c) => (q.first.first.checkCertificate c ()).map fun val => (c, val)
        | _ => none)) := by
  unfold readings at h ⊢
  simp only at h ⊢
  generalize q.first.first.nowCommit _ = cm at h ⊢
  generalize q.first.first.nowViewChangeCertificate _ = nv at h ⊢
  generalize q.first.first.nowEnterView _ = ne at h ⊢
  generalize q.first.second.curView () = cv at h ⊢
  have hne : ∀ (cm : Option (View × ValueCertificate × ViewValue))
      (nv : Option (View × ViewProof × Option (ValueCertificate × ViewValue))),
      (cm.map (fun x => (x.1 + 1, HotStuffBlock.entryCommit x.2.1))).filter
          (fun e => decide (e.1 > cv)) = none →
      (nv.map (fun x => (x.1 + 1, HotStuffBlock.entryViewChange x.2.1))).filter
          (fun e => decide (e.1 > cv)) = none →
      (none <|> none <|> ne.filter (fun e => decide (e.1 > cv))) = some (w, p) →
      cv < w ∧ ((∃ v c val, cm = some (v, c, val) ∧ w = v + 1) ∨
        (∃ v vp pl, nv = some (v, vp, pl) ∧ w = v + 1 ∧
          enteredPayload q.first.first
            ((cm.map (fun x => (x.1 + 1, HotStuffBlock.entryCommit x.2.1))).filter
              (fun e => decide (e.1 > cv)))
            ((nv.map (fun x => (x.1 + 1, HotStuffBlock.entryViewChange x.2.1))).filter
              (fun e => decide (e.1 > cv)))
            (ne.filter (fun e => decide (e.1 > cv))) nv = pl) ∨
        (ne = some (w, p) ∧
          enteredPayload q.first.first
            ((cm.map (fun x => (x.1 + 1, HotStuffBlock.entryCommit x.2.1))).filter
              (fun e => decide (e.1 > cv)))
            ((nv.map (fun x => (x.1 + 1, HotStuffBlock.entryViewChange x.2.1))).filter
              (fun e => decide (e.1 > cv)))
            (ne.filter (fun e => decide (e.1 > cv))) nv =
          match HotStuffBlock.decodeEntry p with
          | some (.viewChange vc) =>
            if w = 0 then none else (q.first.first.highQCOf (w-1) vc ()).bind id
          | some (.commit c) => (q.first.first.checkCertificate c ()).map fun val => (c, val)
          | _ => none)) := by
    intro cm nv h1 h2 h
    rw [h1, h2]
    rcases ne with _ | ⟨w0, p0⟩
    · simp at h
    · by_cases hlt : w0 > cv
      · have hf : Option.filter (fun e : View × ViewProof => decide (e.1 > cv)) (some (w0, p0)) =
            some (w0, p0) := by simp [Option.filter, hlt]
        rw [hf] at h ⊢
        have e : (w0, p0) = (w, p) := Option.some.inj h
        cases e
        exact ⟨hlt, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · simp [Option.filter, hlt] at h
  rcases cm with _ | ⟨v, c, val⟩
  · rcases nv with _ | ⟨v, vp, pl⟩
    · exact hne none none rfl rfl h
    · by_cases hlt : v + 1 > cv
      · have hf : Option.filter (fun e : View × ViewProof => decide (e.1 > cv))
            (Option.map (fun x => (x.1 + 1, HotStuffBlock.entryViewChange x.2.1)) (some (v, vp, pl))) =
            some (v + 1, HotStuffBlock.entryViewChange vp) := by simp [Option.filter, hlt]
        rw [hf] at h ⊢
        have e : (v + 1, HotStuffBlock.entryViewChange vp) = (w, p) := Option.some.inj h
        cases e
        exact ⟨hlt, Or.inr (Or.inl ⟨v, vp, pl, rfl, rfl, rfl⟩)⟩
      · exact hne none _ rfl (by simp [Option.filter, hlt]) (by simpa [Option.filter, hlt] using h)
  · by_cases hlt : v + 1 > cv
    · have hf : Option.filter (fun e : View × ViewProof => decide (e.1 > cv))
          (Option.map (fun x => (x.1 + 1, HotStuffBlock.entryCommit x.2.1)) (some (v, c, val))) =
          some (v + 1, HotStuffBlock.entryCommit c) := by simp [Option.filter, hlt]
      rw [hf] at h
      have e : (v + 1, HotStuffBlock.entryCommit c) = (w, p) := Option.some.inj h
      cases e
      exact ⟨hlt, Or.inl ⟨v, c, val, rfl, rfl⟩⟩
    · rcases nv with _ | ⟨v', vp, pl⟩
      · exact hne _ none (by simp [Option.filter, hlt]) rfl (by simpa [Option.filter, hlt] using h)
      · by_cases hlt' : v' + 1 > cv
        · have hf0 : Option.filter (fun e : View × ViewProof => decide (e.1 > cv))
              (Option.map (fun x => (x.1 + 1, HotStuffBlock.entryCommit x.2.1)) (some (v, c, val))) =
              none := by simp [Option.filter, hlt]
          have hf : Option.filter (fun e : View × ViewProof => decide (e.1 > cv))
              (Option.map (fun x => (x.1 + 1, HotStuffBlock.entryViewChange x.2.1))
                (some (v', vp, pl))) =
              some (v' + 1, HotStuffBlock.entryViewChange vp) := by simp [Option.filter, hlt']
          rw [hf0, hf] at h ⊢
          have e : (v' + 1, HotStuffBlock.entryViewChange vp) = (w, p) := Option.some.inj h
          cases e
          exact ⟨hlt', Or.inr (Or.inl ⟨v', vp, pl, rfl, rfl, rfl⟩)⟩
        · exact hne _ _ (by simp [Option.filter, hlt]) (by simp [Option.filter, hlt'])
            (by simpa [Option.filter, hlt, hlt'] using h)

def HighQCOfComplete {P : Type} (pcall : AbstractChain.PrivateCall P)
    (S : AbstractChain.State P) : Prop :=
  ∀ w p vc, pcall.checkEntry S.extra.priv w p = true →
    HotStuffBlock.decodeEntry p = some (.viewChange vc) →
    (pcall.highQCOf S.extra.priv (w - 1) vc).isSome = true

theorem highQCOfComplete_of {P : Type} {pcall : AbstractChain.PrivateCall P}
    {S : AbstractChain.State P} {id : NodeID} {evt : Event} {q : ChainAPI.Query}
    (hch : AbstractChain.QueryValid pcall S id evt q) : HighQCOfComplete pcall S := by
  intro w p vc hc hd
  rw [← (hch.2.2.2.1.1 (w - 1) vc).1]
  exact hch.2.2.2.1.2 w p vc hc hd

theorem entered_core {P : Type} (pcall : AbstractChain.PrivateCall P) (S : AbstractChain.State P)
    {id : NodeID} {evt : Event} {nd : AbstractChain.Node} (hn : HonestNode S.nodes id nd)
    {M CS : Type} (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message3 M CS CL))
    (q : Query3) (chk : ReplicatedLogServiceAPI.CheckQ) (hch : AbstractChain.QueryValid pcall S id evt q.first.first)
    {w : View} {p : ViewProof}
    (he : (readings wf codec evt q chk).entered = some (w, p)) (hw : 1 ≤ w) :
    q.first.second.curView () < w ∧
    ((∃ c val, ((readings wf codec evt q chk).committed = some (w - 1, c, val) ∨
        (readings wf codec evt q chk).enteredQC = some (c, val)) ∧ c.view = w - 1) ∨
     (∃ pl, (readings wf codec evt q chk).enteredQC = pl ∧
        AbstractChain.FreshPayload S.nodes (w - 1) (pl.map Prod.fst) ∧
        ∀ c val, pl = some (c, val) → pcall.checkAny S.extra.priv c = some val)) := by
  have hHQ := highQCOfComplete_of hch
  obtain ⟨hlt, arms⟩ := entry_arms wf codec evt q chk he
  refine ⟨hlt, ?_⟩
  have hv := hch.1 nd hn
  have hvc : ∀ v vp pl, pcall.highQCOf S.extra.priv v vp = some pl → w = v + 1 →
      (readings wf codec evt q chk).enteredQC = pl →
      (∃ pl, (readings wf codec evt q chk).enteredQC = pl ∧
        AbstractChain.FreshPayload S.nodes (w - 1) (pl.map Prod.fst) ∧
        ∀ c val, pl = some (c, val) → pcall.checkAny S.extra.priv c = some val) := by
    intro v vp pl hhq hwv hpl
    have hok := hch.2.2.2.1.1 v vp
    have e : q.first.first.highQCOf v vp () = some pl := hok.1.trans hhq
    obtain ⟨-, hf, hany⟩ := hok.2 (by rw [e]; rfl)
    rw [e] at hf hany
    refine ⟨pl, hpl, ?_, fun c val h => hany c val (by rw [h])⟩
    rw [hwv, Nat.add_sub_cancel]; exact hf
  rcases arms with ⟨v, c, val, hc, rfl⟩ | ⟨v, vp, pl, hnv, rfl, hpl⟩ | ⟨hne, hpl⟩
  · obtain ⟨-, hcv, -⟩ := (hv.1 _).2 v c val hc
    rw [Nat.add_sub_cancel]
    exact Or.inl ⟨c, val, Or.inl hc, hcv⟩
  · obtain ⟨-, -, hhq⟩ := (hv.2.2.2.2.1 _).2 v vp pl hnv
    exact Or.inr (hvc v vp pl hhq rfl hpl)
  · obtain ⟨-, hck, -⟩ := (hv.2.2.2.1 _).2 w p hne
    have hJ := hch.2.2.2.2.2.1 w p hck
    unfold AbstractChain.EntryJustified at hJ
    cases hd : HotStuffBlock.decodeEntry p with
    | none => rw [hd] at hJ; exact hJ.elim
    | some e =>
      rw [hd] at hJ hpl
      cases e with
      | genesis => dsimp only at hJ; rw [hJ] at hw; exact absurd hw (by decide)
      | commit c =>
        dsimp only at hJ hpl
        obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1
          (hch.2.2.2.2.2.2.2.2 w p c hck hd)
        have hany := (hch.2.2.2.2.1.2.2.2 c val hval).1
        have hcc : q.first.first.checkCertificate c () = some val := (hch.2.1 c).trans hany
        rw [hcc] at hpl
        exact Or.inl ⟨c, val, Or.inr hpl, hJ.2.1⟩
      | viewChange vc =>
        dsimp only at hJ hpl
        rw [if_neg (fun h0 => by rw [h0] at hw; exact absurd hw (by decide))] at hpl
        obtain ⟨pl, hpl0⟩ := Option.isSome_iff_exists.1 (hHQ w p vc hck hd)
        have e : q.first.first.highQCOf (w - 1) vc () = some pl :=
          (hch.2.2.2.1.1 (w - 1) vc).1.trans hpl0
        rw [e] at hpl
        exact Or.inr (hvc (w - 1) vc pl hpl0 (Nat.sub_add_cancel hw).symm hpl)

section CS
open AbstractChainState EntryFresh

theorem learnQC_self (n : AbstractChainState.Node) (cv : QC) : PrepAt cv.1.view (learnQC n cv) := by
  obtain ⟨p', hp', hle, -⟩ := QcLedger.learnQC_prep n cv
  exact ⟨p', hp', hle⟩

theorem applyContext_pa_enteredQC (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    (cv : QC) (h : ctx.enteredQC () = some cv) : PrepAt cv.1.view (applyContext n ctx) := by
  unfold applyContext
  dsimp only
  rw [h]
  exact applyOpt_pa _ enter_pa _ _ (learnQC_self _ _)

theorem applyContext_pa_committed (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    (c : View × QC) (h : ctx.committed () = some c) : PrepAt c.2.1.view (applyContext n ctx) := by
  unfold applyContext
  dsimp only
  rw [h]
  exact applyOpt_pa _ enter_pa _ _ (applyOpt_pa _ learnQC_pa _ _
    (learnCommit_pa _ _ (learnLock_pa _ _ (learnQC_self _ _))))

theorem nextNode_rise_pa {Private Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ id ctx l) {v : View}
    (h : PrepAt v (applyContext nd ctx))
    (hne : (AbstractChainState.nextNode pcall crypto st tr id nd).curView ≠ nd.curView) :
    PrepAt v (AbstractChainState.nextNode pcall crypto st tr id nd) := by
  unfold AbstractChainState.nextNode at hne ⊢
  rw [hb] at hne ⊢
  dsimp only at hne ⊢
  rw [if_pos rfl] at hne ⊢
  unfold AbstractChainState.nextNodeLocal at hne ⊢
  rw [hb] at hne ⊢
  cases l with
  | timeout t =>
    dsimp only at hne ⊢
    by_cases hc : t > st.time ∨ nd = initNode
    · rw [if_pos hc] at hne; exact absurd rfl hne
    · rw [if_neg hc]
      unfold timeoutNode
      split <;> first
        | exact pa_of_prep rfl (fetchedNode_pa _ _ _ (retarget_pa _ (pa_of_prep rfl h)))
        | exact fetchedNode_pa _ _ _ (retarget_pa _ (pa_of_prep rfl h))
  | interrupt =>
    dsimp only
    split <;> first
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (pa_of_prep rfl h)))
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (pa_of_prep rfl h))))
  | message a b c d =>
    dsimp only
    split <;> first
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (pa_of_prep rfl h)))
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (pa_of_prep rfl h))))

end CS

variable {M CS P1 P2 Nonce : Type}

section step
open EntryFresh

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem entryFreshEnter_of (hqv : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) :
    EntryFreshEnter wf pcall0 crypto codec st tr qy := by
  intro id N N' hN hN' e2 hne hu
  rcases hb : (JoinStep.csTr wf crypto codec st tr qy).base with ⟨g⟩ | ⟨d, ctx, l⟩
  · exfalso; apply hne; rw [e2]; unfold AbstractChainState.nextNode; rw [hb]
  by_cases hd : id = d
  swap
  · exfalso; apply hne; rw [e2]; unfold AbstractChainState.nextNode; rw [hb]; simp [hd]
  subst hd
  have hne' : (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) id N.first.second).curView ≠
      N.first.second.curView := by rw [← e2]; exact hne
  obtain ⟨w, p, hent, hcur⟩ : ∃ w p, ctx.entered () = some (w, p) ∧
      N'.first.second.curView = w := by
    rcases FailureBound.nextNode_cvce (csPC pcall0 codec) crypto (csSt st)
        (JoinStep.csTr wf crypto codec st tr qy) id N.first.second with h | ⟨ctx', l2, hb', h⟩
    · exact absurd (congrArg Prod.fst h) hne'
    · rw [hb] at hb'
      cases hb'
      have hc := congrArg Prod.fst h
      simp only [FailureBound.cvce] at hc
      rw [← e2] at hc
      cases hE : ctx.entered () with
      | none => rw [hE] at hc; exact absurd hc hne
      | some wp =>
        rw [hE] at hc
        change N'.first.second.curView = (AbstractChainState.enter N.first.second wp).curView at hc
        refine ⟨wp.1, wp.2, rfl, ?_⟩
        rw [hc]
        unfold AbstractChainState.enter at hc ⊢
        by_cases hgt : wp.1 > N.first.second.curView
        · rw [if_pos hgt]
        · rw [if_neg hgt] at hc; exact absurd hc hne
  obtain ⟨q, trctx, l', rfl, htb, hctx⟩ :=
    EntryArms2.cs_ctx wf pcall0 crypto codec st tr _ hqv hN hb
  have hE' : (readings wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered =
      some (w, p) := by rw [hctx] at hent; exact hent
  have hqv1 := hqv
  unfold LiveRef.StepQueryValid at hqv1
  have hQ := hqv1.1.2 q rfl
  rw [htb] at hQ
  have hch := hQ.1.1
  rw [← htb] at hch
  have hw : 1 ≤ w := by rw [← hcur]; exact hu
  have hpa : ∀ v, PrepAt v (AbstractChainState.applyContext N.first.second ctx) →
      PrepAt v N'.first.second := fun v hv => by
    rw [e2]; exact nextNode_rise_pa _ _ _ _ _ _ _ _ hb hv hne'
  obtain ⟨-, hcore⟩ := entered_core _ _ (honest_nodes1 (honest_nodes1 hN)) wf codec q trctx.checkRequest hch hE' hw
  rw [hcur]
  rcases hcore with ⟨c, val, hcq, hcv⟩ | ⟨pl, hpl, hf, -⟩
  · left
    rw [← hcv]
    apply hpa
    rcases hcq with h | h
    · exact applyContext_pa_committed _ ctx (w - 1, c, val) (by rw [hctx]; exact h)
    · exact applyContext_pa_enteredQC _ ctx (c, val) (by rw [hctx]; exact h)
  · right
    refine ⟨pl.map Prod.fst, freshPayload_next wf pcall0 crypto codec st tr _ _ _ hf, ?_⟩
    intro cv e
    obtain ⟨⟨c, val⟩, rfl, rfl⟩ := EntryArms2.map_some _ _ _ e
    exact hpa _ (applyContext_pa_enteredQC _ ctx (c, val) (by rw [hctx]; exact hpl))

end step

theorem pview_of_entered {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message3 M CS CL)) (evt : Event) (q : Query3) (chk : ReplicatedLogServiceAPI.CheckQ) {w : View} {p : ViewProof}
    (h : (readings wf codec evt q chk).entered = some (w, p)) : (readings wf codec evt q chk).pview = w := by
  have e : (readings wf codec evt q chk).pview = match (readings wf codec evt q chk).entered with
      | some (v, _) => v
      | none => q.first.second.curView () := rfl
  rw [e, h]

theorem pview_of_none {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message3 M CS CL)) (evt : Event) (q : Query3) (chk : ReplicatedLogServiceAPI.CheckQ)
    (h : (readings wf codec evt q chk).entered = none) :
    (readings wf codec evt q chk).pview = q.first.second.curView () := by
  have e : (readings wf codec evt q chk).pview = match (readings wf codec evt q chk).entered with
      | some (v, _) => v
      | none => q.first.second.curView () := rfl
  rw [e, h]

theorem higher_left (a b : Option (ValueCertificate × ViewValue)) (x : ValueCertificate × ViewValue)
    (h : a = some x) : ∃ y, higher a b = some y ∧ x.1.view ≤ y.1.view := by
  subst h
  cases b with
  | none => exact ⟨x, rfl, Nat.le_refl _⟩
  | some y =>
    unfold higher
    by_cases hy : y.1.view > x.1.view
    · exact ⟨y, by simp [hy], Nat.le_of_lt hy⟩
    · exact ⟨x, by simp [hy], Nat.le_refl _⟩

theorem higher_right (a b : Option (ValueCertificate × ViewValue)) (x : ValueCertificate × ViewValue)
    (h : b = some x) : ∃ y, higher a b = some y ∧ x.1.view ≤ y.1.view := by
  subst h
  cases a with
  | none => exact ⟨x, rfl, Nat.le_refl _⟩
  | some y =>
    unfold higher
    by_cases hy : x.1.view > y.1.view
    · exact ⟨x, by simp [hy], Nat.le_refl _⟩
    · exact ⟨y, by simp [hy], Nat.le_of_not_gt hy⟩

theorem higher_left' (a b : Option (ValueCertificate × ViewValue)) (v : View)
    (h : ∃ x, a = some x ∧ v ≤ x.1.view) : ∃ y, higher a b = some y ∧ v ≤ y.1.view := by
  obtain ⟨x, hx, hv⟩ := h
  obtain ⟨y, hy, hle⟩ := higher_left a b x hx
  exact ⟨y, hy, Nat.le_trans hv hle⟩

theorem higher_right' (a b : Option (ValueCertificate × ViewValue)) (v : View)
    (h : ∃ x, b = some x ∧ v ≤ x.1.view) : ∃ y, higher a b = some y ∧ v ≤ y.1.view := by
  obtain ⟨x, hx, hv⟩ := h
  obtain ⟨y, hy, hle⟩ := higher_right a b x hx
  exact ⟨y, hy, Nat.le_trans hv hle⟩

theorem map_higher_right (a b : Option (ValueCertificate × ViewValue))
    (x : ValueCertificate × ViewValue) (h : b = some x) :
    ∃ c', (higher a b).map Prod.fst = some c' ∧ x.1.view ≤ c'.view := by
  obtain ⟨y, hy, hle⟩ := higher_right a b x h
  exact ⟨y.1, by rw [hy]; rfl, hle⟩

theorem below_some (w : View) (x : ValueCertificate × ViewValue) (h : x.1.view < w) :
    below w (some x) = some x := by
  simp [below, Option.filter, h]

section arm
open EntryFresh

theorem entryArm (wf : Runtime.Message → Bool) {st : State P1 P2} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} {evt : Event}
    {d : NodeID} {n : Node} {q : Query} {chk : ReplicatedLogServiceAPI.CheckQ} (hn : HonestNode st.nodes d n)
    (hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt q.first.first)
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second n.first.second)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (hcur : (readings wf codec evt q chk).pview ≠ n.first.second.curView)
    (htop : ∀ u', (readings wf codec evt q chk).pview < u' →
      ¬ AbstractChain.SomeEntered (chainSt st).nodes u')
    (hcert : (chainSt st).extra.certified (readings wf codec evt q chk).pview = none)
    (hu : 1 ≤ (readings wf codec evt q chk).pview) :
    (∃ h, (readings wf codec evt q chk).highQC = some h ∧
      (readings wf codec evt q chk).pview - 1 ≤ h.1.view) ∨
    AbstractChain.FreshPayload (chainSt st).nodes ((readings wf codec evt q chk).pview - 1)
      ((readings wf codec evt q chk).highQC.map Prod.fst) := by
  cases hE : (readings wf codec evt q chk).entered with
  | none => exact absurd (by rw [pview_of_none wf codec evt q chk hE]; exact hcs.1) hcur
  | some wp =>
  obtain ⟨w, p⟩ := wp
  have hpv := pview_of_entered wf codec evt q chk hE
  rw [hpv] at hcert hu htop ⊢
  obtain ⟨-, hcore⟩ := entered_core _ _ (honest_nodes1 (honest_nodes1 hn)) wf codec q chk hch hE hu
  have hH : (readings wf codec evt q chk).highQC =
      higher (higher (higher (higher
        (below (readings wf codec evt q chk).pview (q.first.second.prepareQC ()))
        (below (readings wf codec evt q chk).pview (certOf (readings wf codec evt q chk).prepared)))
        (below (readings wf codec evt q chk).pview (certOf (readings wf codec evt q chk).precommitted)))
        (below (readings wf codec evt q chk).pview (certOf (readings wf codec evt q chk).committed)))
        (below (readings wf codec evt q chk).pview (readings wf codec evt q chk).enteredQC) := rfl
  rw [hpv] at hH
  have hlt : w - 1 < w := Nat.sub_lt hu Nat.one_pos
  rcases hcore with ⟨c, val, hcq, hcv⟩ | ⟨pl, hpl, hf, hany⟩
  · left
    rw [hH]
    rcases hcq with h | h
    · refine higher_left' _ _ _ (higher_right' _ _ _ ⟨(c, val), ?_, Nat.le_of_eq hcv.symm⟩)
      rw [h]; exact below_some w (c, val) (by rw [hcv]; exact hlt)
    · refine higher_right' _ _ _ ⟨(c, val), ?_, Nat.le_of_eq hcv.symm⟩
      rw [h]; exact below_some w (c, val) (by rw [hcv]; exact hlt)
  · right
    refine SendCovers.freshPayload_mono _ _ _ _ ?_ hf
    intro c hc
    obtain ⟨⟨c0, val⟩, rfl, rfl⟩ := EntryArms2.map_some _ _ _ hc
    have hck := hany c0 val rfl
    obtain ⟨hbs, hcv⟩ := (hch.2.2.2.2.1.1 c0 val hck)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hbs
    have hc0 : (chainSt st).extra.certified c0.view = some b := by rw [hcv, hb]
    obtain ⟨id, n1, pay, hn1, hvt, -, -⟩ := hC c0.view b hc0
    have hent : AbstractChain.SomeEntered (chainSt st).nodes c0.view :=
      ⟨id, n1, hn1, hV id n1 c0.view hn1 hvt⟩
    have hle : c0.view ≤ w := Nat.le_of_not_lt (fun h => htop _ h hent)
    have hne : c0.view ≠ w := fun e => by rw [e] at hc0; rw [hc0] at hcert; cases hcert
    have hE2 : below w (readings wf codec evt q chk).enteredQC = some (c0, val) := by
      rw [hpl]; exact below_some w (c0, val) (Nat.lt_of_le_of_ne hle hne)
    rw [hH]
    exact map_higher_right _ _ (c0, val) hE2

end arm

section reduce
open EntryFresh LiveClosedLS LiveCtxCore LiveCtxStep LiveCtxLinks VotedStored SendCovers

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem newSendFresh_of3
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hinv : Invar wf pcall0 crypto codec st)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (hVS : SrcPickOf2.VotedSentHL st) (hEF : EntryFreshLS st) :
    NewSendFresh wf pcall0 crypto codec st tr qy := by
  intro u v pf p htop h0 h1 hd hu
  obtain ⟨d, n, q, trctx, l0, hn, hq, htb, hled, hch, hcs, hpv, hprop, hhq⟩ :=
    newSend_readings wf pcall0 crypto codec st tr qy hqv h0 h1
  rw [hhq p hd]
  have htop0 : ∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u' :=
    fun u' hlt he => htop u' hlt (someEntered_next wf pcall0 crypto codec st tr qy u' he)
  suffices hR : (∃ h, (rd wf crypto codec tr q trctx.checkRequest).highQC = some h ∧ u - 1 ≤ h.1.view) ∨
      AbstractChain.FreshPayload (chainSt st).nodes (u - 1)
        ((rd wf crypto codec tr q trctx.checkRequest).highQC.map Prod.fst) by
    rcases hR with ⟨h, hh, hle⟩ | hf
    · exact Or.inl ⟨h.1, by rw [hh]; rfl, hle⟩
    · exact Or.inr (freshPayload_next wf pcall0 crypto codec st tr qy _ _ hf)
  have hsent := CertifiedSentInv.certifiedSentAt_of st u hC (hVS u hled)
  by_cases hcur : (rd wf crypto codec tr q trctx.checkRequest).pview = n.first.second.curView
  · have hinvN := (hinv.2.2.2 d n hn).1
    have hbel : QcLedger.SrcQcBelow (rd wf crypto codec tr q trctx.checkRequest) n.first.second :=
      QcLedgerStep.srcQcBelow_of_top (chpc := chainPC pcall0 codec) _ _ hinvN.2.prepareQC hC hV
        (by rw [← hpv]; exact htop0) (by rw [← hpv]; exact hsent) (by rw [← hpv]; exact h0)
    have hge := SrcPickOf.highQC_ge wf codec _ q trctx.checkRequest n.first.second hcs
    rcases hEF d n hn u hu (by rw [← hcur, ← hpv]) with ⟨q0, hq0, hle⟩ | ⟨c, hfc, hcov⟩
    · obtain ⟨h, hh, hle'⟩ := hge q0 hq0 (hbel q0 hq0)
      exact Or.inl ⟨h, hh, Nat.le_trans hle hle'⟩
    · right
      refine freshPayload_mono _ _ c _ ?_ hfc
      intro cv hcv
      obtain ⟨q0, hq0, hle⟩ := hcov cv hcv
      obtain ⟨h, hh, hle'⟩ := hge q0 hq0 (hbel q0 hq0)
      exact ⟨h.1, by rw [hh]; rfl, Nat.le_trans hle hle'⟩
  · have hcert : (chainSt st).extra.certified (rd wf crypto codec tr q trctx.checkRequest).pview = none := by
      rw [← hpv]
      cases e : (chainSt st).extra.certified u with
      | none => rfl
      | some b => exact absurd h0 (hsent (by rw [e]; rfl))
    have := entryArm wf hn hch hcs hC hV hcur (by rw [← hpv]; exact htop0) hcert
      (by rw [← hpv]; exact hu)
    rw [← hpv] at this
    exact this

theorem sendFreshTop_next3
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hinv : Invar wf pcall0 crypto codec st)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (hVS : SrcPickOf2.VotedSentHL st) (hEF : EntryFreshLS st)
    (h : SendFreshTop st) :
    SendFreshTop (nextState wf pcall0 crypto codec st tr qy) :=
  sendFreshTop_next wf pcall0 crypto codec st tr qy h
    (newSendFresh_of3 wf pcall0 crypto codec st tr qy hqv hinv hC hV hVS hEF)

theorem entryFreshLS_next3 (hqv : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : EntryFreshLS st) :
    EntryFreshLS (nextState wf pcall0 crypto codec st tr qy) :=
  entryFreshLS_next wf pcall0 crypto codec st tr qy h
    (entryFreshEnter_of wf pcall0 crypto codec st tr qy hqv)

end reduce

end EntryFresh3
end HotStuffLogServiceRestriction
