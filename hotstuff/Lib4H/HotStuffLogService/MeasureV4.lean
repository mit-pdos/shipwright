import Lib4H.HotStuffLogService.ExecKey
import Lib4H.HotStuffLogService.MeasureV3

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace MeasureV4

open Measure MeasureV2 AheadCount LiveCommitSend MeasureV3

variable {M CS P1 P2 Nonce : Type}

section Pure

variable (wf : Runtime.Message → Bool) (size : NodeID)

theorem batch_passes (s : NodeID) (t : ProtocolDefinitions.Counter) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (c : ExecKey.Cnts),
    c s ≤ t → t < (ExecKey.batchRun wf size c cvs).1 s →
      (s, t) ∈ (ExecKey.batchRun wf size c cvs).2 := by
  intro cvs
  induction cvs with
  | nil => intro c h1 h2; exact absurd h2 (Nat.not_lt.mpr h1)
  | cons cv cvs ih =>
    intro c h1 h2
    simp only [ExecKey.batchRun] at h2 ⊢
    by_cases hc : (decide (cv.src < size) && cv.cnt == c cv.src && wf cv.pay) = true
    · rw [if_pos hc] at h2 ⊢
      by_cases he : (s, t) = (cv.src, cv.cnt)
      · rw [he]; exact List.mem_cons.mpr (Or.inl rfl)
      · apply List.mem_cons_of_mem
        apply ih _ _ h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        by_cases hs : s = cv.src
        · subst hs
          rw [if_pos rfl]
          have hne : t ≠ cv.cnt := fun e => he (by rw [e])
          have h1' : cv.cnt ≤ t := by rw [hc.1.2]; exact h1
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1' (Ne.symm hne))
        · simp only [hs, if_false]; exact h1
    · rw [if_neg hc] at h2 ⊢
      exact ih c h1 h2

theorem canon_passes (L : Nat → Option ViewValue) (s : NodeID) (t : ProtocolDefinitions.Counter)
    (e : Nat) : ∀ h, e ≤ h → ExecKey.canonRun wf size L e s ≤ t →
      t < ExecKey.canonRun wf size L h s →
      ∃ j, e ≤ j ∧ j < h ∧ ExecKey.ExecAt wf size L j (s, t) := by
  intro h
  induction h with
  | zero =>
    intro he h1 h2
    have : e = 0 := by omega
    subst this; exact absurd h2 (Nat.not_lt.mpr h1)
  | succ h ih =>
    intro he h1 h2
    rcases Nat.lt_or_ge h e with hh | hh
    · have : e = h + 1 := by omega
      subst this; exact absurd h2 (Nat.not_lt.mpr h1)
    by_cases hlt : t < ExecKey.canonRun wf size L h s
    · obtain ⟨j, a, b, c⟩ := ih hh h1 hlt
      exact ⟨j, a, by omega, c⟩
    · refine ⟨h, hh, Nat.lt_succ_self _, ?_⟩
      have h2' : t < (ExecKey.slotRun wf size (ExecKey.canonRun wf size L h) (L h)).1 s := h2
      unfold ExecKey.ExecAt
      revert h2'
      cases L h with
      | none => intro h2'; exact absurd h2' hlt
      | some v =>
        cases v with
        | none => intro h2'; exact absurd h2' hlt
        | some w =>
          intro h2'
          simp only [ExecKey.slotRun] at h2' ⊢
          exact batch_passes wf size s t _ _ (Nat.not_lt.mp hlt) h2'

end Pure

section Defs

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID)

def AheadAtX (st : State P1 P2) (k0 k : RClientsAPI.Key) : Prop :=
  ∃ id n, HonestNode st.nodes id n ∧ k ∈ aheadOf n.second k0

def GoodSendX (st : State P1 P2) (k0 : RClientsAPI.Key) (u : View) : Prop :=
  ∃ val pf b k, (Ex st).send u = some (val, some pf) ∧ AbstractChain.blockOf val = some b ∧
    blockKey value b = some k ∧ ¬ ExecKey.ExecKey value wf size (Ex st) k ∧
    (k = k0 ∨ AheadAtX st k0 k)

def StaleSendX (st : State P1 P2) (k0 : RClientsAPI.Key) (u : View) : Prop :=
  baseC st ≤ u ∧ AbstractChain.HonestSend (Ex st) u ∧ ¬ GoodSendX value wf size st k0 u

noncomputable def staleCountX (st : State P1 P2) (k0 : RClientsAPI.Key) : Nat :=
  ((List.range (sendTop st)).filter fun u => decide (StaleSendX value wf size st k0 u)).length

noncomputable def weightX (ex : AbstractChain.ExtraState P1) (x : RClientsAPI.Key) : Nat :=
  if ExecKey.ExecKey value wf size ex x then 1 else 2

noncomputable def nodeSumX (ex : AbstractChain.ExtraState P1) (c : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : Nat :=
  ((aheadOf c k0).map (weightX value wf size ex)).sum

noncomputable def idSumX (st : State P1 P2) (k0 : RClientsAPI.Key) (id : NodeID) : Nat :=
  match nodeAt st id with
  | some n => nodeSumX value wf size (Ex st) n.second k0
  | none => 0

noncomputable def aheadSumX (st : State P1 P2) (k0 : RClientsAPI.Key) : Nat :=
  ((List.range st.nodes.length).map (idSumX value wf size st k0)).sum

def ExecKeptX (ex ex' : AbstractChain.ExtraState P1) : Prop :=
  ∀ k, ExecKey.ExecKey value wf size ex k → ExecKey.ExecKey value wf size ex' k

def HonestSendCanon (st : State P1 P2) : Prop :=
  ∀ u val pf b k, (Ex st).send u = some (val, some pf) → AbstractChain.blockOf val = some b →
    blockKey value b = some k → DecidedBlock (Ex st) b.height b →
    (∃ e, e ≤ b.height ∧ ExecKey.canonExpected value wf size (Ex st) e k.1 = k.2) ∧
    (ExecKey.canonExpected value wf size (Ex st) b.height k.1 = k.2 →
      ExecKey.ExecAt wf size (ExecKey.decLog value (Ex st)) b.height k)

def HonestSendOrigin (st : State P1 P2) : Prop :=
  ∀ u val pf b k, (Ex st).send u = some (val, some pf) → AbstractChain.blockOf val = some b →
    blockKey value b = some k → DecidedBlock (Ex st) b.height b →
    (∃ e, e ≤ b.height ∧ ExecKey.canonExpected value wf size (Ex st) e k.1 = k.2) ∧
    ∀ w, HotStuffBlock.valueOf b value = some w →
      k.1 < size ∧ wf (ClientValueCodec.decode w).pay = true

def AheadStepX (c c' : AbstractRClients.Node) (k0 : RClientsAPI.Key) : Prop :=
  (aheadOf c' k0).Sublist (aheadOf c k0)

def NodesStepX (st st' : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  st'.nodes.length = st.nodes.length ∧
  ∀ id n', nodeAt st' id = some n' → ∃ n, nodeAt st id = some n ∧ AheadStepX n.second n'.second k0

def LearnPhaseX (learn : State P1 P2 → Nat) (st st' : State P1 P2) (k0 : RClientsAPI.Key) :
    Prop :=
  (learn st = 0 → ∀ id n, HonestNode st.nodes id n → ∀ x, x ∈ aheadOf n.second k0 →
    ¬ ExecKey.ExecKey value wf size (Ex st) x) ∧
  (aheadSumX value wf size st' k0 = aheadSumX value wf size st k0 → learn st' ≤ learn st)

end Defs

section Lemmas

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem stale_lt_sendTopX {st : State P1 P2} {k0 : RClientsAPI.Key} (hf : SendsFiniteH st)
    {u : View} (h : StaleSendX value wf size st k0 u) : u < sendTop st :=
  Nat.lt_of_not_le fun hle => baseOf_spec hf u hle h.2.1

theorem execKey_of_canon_le {ex : AbstractChain.ExtraState P1} {k : RClientsAPI.Key} {e h : Nat}
    (he : e ≤ h) (heq : ExecKey.canonExpected value wf size ex e k.1 = k.2)
    (hslot : ExecKey.canonExpected value wf size ex h k.1 = k.2 →
      ExecKey.ExecAt wf size (ExecKey.decLog value ex) h k) :
    ExecKey.ExecKey value wf size ex k := by
  have hmono := ExecKey.canonRun_mono wf size (ExecKey.decLog value ex) k.1 he
  unfold ExecKey.canonExpected at heq hslot
  by_cases hq : ExecKey.canonRun wf size (ExecKey.decLog value ex) h k.1 = k.2
  · exact ⟨h, hslot hq⟩
  · have h3 : k.2 ≤ ExecKey.canonRun wf size (ExecKey.decLog value ex) h k.1 := by
      rw [← heq]; exact hmono
    obtain ⟨j, -, -, hj⟩ := canon_passes wf size (ExecKey.decLog value ex) k.1 k.2 e h he
      (Nat.le_of_eq heq) (Nat.lt_of_le_of_ne h3 (Ne.symm hq))
    exact ⟨j, hj⟩

theorem slot_exec_of_next {ex : AbstractChain.ExtraState P1} (hu : ExecKey.Uniq ex)
    (hnb : ExecKey.DecidedNonBatch value ex) {h : Nat} {b : HotStuffBlock.Block}
    {k : RClientsAPI.Key} (hd : DecidedBlock ex h b) (hk : blockKey value b = some k)
    (hok : ∀ w, HotStuffBlock.valueOf b value = some w →
      k.1 < size ∧ wf (ClientValueCodec.decode w).pay = true)
    (hnext : ExecKey.canonExpected value wf size ex h k.1 = k.2) :
    ExecKey.ExecAt wf size (ExecKey.decLog value ex) h k := by
  unfold blockKey HotStuffLogServiceImplementation.keyOf at hk
  cases hv : HotStuffBlock.valueOf b value with
  | none => rw [hv] at hk; cases hk
  | some w =>
    rw [hv] at hk
    have hkey : ClientValueCodec.keyOf (ClientValueCodec.decode w) = k := Option.some.inj hk
    have hlog : ExecKey.decLog value ex h = some (some w) := by
      unfold ExecKey.decLog; rw [ExecKey.decidedBlock_eq hu hd]; simp [hv]
    obtain ⟨hsz, hwf⟩ := hok w hv
    have hb := hnb h b w hd hv
    have hs : (ClientValueCodec.decode w).src = k.1 := congrArg Prod.fst hkey
    have hcnt : (ClientValueCodec.decode w).cnt = k.2 := congrArg Prod.snd hkey
    unfold ExecKey.ExecAt
    rw [hlog]
    simp only [ExecKey.slotRun, ClientValueCodec.decodeBatch, hb, Bool.false_eq_true, ite_false]
    rw [ExecKey.batchRun, ite_eq_left ?_]
    · rw [← hkey]; simp [ClientValueCodec.keyOf]
    · rw [hs]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨hsz, ?_⟩, hwf⟩
      rw [hcnt]; exact hnext.symm

theorem honestSendCanon_of {st : State P1 P2} (hu : ExecKey.Uniq (Ex st))
    (hnb : ExecKey.DecidedNonBatch value (Ex st)) (ho : HonestSendOrigin value wf size st) :
    HonestSendCanon value wf size st := by
  intro u val pf b k hs hb hk hd
  obtain ⟨he, hok⟩ := ho u val pf b k hs hb hk hd
  exact ⟨he, slot_exec_of_next hu hnb hd hk hok⟩

theorem honestSend_execKey {st : State P1 P2} (hsc : HonestSendCanon value wf size st)
    {u : View} {val pf b k} (hs : (Ex st).send u = some (val, some pf))
    (hb : AbstractChain.blockOf val = some b) (hk : blockKey value b = some k)
    (hd : DecidedBlock (Ex st) b.height b) : ExecKey.ExecKey value wf size (Ex st) k := by
  obtain ⟨⟨e, he, heq⟩, hslot⟩ := hsc u val pf b k hs hb hk hd
  exact execKey_of_canon_le he heq hslot

theorem commit_step_casesX {st st' : State P1 P2} (k0 : RClientsAPI.Key)
    (hk : CommitKept st st') (hf' : CommitsFinite st') (hlt : baseC st < baseC st')
    (hcc : CommitHitCommitted st') (hcp : CommittedPrecommitted (Ex st'))
    (hsafe : ChainSafe (Ex st')) (hps : PrecommittedSend st')
    (hsb : SendBeforeCommit st st') (hsk : SendsKept (Ex st) (Ex st'))
    (hsc : HonestSendCanon value wf size st') :
    ∃ u, baseC st ≤ u ∧ u < baseC st' ∧ CommittedSend st' u ∧
      ¬ StaleSendX value wf size st' k0 u ∧
      (StaleSendX value wf size st k0 u ∨
       ∃ k, ¬ ExecKey.ExecKey value wf size (Ex st) k ∧ ExecKey.ExecKey value wf size (Ex st') k ∧
         (k = k0 ∨ AheadAtX st k0 k)) := by
  obtain ⟨h1, h2, h3⟩ := baseC_change hk hf' hlt
  have hsub : baseC st' - 1 < baseC st' :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) Nat.one_pos
  refine ⟨baseC st' - 1, h1, hsub, h2,
    fun hs => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hs.1 hsub), ?_⟩
  by_cases hg : GoodSendX value wf size st k0 (baseC st' - 1)
  · right
    obtain ⟨val, pf, b, k, hs, hb, hkey, hnd, hor⟩ := hg
    obtain ⟨val', pf', b', hs', hb', hd⟩ := committedSend_decided hcc hcp hsafe hps h2
    rw [hsk _ _ hs] at hs'
    cases hs'
    rw [hb] at hb'
    cases hb'
    exact ⟨k, hnd, honestSend_execKey hsc (hsk _ _ hs) hb hkey hd, hor⟩
  · left
    exact ⟨h1, hsb _ h3 h2, hg⟩

theorem weightX_pos (ex : AbstractChain.ExtraState P1) (x : RClientsAPI.Key) :
    0 < weightX value wf size ex x := by
  unfold weightX; split <;> omega

theorem weightX_le {ex ex' : AbstractChain.ExtraState P1} (hd : ExecKeptX value wf size ex ex')
    (x : RClientsAPI.Key) : weightX value wf size ex' x ≤ weightX value wf size ex x := by
  unfold weightX
  by_cases a : ExecKey.ExecKey value wf size ex' x <;>
    by_cases c0 : ExecKey.ExecKey value wf size ex x <;>
    simp only [a, c0, ite_true, ite_false] <;>
    first | omega | exact absurd (hd _ c0) a

theorem weightX_lt_of_exec {ex ex' : AbstractChain.ExtraState P1} {x : RClientsAPI.Key}
    (hn : ¬ ExecKey.ExecKey value wf size ex x) (hy : ExecKey.ExecKey value wf size ex' x) :
    weightX value wf size ex' x < weightX value wf size ex x := by
  unfold weightX
  rw [if_neg hn, if_pos hy]
  omega

theorem execKept_next (wf' : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf' pcall0 crypto codec st)
    (hdown : LiveClosedLS.DecidedDownClosed (Ex st)) :
    ExecKeptX value wf size (Ex st) (Ex (nextState wf' pcall0 crypto codec st tr qy)) :=
  fun _ hk => ExecKey.execKey_next value wf size wf' pcall0 crypto codec st tr qy hinv hdown hk

theorem sum_map_lt_of_sublist_len {α : Type} {l' l : List α} (h : l'.Sublist l)
    (f' f : α → Nat) (hle : ∀ x, f' x ≤ f x) (hpos : ∀ x, 0 < f x)
    (hlen : l'.length < l.length) : (l'.map f').sum < (l.map f).sum := by
  induction h with
  | slnil => simp at hlen
  | cons a hs _ =>
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le_of_sublist hs f' f hle
    have := hpos a
    omega
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hlen ⊢
    have := ih (by omega); have := hle a; omega

theorem nodeSumX_le {ex ex' : AbstractChain.ExtraState P1} {c c' : AbstractRClients.Node}
    {k0 : RClientsAPI.Key} (hd : ExecKeptX value wf size ex ex') (hs : AheadStepX c c' k0) :
    nodeSumX value wf size ex' c' k0 ≤ nodeSumX value wf size ex c k0 :=
  sum_map_le_of_sublist hs _ _ (weightX_le hd)

theorem nodeSumX_lt {ex ex' : AbstractChain.ExtraState P1} {c c' : AbstractRClients.Node}
    {k0 x : RClientsAPI.Key} (hd : ExecKeptX value wf size ex ex') (hs : AheadStepX c c' k0)
    (hx : x ∈ aheadOf c k0)
    (hcase : (¬ ExecKey.ExecKey value wf size ex x ∧ ExecKey.ExecKey value wf size ex' x) ∨
      x ∉ aheadOf c' k0) :
    nodeSumX value wf size ex' c' k0 < nodeSumX value wf size ex c k0 := by
  rcases hcase with ⟨hn, hy⟩ | hgone
  · exact sum_map_lt_of_sublist hs _ _ (weightX_le hd) hx (weightX_lt_of_exec hn hy)
  · refine sum_map_lt_of_sublist_len hs _ _ (weightX_le hd) (weightX_pos ex) ?_
    rcases Nat.lt_or_ge (aheadOf c' k0).length (aheadOf c k0).length with hl | hl
    · exact hl
    · have he := hs.eq_of_length (Nat.le_antisymm hs.length_le hl)
      rw [he] at hgone
      exact absurd hx hgone

theorem idSumX_le {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hd : ExecKeptX value wf size (Ex st) (Ex st')) (hns : NodesStepX st st' k0)
    (id : NodeID) : idSumX value wf size st' k0 id ≤ idSumX value wf size st k0 id := by
  unfold idSumX
  cases h' : nodeAt st' id with
  | none => exact Nat.zero_le _
  | some n' =>
    obtain ⟨n, hn, hs⟩ := hns.2 id n' h'
    rw [hn]
    exact nodeSumX_le hd hs

theorem aheadSumX_le {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hd : ExecKeptX value wf size (Ex st) (Ex st')) (hns : NodesStepX st st' k0) :
    aheadSumX value wf size st' k0 ≤ aheadSumX value wf size st k0 := by
  unfold aheadSumX
  rw [hns.1]
  exact sum_map_le_of_sublist (List.Sublist.refl _) _ _ (idSumX_le hd hns)

theorem aheadSumX_lt {st st' : State P1 P2} {k0 x : RClientsAPI.Key}
    (hd : ExecKeptX value wf size (Ex st) (Ex st')) (hns : NodesStepX st st' k0)
    {id : NodeID} {n n' : Node} (hid : id < st.nodes.length) (hn : nodeAt st id = some n)
    (hn' : nodeAt st' id = some n') (hx : x ∈ aheadOf n.second k0)
    (hcase : (¬ ExecKey.ExecKey value wf size (Ex st) x ∧
      ExecKey.ExecKey value wf size (Ex st') x) ∨ x ∉ aheadOf n'.second k0) :
    aheadSumX value wf size st' k0 < aheadSumX value wf size st k0 := by
  unfold aheadSumX
  rw [hns.1]
  refine sum_map_lt_of_sublist (List.Sublist.refl _) _ _ (idSumX_le hd hns)
    (List.mem_range.mpr hid) ?_
  obtain ⟨m, hm, hs⟩ := hns.2 id n' hn'
  rw [hn] at hm
  cases hm
  unfold idSumX
  rw [hn, hn']
  exact nodeSumX_lt hd hs hx hcase

end Lemmas

end MeasureV4

end HotStuffLogServiceRestriction
