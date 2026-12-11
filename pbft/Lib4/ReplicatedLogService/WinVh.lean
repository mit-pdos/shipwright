import Lib4.ReplicatedLogService.WinRound4

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow (dueBoundOf)
open CoreKept

set_option linter.unnecessarySeqFocus false

namespace ReplicatedLogServiceRestriction

private theorem rframe_core {P1 P2 P4 : Type} {st st' : State P1 P2 P4}
    (h : RFrame st st') :
    CoreSH.RFrame (lsView st) (lsView st') (gLeader st) (gLeader st') :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem ansH_spec {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (hLOk : LOk st) (hA : AnsHAny st h) : AnsHIs st h (ansH st h) := by
  exact CoreSH.ansH_spec (lsView st) (gLeader st) h hA

private theorem dAns_spec {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) (s : Nat)
    (hA : DAnsAny pcall0 codec st h s) : DAnsIs pcall0 codec st h s
      (dAns pcall0 codec st h s) := by
  exact CoreSH.dAns_spec (lsView st) (DecOk pcall0 codec st) h s hA

private theorem rFrame_rb {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : RFrame st st') : rb st' = rb st := by
  exact CoreSH.rFrame_rb _ _ _ _ (rframe_core h)

private theorem rFrame_cm {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : RFrame st st') : cm st' = cm st := by
  exact CoreSH.rFrame_cm _ _ _ _ (rframe_core h)

private theorem minIf_le_n (fa : Finset Nat) (n : Nat) :
    (if fa ≠ ∅ then min2 (gMin fa) n else n) ≤ n := by
  split_ifs
  · exact gsh_min2_le_right _ _
  · exact le_rfl

private theorem minIf_le_gMin (fa : Finset Nat) (n : Nat) (hne : fa ≠ ∅) :
    (if fa ≠ ∅ then min2 (gMin fa) n else n) ≤ gMin fa := by
  rw [ite_eq_left hne]; exact gsh_min2_le_left _ _

private theorem le_minIf (fa : Finset Nat) (n y : Nat) (h1 : y ≤ n)
    (h2 : fa ≠ ∅ → y ≤ gMin fa) :
    y ≤ (if fa ≠ ∅ then min2 (gMin fa) n else n) := by
  split_ifs with hne
  · exact gsh_min2_ge _ _ _ (h2 hne) h1
  · exact h1

private theorem ansIf_mono (A A' : Prop) [Decidable A] [Decidable A']
    (m m' c c' : Nat) (h1 : A → A' ∧ m' ≤ m) (h2 : c' ≤ c) :
    (if A' then min2 m' c' else c') ≤ (if A then min2 m c else c) := by
  by_cases hA : A
  · obtain ⟨hA', hm⟩ := h1 hA
    rw [ite_eq_left hA', ite_eq_left hA]
    unfold min2; split_ifs <;> omega
  · rw [ite_eq_right hA]
    split_ifs
    · exact le_trans (gsh_min2_le_right _ _) h2
    · exact h2

theorem ansH_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : LOk st ∧ LOk st' ∧ rLo st' = rLo st)
    (h2 : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
        (st.extra.first.second.first.stablereach (h, y)).get!)
    (h3 : AnsHAny st h) : AnsHAny st' h ∧ ansH st' h ≤ ansH st h := by
  exact CoreSH.ansH_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h
    h1.2.2 h2 h3

theorem ansH_new {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) (y : Nat) (h1 : LOk st)
    (h2 : y ≥ rLo st ∧ Dafny.IMap.Mem st.extra.first.second.first.stablereach
        (h, y)) : AnsHAny st h ∧
      ansH st h ≤ (st.extra.first.second.first.stablereach (h, y)).get! := by
  exact CoreSH.ansH_new (lsView st) (gLeader st) h y h2

theorem dAns_mono {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h : NodeID) (s : Nat) (h1 : ∀ k : NodeID × SeqNum × Nat × ValueCertificate,
      Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h ∧ k.2.1 = s ∧
      DecOk pcall0 codec st k →
      Dafny.IMap.Mem st'.extra.first.second.first.decreach k ∧
        (st'.extra.first.second.first.decreach k).get! ≤
        (st.extra.first.second.first.decreach k).get! ∧ DecOk pcall0 codec st' k)
    (h2 : DAnsAny pcall0 codec st h s) : DAnsAny pcall0 codec st' h s ∧
      dAns pcall0 codec st' h s ≤ dAns pcall0 codec st h s := by
  exact CoreSH.dAns_mono (lsView st) (lsView st') (DecOk pcall0 codec st)
    (DecOk pcall0 codec st') h s h1 h2

theorem dAns_new {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (k : NodeID × SeqNum × Nat × ValueCertificate)
    (h1 : Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧
        DecOk pcall0 codec st k) : DAnsAny pcall0 codec st k.1 k.2.1 ∧
    dAns pcall0 codec st k.1 k.2.1 ≤
      (st.extra.first.second.first.decreach k).get! := by
  exact CoreSH.dAns_new (lsView st) (DecOk pcall0 codec st) k h1

theorem cop_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (h : NodeID)
    (h1 : RFrame st st') (h2 : CkOk st st' (gLeader st, h, rb st))
    (h3 : ¬ Dafny.IMap.Mem st'.extra.first.second.first.ckreach
      (gLeader st, h, rb st) →
      dueBound st' (gLeader st) ≤ dueBound st (gLeader st))
    (h4 : st.time ≤ dueBound st (gLeader st) + 1) : cop st' h ≤ cop st h := by
  exact CoreSH.cop_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h
    (rframe_core h1) h2 h3 h4

theorem vCop_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : CkOk st st' (h, gLeader st, rb st))
    (h4 : ¬ Dafny.IMap.Mem st'.extra.first.second.first.ckreach
        (h, gLeader st, rb st) → dueBound st' h ≤ dueBound st h)
    (h5 : st.time ≤ dueBound st h + 1) : vCop st' h ≤ vCop st h := by
  exact CoreSH.vCop_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h
    (rframe_core h1) h3 h4 h5

theorem nextFH_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second ∧
        cop st' h ≤ cop st h) : nextFH st' h ≤ nextFH st h := by
  exact CoreSH.nextFH_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h
    (rframe_core h1) ⟨by simp only [lsView, h3.1], h3.2⟩

private theorem nextFH_ge {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : st.time ≤ nextFH st h := by
  exact CoreSH.nextFH_ge (lsView st) (gLeader st) h

theorem askS_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : ∀ s : Nat, s < rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, gLeader st, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, gLeader st, s) ∧
        (st'.extra.first.second.first.fetchreach (h, gLeader st, s)).get! ≤
        (st.extra.first.second.first.fetchreach (h, gLeader st, s)).get!)
    (h4 : nextFH st' h ≤ nextFH st h ∨
      ∃ s : Nat, s < rLo st ∧
        Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, gLeader st, s) ∧
        (st'.extra.first.second.first.fetchreach (h, gLeader st, s)).get! ≤
          st.time + st.delay) : askS st' h ≤ askS st h := by
  exact CoreSH.askS_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h
    (rframe_core h1) h3 h4

theorem c1_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (s : Nat) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : let k := (h, gLeader st, s)
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach k →
           Dafny.IMap.Mem st'.extra.first.second.first.fetchreach k ∧
           (st'.extra.first.second.first.fetchreach k).get! ≤
           (st.extra.first.second.first.fetchreach k).get!)
    (h4 : nextFH st' h ≤ nextFH st h ∨
      (Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, gLeader st, s) ∧
        (st'.extra.first.second.first.fetchreach (h, gLeader st, s)).get! ≤
          st.time + st.delay)) :
    c1 st' h s ≤ c1 st h s := by
  exact CoreSH.c1_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h s
    (rframe_core h1) h3 h4

theorem catS_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : askS st' h ≤ askS st h ∧ rll st' h ≤ rll st h)
    (h4 : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
        (st.extra.first.second.first.stablereach (h, y)).get!) :
    catS st' h ≤ catS st h := by
  exact CoreSH.catS_mono (lsView st) (lsView st') (gLeader st) (gLeader st') h
    (rframe_core h1) h3 h4

theorem catD_mono {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h : NodeID) (s : Nat) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : c1 st' h s ≤ c1 st h s) (h4 : ∀ k : NodeID × SeqNum × Nat ×
      ValueCertificate,
      Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h ∧ k.2.1 = s ∧
      DecOk pcall0 codec st k →
      Dafny.IMap.Mem st'.extra.first.second.first.decreach k ∧
        (st'.extra.first.second.first.decreach k).get! ≤
        (st.extra.first.second.first.decreach k).get! ∧ DecOk pcall0 codec st' k) :
    catD pcall0 codec st' h s ≤ catD pcall0 codec st h s := by
  exact CoreSH.catD_mono (lsView st) (lsView st') (gLeader st) (gLeader st')
    (DecOk pcall0 codec st) (DecOk pcall0 codec st') h s (rframe_core h1) h3 h4

theorem vh_frame {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second ∧
      st'.nodes[gLeader st]!.get!.first.second =
        st.nodes[gLeader st]!.get!.first.second)
    (h4 : dueBound st' h ≤ dueBound st h ∧ dueBound st' (gLeader st) ≤
        dueBound st (gLeader st))
    (h5 : st.time ≤ dueBound st h + 1 ∧ st.time ≤ dueBound st (gLeader st) + 1)
    (h6 : CkOk st st' (gLeader st, h, rb st) ∧
        CkOk st st' (h, gLeader st, rb st))
    (h7 : ∀ s : Nat, Dafny.IMap.Mem st.extra.first.second.first.fetchreach
      (h, gLeader st, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, gLeader st, s) ∧
        (st'.extra.first.second.first.fetchreach (h, gLeader st, s)).get! ≤
        (st.extra.first.second.first.fetchreach (h, gLeader st, s)).get!)
    (h8 : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
        (st.extra.first.second.first.stablereach (h, y)).get!)
    (h9 : ∀ k : NodeID × SeqNum × Nat × ValueCertificate,
      Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h ∧
      DecOk pcall0 codec st k →
      Dafny.IMap.Mem st'.extra.first.second.first.decreach k ∧
        (st'.extra.first.second.first.decreach k).get! ≤
        (st.extra.first.second.first.decreach k).get! ∧ DecOk pcall0 codec st' k) :
    vh pcall0 codec st' h ≤ vh pcall0 codec st h := by
  exact CoreSH.vh_frame (lsView st) (lsView st') (gLeader st) (gLeader st')
    (DecOk pcall0 codec st) (DecOk pcall0 codec st') h (rframe_core h1)
    ⟨by simp only [lsView, h3.1], by simp only [lsView, h3.2]⟩ h4 h5 h6
    h7 h8 h9

theorem vh_maps_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : NodeID)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : LOk st ∧ h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      (match tr.base with | .local_ dest _ _ => h ≠ dest ∧ gLeader st ≠
                           dest | .global _ => False))
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let l := gLeader st
    CkOk st st' (l, h, rb st) ∧ CkOk st st' (h, l, rb st) ∧
    (∀ s : Nat, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, l, s) →
        Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, l, s) ∧
        (st'.extra.first.second.first.fetchreach (h, l, s)).get! ≤
        (st.extra.first.second.first.fetchreach (h, l, s)).get!) ∧
    (∀ y : Nat, Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
        Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
        (st.extra.first.second.first.stablereach (h, y)).get!) ∧
    (∀ k : NodeID × SeqNum × Nat × ValueCertificate,
        Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h →
        Dafny.IMap.Mem st'.extra.first.second.first.decreach k ∧
        (st'.extra.first.second.first.decreach k).get! ≤
        (st.extra.first.second.first.decreach k).get!) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ dest ctx lt =>
  obtain ⟨hloc, hq⟩ := h1
  obtain ⟨hLOk, hh, hhs, hnd, hnl⟩ := h2
  simp only at hloc
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hS := lm_step_is wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ q hloc
  simp only at hS ⊢
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ (some q) = st' at *
  generalize lmTr wf crypto codec ⟨.local_ dest ctx lt, ab⟩ q = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, -⟩, hLen, hAll, hmd, -, hCk, hFe, hDe, hSt, -⟩ := hS
  subst hmd
  have hmloc : mdest < (lmSt st).nodes.length ∧
      (lmSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, (hAll _ hloc.1).1.trans hloc.2⟩
  have hmh : h < (lmSt st).nodes.length ∧ (lmSt st).nodes[h]!.isSome = true :=
    ⟨by rw [hLen]; exact hh, (hAll _ hh).1.trans hhs⟩
  have hml : gLeader st < (lmSt st).nodes.length ∧
      (lmSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hLen]; exact hLOk.1, (hAll _ hLOk.1).1.trans hLOk.2⟩
  have hCK := fun (k : NodeID × NodeID × SeqNum)
      (hk : k.2.1 < (lmSt st).nodes.length ∧
          (lmSt st).nodes[k.2.1]!.isSome = true)
      (hd : mdest ≠ k.2.1) =>
    LeafStep.lm_ck_kept (lpc pcall0 codec) crypto
      (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st) ⟨.local_ mdest mctx mlt, mab⟩ k hmloc hk
      (fun hdv => hd
          (by simp only [AbstractLogManager.DeliversVote] at hdv; exact hdv.1))
  have hCkOk : ∀ k, k.2.1 < (lmSt st).nodes.length ∧
      (lmSt st).nodes[k.2.1]!.isSome = true → mdest ≠ k.2.1 → CkOk st st' k := by
    intro k hk hd
    have := hCK k hk hd
    simp only [hX, hTm, hDm] at this
    rw [CkOk, hCk]
    exact ⟨this.1, fun hm => le_of_eq (this.2.1 hm)⟩
  refine ⟨hCkOk _ hmh (fun e => hnd (Eq.symm e)),
      hCkOk _ hml (fun e => hnl (Eq.symm e)), ?_, ?_, ?_⟩
  · intro s hm
    have := (LeafStep.lm_fetch_kept (lpc pcall0 codec) crypto
      (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (h, gLeader st, s) hmloc hml
      (by cases mlt <;>
           (simp [EnumeratedNetwork.transitionEvent]; try (intro e; exact absurd (Eq.symm e) hnl)))).1
    rw [hX] at this; rw [hFe]; exact this hm
  · intro y hm
    have := (LeafStep.lm_st_kept (lpc pcall0 codec) crypto
      (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (h, y) hmloc hmh
      (fun hD => hnd (Eq.symm hD.1))).1
    rw [hX] at this; rw [hSt]; exact this hm
  · rintro k ⟨hm, hk⟩
    have := (LeafStep.lm_dec_kept (lpc pcall0 codec) crypto
      (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ k hmloc (by rw [hk]; exact hmh)
      (by cases mlt <;>
           (simp [EnumeratedNetwork.transitionEvent];
            try (intro e; exact absurd (e.trans hk) (fun e' => hnd (Eq.symm e')))))).1
    rw [hX] at this; rw [hDe]; exact this hm

theorem decOk_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : InvarHelper wf pcall0 codec st) :
    ∀ k, DecOk pcall0 codec st k →
        DecOk pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        k := by
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy h1 h2
  have hP := (pure_step_clauses wf pcall0 cparams crypto codec st tr qy h2 hQ.1
    (by
      obtain ⟨base, ab⟩ := tr
      cases base with
      | global g => exact h2.elim
      | local_ dest ctx lt =>
        obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
        exact hQ.2) h3).1
  intro k hk
  unfold DecOk at hk ⊢
  rw [hP _ _ _ _ hk]
  exact hk

theorem vh_step_other_of {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        (match tr.base with | .local_ dest _ _ => h ≠
                             dest | .global _ => False))
    (hF : gLeader (nextState wf pcall0 cparams crypto codec st tr qy) =
        gLeader st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    RFrame st st' ∧ st'.nodes.length = st.nodes.length ∧
      st'.nodes[h]!.isSome = true ∧
    vh pcall0 codec st' h ≤ vh pcall0 codec st h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hDO :=
      decOk_step wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc hIH
  have hDl := (dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk).1
  have hDh := (dueBound_in st h ⟨hGI, hCF⟩ ⟨h3.1, h3.2.1⟩).1
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  simp only at h2 h3 hloc
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
    qy (gLeader st) ⟨hloc, hQ.1⟩ ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  have hh := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx lt, ab⟩ qy h ⟨hloc, hQ.1⟩ h3
  have hM := mc_local wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy hloc hQ.1
  have hFr :=
      step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩ qy
  have hMO :=
    vh_maps_other (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
    qy h ⟨hloc, hQ.1⟩ ⟨hLOk, h3.1, h3.2.1, h3.2.2, fun e => h2 (Eq.symm e)⟩
  simp only [false_and, ↓reduceIte] at hl hh hM hFr hMO hF hDO ⊢
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = st' at *
  have hRF : RFrame st st' := by
    refine ⟨hLOk, ?_, hF, ?_, hFr.2.2.2.2, hFr.2.1, hM.1⟩
    · unfold LOk; rw [hF, hl.1]; exact ⟨hLOk.1, hl.2.1⟩
    · unfold rLo; rw [hF, hl.2.2.1]
  refine ⟨hRF, hh.1, hh.2.1, ?_⟩
  exact vh_frame pcall0 codec st st' h hRF
    ⟨h3.1, h3.2.1, by rw [hh.1]; exact h3.1, hh.2.1⟩
    ⟨hh.2.2.1, hl.2.2.1⟩ ⟨le_of_eq hh.2.2.2.2.2, le_of_eq hl.2.2.2.2.2⟩
      ⟨hDh, hDl⟩
    ⟨hMO.1, hMO.2.1⟩ hMO.2.2.1 (fun y hy => hMO.2.2.2.1 y hy.2)
    (fun k hk =>
        ⟨(hMO.2.2.2.2 k ⟨hk.1, hk.2.1⟩).1,
        (hMO.2.2.2.2 k ⟨hk.1, hk.2.1⟩).2, hDO k hk.2.2⟩)

theorem mc_votes_step {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (c : Nat)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low < c) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let cv := AbstractCore.countedVote pcall mst.extra.priv
      mst.extra.params mst.nodes.length node evt
    (∀ v, v ∈ AbstractCore.votes node c →
        v ∈ AbstractCore.votes n' c) ∧
    (match mtr.base with
     | .local_ _ _ l =>
       ¬ (match l with | .timeout _ => True | _ => False) ∧
         ¬ (match l with | .interrupt => True | _ => False) ∧ cv.isSome = true ∧
         cv.get!.2.1 = c → cv.get!.1 ∈ AbstractCore.votes n' c
     | .global _ => True) := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  cases lt with
  | timeout t =>
    have hck : (AbstractCore.nextNodeLocal pcall crypto codec mst
        ⟨.local_ dest ctx (.timeout t), ab⟩ node).ckvotes = node.ckvotes := by
      simp only [AbstractCore.nextNodeLocal]
      split
      · rfl
      · simp only [AbstractCore.suspect]
        split_ifs <;> rfl
    exact
        ⟨fun v hv => by rw [votes_congr _ _ _ hck]; exact hv, fun h =>
                         (h.1 trivial).elim⟩
  | interrupt =>
    have hC :=
        mc_votes_count_aux pcall crypto mst ⟨.local_ dest ctx .interrupt, ab⟩
        node c (fun h => h)
    have hP := mc_votes_post_aux pcall crypto codec mst
      ⟨.local_ dest ctx .interrupt, ab⟩ node c (fun h => h) h2
    exact
        ⟨fun v hv => by rw [hP]; exact hC.1 v hv, fun h => (h.2.1 trivial).elim⟩
  | message cr sr msg ps =>
    have hC := mc_votes_count_aux pcall crypto mst
      ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node c (fun h => h)
    have hP := mc_votes_post_aux pcall crypto codec mst
      ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node c (fun h => h) h2
    exact ⟨fun v hv => by rw [hP]; exact hC.1 v hv,
      fun h => by rw [hP]; exact hC.2 ⟨h.2.1, h.2.2⟩⟩

theorem mc_voteAt_h {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (l : NodeID) (c : Nat)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]! = some node
      | .global _ => False)
    (h2 : match mtr.base with
      | .local_ dest _ _ => AbstractCore.DeliversVote pcall crypto mst
          mtr (l, dest, c)
      | .global _ => False)
    (h3 : l < mst.nodes.length ∧
      (match mtr.base with | .local_ dest _ _ => l ≠
                            dest | .global _ => False) ∧
      c > node.ledger.exec ∧ node.ledger.low < c)
    (h4 : mst.extra.params.period > 0 ∧ c % mst.extra.params.period = 0) :
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let cv :=
        AbstractCore.countedVote pcall mst.extra.priv mst.extra.params
        mst.nodes.length node evt
    match mtr.base with
    | .local_ dest ctx l' =>
      ¬ (match l' with | .timeout _ => True | _ => False) ∧
      ¬ (match l' with | .interrupt => True | _ => False) ∧
      ((l ∉ AbstractCore.votes node c ∧ cv.isSome = true ∧ cv.get!.1 =
        l ∧ cv.get!.2.1 = c) ∨
        AbstractCore.SendsFetch pcall crypto mst mtr
          (dest, l, ctx.base))
    | .global _ => True := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  obtain ⟨hdl, hnode⟩ := h1
  obtain ⟨hl, hld, hce, hcl⟩ := h3
  have hn : mst.nodes[dest]!.get! = node := by rw [hnode]; rfl
  cases lt with
  | timeout t =>
     simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at h2
  | interrupt =>
     simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at h2
  | message cr sr msg ps =>
  simp only [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at h2
  obtain ⟨-, hvs, hv1, hv2⟩ := h2
  simp only at hld ⊢
  refine ⟨fun h => h, fun h => h, ?_⟩
  by_cases hA : l ∈ AbstractCore.votes node c ∨
      c > node.ledger.low + mst.extra.params.window
  · right
    unfold AbstractCore.SendsFetch
    simp only [hn, EnumeratedNetwork.transitionEvent]
    refine ⟨trivial, trivial, Or.inr ?_⟩
    unfold AbstractCore.voterAsked
    simp only [hvs, hv1, hv2]
    rw [ite_eq_left ⟨trivial, hl, hld, hce, hA⟩]
  · left
    have hnv : l ∉ AbstractCore.votes node c := fun h => hA (Or.inl h)
    have hcv :
        AbstractCore.countedVote pcall mst.extra.priv mst.extra.params
        mst.nodes.length
        node (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) =
        pcall.ckvote mst.extra.priv msg
          (EnumeratedNetwork.signMessages crypto ps sr) := by
      unfold AbstractCore.countedVote
      simp only [hvs, hv1, hv2]
      rw [ite_eq_left
          ⟨trivial, hl, hcl, Nat.le_of_not_lt (fun h => hA (Or.inr h)), h4.1,
          h4.2, hnv⟩]
    have he : EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx (.message cr sr msg ps)) =
        .message msg (EnumeratedNetwork.signMessages crypto ps sr) := rfl
    rw [he, hcv]
    exact ⟨hnv, hvs, hv1, hv2⟩

theorem aligned_below (x lo p : Nat)
    (h1 : p > 0 ∧ x % p = 0 ∧ lo % p = 0 ∧ x < lo + p) : x ≤ lo := by
  obtain ⟨hp, hx, hl, hlt⟩ := h1
  have h1 := Nat.div_add_mod x p
  have h2 := Nat.div_add_mod lo p
  rw [hx] at h1; rw [hl] at h2
  have hq : x / p ≤ lo / p := by
    by_contra hc
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.lt_of_not_le hc))
    rw [Nat.mul_succ] at this
    omega
  have := Nat.mul_le_mul_left p hq
  omega

theorem mc_exec_grows {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.ledger.exec ≥ node.ledger.exec ∧ n'.ledger.low ≥ node.ledger.low := by
  intro n'
  have hL := mc_ledger pcall crypto codec mst mtr node h1
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  simp only at hL
  show n'.ledger.exec ≥ node.ledger.exec ∧ n'.ledger.low ≥ node.ledger.low
  rw [show n'.ledger = _ from hL]
  split_ifs
  · exact ⟨le_rfl, le_rfl⟩
  · have hS := step_stop ctx.wellformed mst.extra.params.issuers
      mst.extra.params.period node.ledger (ctx.record) (ctx.run)
    have hG := ledgerAfter_grows (lmOfMc pcall) mst.extra.priv
      (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger
        (ctx.record) (ctx.run)).1 (ctx.stable)
    simp only at hS
    exact ⟨le_trans hS.2.1 hG.1, by rw [← hS.1]; exact hG.2.1⟩

theorem nextFH_step_h {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 : (match tr.base with
      | .local_ h _ _ => VhHFacts wf pcall0 codec st
          (nextState wf pcall0 cparams crypto codec st tr qy) src at_ h ∧
          st.nodes[h]!.get!.first.second.first.ledger.exec < rb st ∧
          (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[h]!.get!.first.second.first.ledger.low < rb st
      | .global _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ h _ _ =>
      let k := (h, gLeader st, st.nodes[h]!.get!.first.second.first.ledger.exec)
      nextFH st' h ≤ nextFH st h ∨
        (Dafny.IMap.Mem st'.extra.first.second.first.fetchreach k ∧
            (st'.extra.first.second.first.fetchreach k).get! ≤ st.time + st.delay)
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTI : TimeInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 hloc hQ ⊢
  obtain ⟨hV, hexb, hlowb⟩ := h2
  have hV' := hV
  obtain ⟨hRF, hLen', -, -, hhs', hhl, hP, hLn, hDBl, -, -, -, hGI', -, hTI',
    hCF', -, hDl, -, -, -, -, -, hlow, -, hRBm, -, -⟩ := hV'
  have hLOk := hRF.1
  have hLOk' := hRF.2.1
  have hRB := rFrame_rb _ _ hRF
  have hCM := rFrame_cm _ _ hRF
  have hNV := nodeViews_at st h hloc
  have hCopI := cop_in st h ⟨hGI, hCF, hTI⟩ hLOk
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  have hCB :=
      ctx_base_at wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩ hQ.2
  simp only at hS hCB
  generalize hst' :
      nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  have hCopI' := cop_in st' h ⟨hGI', hCF', hTI'⟩ hLOk'
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, hFe, -, -, -, -, hhs'',
      hNL, hT', hD'⟩ := hS
  subst hmd
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, by rw [hNV.2.2.2.2.1]; rfl⟩
  have hml : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hLen]; exact hLOk.1, (hAll _ hLOk.1).1.trans hLOk.2⟩
  have hn' : st'.nodes[mdest]!.get!.first.second.first.ledger.low < rb st := hlowb
  merge_norm at hn'
  rw [hNL] at hn'
  have hVS := mc_votes_step (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
      (rb st) trivial hn'
  simp only at hVS
  rw [← hNL] at hVS
  have hNF' : nextFH st' mdest ≤ cop st' mdest + cm st := by
    unfold nextFH; simp only; rw [hCM]; split_ifs <;> omega
  by_cases hdv :
      AbstractCore.DeliversVote (mpc pcall0 codec)
      crypto (mSt st) ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, mdest, rb st)
  · have hAt :=
      mc_voteAt_h (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) (gLeader st) (rb st)
        ⟨hmloc.1, hNV.2.2.2.2.1⟩ hdv
      ⟨hml.1, fun e => hhl (Eq.symm e),
          hexb, by have := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
                    leaf_norm at *; gsh_omega⟩
      ⟨by rw [hX]; exact hP, by rw [hX]; exact hRBm⟩
    simp only at hAt
    obtain ⟨hnt, hni, hor⟩ := hAt
    rcases hor with ⟨hnv, hcs, hc1, hc2⟩ | hSF
    · left
      have hin := hVS.2 ⟨hnt, hni, hcs, hc2⟩
      rw [hc1] at hin
      have h1' : nextFH st' mdest = cop st' mdest := by
        unfold nextFH; simp only [votes_merge]; rw [hRF.2.2.1, hRB]; simp
            only [hin, ↓reduceIte]
      have h0 : nextFH st mdest = cop st mdest + cm st := by
        unfold nextFH; simp only [votes_merge, hnv, ↓reduceIte]
      rw [h1', h0]
      have : st'.time = st.time := hT'
      rw [hCM] at hCopI'
      gsh_omega
    · right
      have hFK := (fetch_kept (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ mdest mctx mlt, mab⟩ (mdest, gLeader st, mctx.base) hmloc
          hml
        (by cases mlt <;>
             (simp [EnumeratedNetwork.transitionEvent]; try (intro e; exact absurd e hhl)))).2.2
        ⟨by rw [hSm]; exact hstab, hSF⟩
      rw [← hFe, hTm, hDm, hCB.1] at hFK
      exact hFK
  · left
    have hCK := ck_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, mdest, rb st) hmloc hmloc hdv
    simp only [hX, hTm, hDm] at hCK
    rw [← hCk] at hCK
    have hCkOk : CkOk st st' (gLeader st, mdest, rb st) :=
      ⟨hCK.1, fun hm => le_of_eq (hCK.2.1 hm)⟩
    have hCM' := cop_mono st st' mdest hRF hCkOk (fun _ => le_of_eq hDBl) hDl
    unfold nextFH
    simp only [votes_merge]
    rw [hRF.2.2.1, hRB, hCM]
    by_cases hin : gLeader st ∈ AbstractCore.votes
        (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) (rb st)
    · have hin' := hVS.1 _ hin
      simp only [hin, hin', ↓reduceIte]; exact hCM'
    · simp only [hin, ↓reduceIte]
      by_cases hin2 : gLeader st ∈ AbstractCore.votes
          (CoreView.mergeNode st'.nodes[mdest]!.get!.first.second) (rb st) <;>
        simp only [hin2, ↓reduceIte] <;> omega

theorem run_advances (wf : Runtime.Message → Bool) (size : Nat) (p : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision)
    (h1 : l.exec ∈ l.log ∨
        (d.isSome = true ∧ d.get!.1 = l.exec ∧ d.get!.1 ≥ l.low)) :
    (ExecutionLedger.step wf size p l d true).1.exec > l.exec := by
  have hR : (ExecutionLedger.record l d).exec = l.exec ∧
      l.exec ∈ (ExecutionLedger.record l d).log := by
    unfold ExecutionLedger.record
    by_cases hc :
        (d.isSome && decide (d.get!.1 ≥ l.low) && !l.log.contains d.get!.1) =
        true
    · rw [ite_eq_left hc]
      refine ⟨rfl, ?_⟩
      show l.exec ∈ l.log.insert _ _
      rw [Dafny.Map.mem_insert]
      rcases h1 with h1 | ⟨-, he, -⟩
      · exact Or.inr h1
      · exact Or.inl he.symm
    · rw [ite_eq_right hc]
      refine ⟨rfl, ?_⟩
      rcases h1 with h1 | ⟨hs, he, hge⟩
      · exact h1
      · rw [Dafny.Map.mem_iff_contains, ← he]
        by_contra hn
        apply hc
        simp only [hs, decide_eq_true hge, Bool.true_and, Bool.not_eq_true']
        simpa using hn
  unfold ExecutionLedger.step ExecutionLedger.run
  simp only [↓reduceIte]
  have hmem :
      (ExecutionLedger.record l d).exec ∈ (ExecutionLedger.record l d).log := by
    rw [hR.1]; exact hR.2
  have hpos : (ExecutionLedger.record l d).log.size > 0 := by
    unfold Dafny.Map.size
    exact Finset.card_pos.mpr ⟨_, (Dafny.Map.mem_keys _ _).2 hmem⟩
  have hB := LeafStep.boundary_above (ExecutionLedger.record l d).exec p
      (ExecutionLedger.record l d).log.size
  have := (execute_exec wf size 0 (ExecutionLedger.record l d) _ _).2
      ⟨hpos, hmem, hB⟩
  calc l.exec = (ExecutionLedger.record l d).exec := hR.1.symm
    _ < _ := this

theorem catD_low {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) (s : Nat)
    (h1 : LOk st ∧ h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    catD pcall0 codec st h s ≥ st.time := by
  exact CoreSH.catD_low (lsView st) (gLeader st) (DecOk pcall0 codec st) h s

theorem dec_delivered {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (k : NodeID × SeqNum × Nat × ValueCertificate)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : DecOk pcall0 codec st k)
    (h5 : let mtr := mTr wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
      (match mtr.base with | .local_ dest _ _ => dest =
                            k.1 | .global _ => False) ∧
      (match evt with
       | .message msg _ =>
         (mpc pcall0 codec).decision msg =
             some (k.2.1, k.2.2.1, k.2.2.2)
       | _ => False)) :
    (qy.isSome = true ∧ (match EnumeratedNetwork.transitionEvent crypto
          tr.base with | .message _ _ => True | _ => False)) ∧
    (match qy with
     | some q =>
       (ReplicatedLogServiceRestriction.decision codec
           (EnumeratedNetwork.transitionEvent crypto tr.base) q
           (stepCheck tr)).isSome = true ∧
       (ReplicatedLogServiceRestriction.decision codec
           (EnumeratedNetwork.transitionEvent crypto tr.base) q
           (stepCheck tr)).get!.1 = k.2.1
     | none => True) := by
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy h2 h3
  have hMS := mTr_shape wf pcall0 cparams crypto codec st tr qy
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ id ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h3 hQ hMS h5 ⊢
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact h5.1.elim
  | local_ mdest mctx mlt =>
  simp only at h5 hMS
  obtain ⟨hd, hdec⟩ := h5
  cases mlt with
  | timeout t => simp [EnumeratedNetwork.transitionEvent] at hdec
  | interrupt => simp [EnumeratedNetwork.transitionEvent] at hdec
  | message cr sr msg ps =>
  cases lt with
  | timeout t => simpa using hMS.2.2
  | interrupt => simpa using hMS.2.2
  | message cr' sr' msg' ps' =>
  simp only at hMS
  obtain ⟨-, hev⟩ := hMS.2.2
  have hev' : EnumeratedNetwork.transitionEvent crypto
      (.local_ id ctx (.message cr' sr' msg' ps')) =
      .message msg (EnumeratedNetwork.signMessages crypto ps sr) := hev.symm
  simp only [EnumeratedNetwork.transitionEvent] at hdec
  rw [hev'] at hQ ⊢
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  have hQP := query_parts wf pcall0 cparams crypto codec st id _ q hQ.2 h3
  have hQP2 := query_parts2 wf pcall0 cparams crypto codec st id _ q hQ.2 h3
  simp only at hQP hQP2
  have hpin := hQP.2.1.2.2.1
  have hdo := hQP2.2.2.2.2.2 msg
  rw [hdo] at hdec
  unfold AbstractCore.decisionOf at hdec
  rw [coreCodec_is codec msg] at hdec
  split_ifs at hdec with hmc
  ·
    cases hc : codec.dec msg with
    | none => rw [hc] at hdec; simp at hdec
    | some u =>
    rw [hc] at hdec
    rcases u with (v | c) | v
    · simp at hdec
    · simp only at hdec
      rcases c with c | c
      swap
      · cases c <;> simp at hdec
      cases c with
      | decision num depoch dcert =>
        dsimp only at hdec
        cases hcert : ProtocolDefinitions.decodeValueCertificate dcert with
        | none => rw [hcert] at hdec; simp at hdec
        | some cert =>
        rw [hcert] at hdec
        simp only [Option.some.injEq, Prod.mk.injEq] at hdec
        obtain ⟨hn, he, hce⟩ := hdec
        have hnl :
            match Runtime.Event.message msg
            (EnumeratedNetwork.signMessages crypto ps sr) with
            | .message msg _ => ¬ IsLogMsg codec msg | _ => False := by
          simp only [IsLogMsg, hc]; exact fun h => h
        have hD0 := no_commit_off_log wf pcall0 cparams crypto codec st id _ q
            ctx.checkRequest hQ.2 h3 hnl
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h4
        have hchk :
            q.first.first.checkCert num depoch 1 cert () = some v := by
          rw [hpin, hn, he, hce]; exact hv
        have hD0' : (decision0 q ctx.checkRequest).isSome = false := by
          cases h : decision0 q ctx.checkRequest <;> simp_all
        unfold ReplicatedLogServiceRestriction.decision
          ReplicatedLogServiceImplementation.fetchedDecision
          ReplicatedLogServiceImplementation.fetched
            ReplicatedLogServiceImplementation.clientMessage
        simp only [stepCheck_local, hD0', Bool.false_eq_true, ↓reduceIte, hc, hcert, hchk,
          Option.isSome_some, Option.get!_some, true_and]
        exact hn
      | _ => simp at hdec
    · simp at hdec

theorem vh_h_catS {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : VhHCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : (match tr.base with
      | .local_ h _ _ => st.nodes[h]!.get!.first.second.first.ledger.exec < rLo st ∧
          (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[h]!.get!.first.second.first.ledger.exec < rLo st
      | .global _ => False)) :
    match tr.base with
    | .local_ h _ _ => catS (nextState wf pcall0 cparams crypto codec st tr qy)
        h ≤ catS st h
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h1, hVC⟩ := h1
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 hloc hQ hVC ⊢
  obtain ⟨hV, hlowRB, hlowRB'⟩ := hVC
  obtain ⟨hex, hex'⟩ := h2
  have hV' := hV
  obtain ⟨hRF, hLen', -, -, hhs', hhl, hP, hLn, hDBl, -, -, -, -, -,
    -, -, -, -, -, -, hle, hle', -, -, -⟩ := hV'
  have hRBe : rb st = rLo st + period st := rfl
  have hNF :=
    nextFH_step_h wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
    (some q) src at_ cnt h1 ⟨hV, by gsh_omega, hlowRB'⟩
  have hLSD : ∀ y, y > st.nodes[h]!.get!.first.second.first.ledger.low ∧
      DeliversStable (mpc pcall0 codec) crypto (mSt st)
        (mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩ (some q))
          (h, y) →
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
          (some q)).nodes[h]!.get!.first.second.first.ledger.low ≥ y :=
    fun y hy =>
      (l_stable_delivery (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ h ctx lt, ab⟩ (some q) y ⟨hloc, rfl⟩ hQ.2 hy
        ⟨h1.1.1.2.2.2.2.2.2.2.2.2.2.2.1,
          h1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩).2.2
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  simp only at hS hNF
  generalize nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, -, -, -⟩, hLen, hAll, hmd, -, -, hFe, -, hSt, -⟩ := hS
  subst hmd
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, (hAll _ hloc.1).1.trans hloc.2⟩
  have hml : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hLen]; exact hRF.1.1, (hAll _ hRF.1.1).1.trans hRF.1.2⟩
  have hFK : ∀ s : Nat, s < rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (mdest, gLeader st, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (mdest, gLeader st, s) ∧
      (st'.extra.first.second.first.fetchreach (mdest, gLeader st, s)).get! ≤
        (st.extra.first.second.first.fetchreach (mdest, gLeader st, s)).get! := by
    rintro s ⟨-, hm⟩
    have := (fetch_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (mdest, gLeader st, s) hmloc hml
      (by cases mlt <;>
           (simp [EnumeratedNetwork.transitionEvent]; try (intro e; exact absurd e hhl)))).1
    rw [hX] at this; rw [hFe]; exact this hm
  have hAS := askS_mono st st' mdest hRF
    ⟨hloc.1, hloc.2, by rw [hLen']; exact hloc.1, hhs'⟩ hFK
    (by rcases hNF with h | h
        · exact Or.inl h
        · exact Or.inr ⟨_, hex, h⟩)
  have hSK : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (mdest, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (mdest, y) ∧
      (st'.extra.first.second.first.stablereach (mdest, y)).get! ≤
        (st.extra.first.second.first.stablereach (mdest, y)).get! := by
    rintro y ⟨hy, hm⟩
    have hnd : ¬ DeliversStable (mpc pcall0 codec)
        crypto (mSt st) ⟨.local_ mdest mctx mlt, mab⟩ (mdest, y) := by
      intro hD
      have := hLSD y ⟨by gsh_omega, hD⟩
      gsh_omega
    have := (st_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (mdest, y) hmloc hmloc hnd).1
    rw [hX] at this; rw [hSt]; exact this hm
  have hRLL : rll st' mdest = rll st mdest := by
    unfold rll; rw [hRF.2.2.1, hRF.2.2.2.1, hLn, hRF.2.2.2.2.2.1,
        hRF.2.2.2.2.2.2]
  exact catS_mono st st' mdest hRF
    ⟨hloc.1, hloc.2, by rw [hLen']; exact hloc.1, hhs'⟩ ⟨hAS, le_of_eq hRLL⟩ hSK

theorem vh_h_catD {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : VhHCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : (match tr.base with
      | .local_ h _ _ => rLo st ≤ st.nodes[h]!.get!.first.second.first.ledger.exec ∧
          st.nodes[h]!.get!.first.second.first.ledger.exec < rb st ∧
          st.nodes[h]!.get!.first.second.first.ledger.exec ∉
          st.nodes[h]!.get!.first.second.first.ledger.log ∧
          (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[h]!.get!.first.second.first.ledger.exec =
          st.nodes[h]!.get!.first.second.first.ledger.exec
      | .global _ => False)) :
    match tr.base with
    | .local_ h _ _ =>
      let x := st.nodes[h]!.get!.first.second.first.ledger.exec
      catD pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) h
          x ≤ catD pcall0 codec st h x
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h1, hVC⟩ := h1
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hDD :=
      fun k hk h5 => dec_delivered wf pcall0 cparams crypto codec st tr qy k hIH
      hP2.1.2.1 hloc hk h5
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 hloc hQ hVC hDD ⊢
  obtain ⟨hV, hlowRB, hlowRB'⟩ := hVC
  obtain ⟨hlo, hexb, hnin, hxeq⟩ := h2
  have hV' := hV
  obtain ⟨hRF, hLen', -, -, hhs', hhl, hP, hLn, hDBl, -, -, -, -, -, -, -,
    -, hDl, -, hDO, hle, hle', -, -, -⟩ := hV'
  have hNF :=
    nextFH_step_h wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
    (some q) src at_ cnt h1 ⟨hV, hexb, hlowRB'⟩
  have hXC := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) hloc rfl
  simp only at hXC hNF
  have hL := (hXC.2 h hloc).2
  simp only [true_and] at hL
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  simp only at hS
  generalize hst' :
      nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, -, -, -⟩, hLen, hAll, hmd, -, -, hFe, hDe, -, -, -,
      -, -, -, -⟩ := hS
  subst hmd
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, (hAll _ hloc.1).1.trans hloc.2⟩
  have hml : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hLen]; exact hRF.1.1, (hAll _ hRF.1.1).1.trans hRF.1.2⟩
  have hhh : mdest < st.nodes.length ∧ st.nodes[mdest]!.isSome = true ∧
      mdest < st'.nodes.length ∧ st'.nodes[mdest]!.isSome = true :=
        ⟨hloc.1, hloc.2, by rw [hLen']; exact hloc.1, hhs'⟩
  have hFK := (fetch_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ mdest mctx mlt, mab⟩
        (mdest, gLeader st, st.nodes[mdest]!.get!.first.second.first.ledger.exec)
        hmloc hml
      (by cases mlt <;>
           (simp [EnumeratedNetwork.transitionEvent]; try (intro e; exact absurd e hhl)))).1
  rw [hX, ← hFe] at hFK
  have hC1 := c1_mono st st' mdest _ hRF hhh hFK hNF
  apply catD_mono pcall0 codec st st' mdest _ hRF hhh hC1
  rintro k ⟨hm, hk1, hk2, hok⟩
  have hnd : ¬
      (match (⟨.local_ mdest mctx mlt, mab⟩ : AbstractCore.Transition
      P2 Nonce).base, EnumeratedNetwork.transitionEvent crypto
        (⟨.local_ mdest mctx mlt, mab⟩ : AbstractCore.Transition P2
            Nonce).base with
      | .local_ dest _ _, .message msg _ =>
        dest = k.1 ∧ (mpc pcall0 codec).decision msg =
            some (k.2.1, k.2.2.1, k.2.2.2)
      | _, _ => False) := by
    intro hc
    cases mlt with
    | timeout t => exact hc
    | interrupt => exact hc
    | message cr sr msg ps =>
    obtain ⟨hd, hdec⟩ := hc
    obtain ⟨⟨-, hmsg⟩, hds, hd1⟩ := hDD k hok ⟨hd, hdec⟩
    cases lt with
    | timeout t => exact hmsg
    | interrupt => exact hmsg
    | message cr' sr' msg' ps' =>
    simp only [EnumeratedNetwork.transitionEvent, stepCheck_local] at hL hds hd1
    rw [hL] at hxeq
    simp only [not_false_eq_true, ↓reduceIte, stepLedger] at hxeq
    have hR := run_advances wf (issuers st) (period st)
      st.nodes[mdest]!.get!.first.second.first.ledger
      (ReplicatedLogServiceRestriction.decision codec
          (.message msg' (EnumeratedNetwork.signMessages crypto ps' sr')) q ctx.checkRequest)
      (Or.inr ⟨hds, by rw [hd1, hk2], by rw [hd1, hk2]; exact hle⟩)
    have hG := (ledgerAfter_grows (lpc pcall0 codec)
      st.extra.first.second.first.priv
      (stepLedger0 wf codec st mdest
          (.message msg' (EnumeratedNetwork.signMessages crypto ps' sr')) q ctx.checkRequest)
      (stepStable codec (.message msg' (EnumeratedNetwork.signMessages crypto ps' sr'))
          q ctx.checkRequest)).1
    have h0 : stepLedger0 wf codec st mdest
        (.message msg' (EnumeratedNetwork.signMessages crypto ps' sr')) q ctx.checkRequest =
        (ExecutionLedger.step wf (issuers st) (period st)
          st.nodes[mdest]!.get!.first.second.first.ledger
          (ReplicatedLogServiceRestriction.decision codec
              (.message msg' (EnumeratedNetwork.signMessages crypto ps' sr')) q ctx.checkRequest)
            true).1 := rfl
    rw [h0] at hG hxeq
    gsh_omega
  have hDK := (dec_kept (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ k hmloc (by rw [hk1]; exact hmloc) hnd).1
  rw [hX, ← hDe] at hDK
  exact ⟨(hDK hm).1, (hDK hm).2, hDO k hok⟩

theorem vh_h_cop {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : VhHCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : (match tr.base with
      | .local_ h _ _ => st.nodes[h]!.get!.first.second.first.ledger.exec ∈
          st.nodes[h]!.get!.first.second.first.ledger.log ∧
          (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[h]!.get!.first.second.first.ledger.exec =
          st.nodes[h]!.get!.first.second.first.ledger.exec
      | .global _ => False)) :
    match tr.base with
    | .local_ h _ _ =>
      cop (nextState wf pcall0 cparams crypto codec st tr qy) h ≤ cop st h ∧
      (let x := st.nodes[h]!.get!.first.second.first.ledger.exec
       x ∈ (nextState wf pcall0 cparams crypto codec st tr
           qy).nodes[h]!.get!.first.second.first.ledger.log)
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h1, hVC⟩ := h1
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 hloc hQ hVC ⊢
  obtain ⟨hV, hlowRB, hlowRB'⟩ := hVC
  obtain ⟨hxin, hxeq⟩ := h2
  have hV' := hV
  obtain ⟨hRF, hLen', -, -, hhs', hhl, hP, hLn, hDBl, -, -, -, -, -, -,
    -, -, hDl, -, -, hle, hle', -, -, -⟩ := hV'
  have hXC := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) hloc rfl
  simp only at hXC
  have hL := (hXC.2 h hloc).2
  simp only [true_and] at hL
  have hS := lm_step_is wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      q hloc
  have hMS := lmTr_shape wf crypto codec
      ⟨.local_ h ctx lt, ab⟩ q
  simp only at hS hMS
  have hnm : ∀ cr sr msg ps, lt ≠ .message cr sr msg ps := by
    rintro cr sr msg ps rfl
    simp only [EnumeratedNetwork.transitionEvent] at hL
    rw [hL] at hxeq
    have hR := run_advances wf (issuers st) (period st)
      st.nodes[h]!.get!.first.second.first.ledger
      (decision codec (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) q ctx.checkRequest)
        (Or.inl hxin)
    have hG := (ledgerAfter_grows (lpc pcall0 codec)
      st.extra.first.second.first.priv
      (stepLedger0 wf codec st h
          (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) q ctx.checkRequest)
      (stepStable codec (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) q ctx.checkRequest)).1
    simp only [not_false_eq_true, ↓reduceIte, stepLedger] at hxeq
    have h0 : stepLedger0 wf codec st h
        (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) q ctx.checkRequest =
        (ExecutionLedger.step wf (issuers st) (period st)
          st.nodes[h]!.get!.first.second.first.ledger
          (decision codec (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) q ctx.checkRequest)
            true).1 := rfl
    rw [h0] at hG hxeq
    gsh_omega
  generalize hst' :
      nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize lmTr wf crypto codec ⟨.local_ h ctx lt, ab⟩
      q = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, -, -, -, -, -,
      -, -, -, -⟩ := hS
  subst hmd
  have hmloc : mdest < (lmSt st).nodes.length ∧
      (lmSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, (hAll _ hloc.1).1.trans hloc.2⟩
  have hnd : ¬ AbstractLogManager.DeliversVote
      (lpc pcall0 codec) crypto (lmSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, mdest, rb st) := by
    intro hdv
    cases mlt with
    | message cr sr msg ps =>
      cases lt with
      | message cr' sr' msg' ps' => exact hnm _ _ _ _ rfl
      | _ => simpa using hMS.2.2
    | _ => simp [AbstractLogManager.DeliversVote, EnumeratedNetwork.transitionEvent]
            at hdv
  have hCK := LeafStep.lm_ck_kept (lpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, mdest, rb st) hmloc hmloc hnd
  simp only [hX, hTm, hDm] at hCK
  rw [← hCk] at hCK
  refine ⟨cop_mono st st' mdest hRF ⟨hCK.1, fun hm => le_of_eq (hCK.2.1 hm)⟩
    (fun _ => le_of_eq hDBl) hDl, ?_⟩
  by_cases ht :
      (match EnumeratedNetwork.transitionEvent crypto (.local_ mdest ctx lt) with
      | .timeout _ => True | _ => False)
  · have hL' : st'.nodes[mdest]!.get!.first.second.first.ledger =
        st.nodes[mdest]!.get!.first.second.first.ledger := by
      rw [hL]; split_ifs <;> first | rfl | contradiction
    rw [hL']; exact hxin
  · have hL' : st'.nodes[mdest]!.get!.first.second.first.ledger =
        stepLedger wf pcall0 codec st mdest
          (EnumeratedNetwork.transitionEvent crypto (.local_ mdest ctx lt)) q ctx.checkRequest := by
      rw [hL]; split_ifs <;> first | rfl | contradiction
    rw [hL']
    cases lt with
    | timeout t => exact absurd trivial ht
    | message cr sr msg ps => exact absurd rfl (hnm cr sr msg ps)
    | interrupt =>
    have he : EnumeratedNetwork.transitionEvent crypto
        (.local_ mdest ctx (.interrupt : EnumeratedNetwork.LocalTransition Nonce)) =
        .interrupt := rfl
    rw [he] at hL' ⊢
    unfold stepLedger
    have hG := ledgerAfter_grows (lpc pcall0 codec)
      st.extra.first.second.first.priv (stepLedger0 wf codec st mdest .interrupt q ctx.checkRequest)
        (stepStable codec .interrupt q ctx.checkRequest)
    have h0 : stepLedger0 wf codec st mdest .interrupt q ctx.checkRequest =
        ExecutionLedger.record st.nodes[mdest]!.get!.first.second.first.ledger
          (decision codec .interrupt q ctx.checkRequest) := by
      unfold stepLedger0 ExecutionLedger.step; simp
    have hrec : st.nodes[mdest]!.get!.first.second.first.ledger.exec ∈
        (ExecutionLedger.record st.nodes[mdest]!.get!.first.second.first.ledger
        (decision codec .interrupt q ctx.checkRequest)).log := by
      unfold ExecutionLedger.record
      by_cases hc : ((decision codec .interrupt q ctx.checkRequest).isSome && decide
          ((decision codec .interrupt q ctx.checkRequest).get!.1 ≥
          st.nodes[mdest]!.get!.first.second.first.ledger.low) &&
          !st.nodes[mdest]!.get!.first.second.first.ledger.log.contains
            (decision codec .interrupt q ctx.checkRequest).get!.1) = true
      · rw [ite_eq_left hc]
        show _ ∈ Dafny.Map.insert _ _ _
        rw [Dafny.Map.mem_insert]; exact Or.inr hxin
      · rw [ite_eq_right hc]; exact hxin
    rw [h0] at hG ⊢
    have hlo : st.nodes[mdest]!.get!.first.second.first.ledger.exec ≥
        (LeafStep.ledgerAfter (lpc pcall0 codec)
          st.extra.first.second.first.priv
          (ExecutionLedger.record st.nodes[mdest]!.get!.first.second.first.ledger
              (decision codec .interrupt q ctx.checkRequest))
          (stepStable codec .interrupt q ctx.checkRequest)).low := by
      have := hle'
      rw [hL'] at this hxeq
      unfold stepLedger at this hxeq
      rw [h0] at this hxeq
      gsh_omega
    exact (hG.2.2.2.1 _ ⟨hrec, hlo⟩).1

theorem vh_h_above {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : VhHCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : (match tr.base with
      | .local_ h _ _ => st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st
      | .global _ => False)) :
    match tr.base with
    | .local_ h _ _ => vCop (nextState wf pcall0 cparams crypto codec st tr qy)
        h ≤ vCop st h
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h1, hVC⟩ := h1
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 hloc hQ hVC ⊢
  obtain ⟨hV, hlowRB, hlowRB'⟩ := hVC
  have hV' := hV
  obtain ⟨hRF, hLen', -, -, hhs', hhl, hP, hLn, hDBl, -, -, hGI, hGI', hTI, -,
    -, -, hDl, hDh, -, hle, hle', -, -, hRLm, hRBm, hlm, hlm'⟩ := hV'
  have hNV := nodeViews_at st h hloc
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  simp only at hS
  generalize nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, hFe, -, -, hCl, -, -,
      hNL, hT', hD'⟩ := hS
  subst hmd
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, by rw [hNV.2.2.2.2.1]; rfl⟩
  have hml : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hLen]; exact hRF.1.1, (hAll _ hRF.1.1).1.trans hRF.1.2⟩
  have hPm : (mSt st).extra.params.period = period st := by rw [hX]; rfl
  have hTN := (l_node_time st mdest hTI hloc).1.2
  have hb : rb st ∈ st.nodes[mdest]!.get!.first.second.first.snaps :=
      hTN (rb st) ⟨hlowRB, h2, hP, hRBm⟩
  have hClk :
      AbstractCore.Clocked (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) := by
    right
    unfold Dafny.Map.size
    exact Finset.card_pos.mpr ⟨_, (Dafny.Map.mem_keys _ _).2 hb⟩
  have hCK := ck_kept (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (mdest, gLeader st, rb st) hmloc hml
    (fun hdv => hhl
        (by simp only [AbstractCore.DeliversVote] at hdv; exact hdv.1))
  simp only [hX, hTm, hDm] at hCK
  rw [← hCk] at hCK
  apply vCop_mono st st' mdest hRF
    ⟨hloc.1, hloc.2, by rw [hLen']; exact hloc.1, hhs'⟩
    ⟨hCK.1, fun hm => le_of_eq (hCK.2.1 hm)⟩ _ hDh
  intro hnm
  have hnt : ¬ AbstractCore.TicksDue (mSt st)
      (⟨.local_ mdest mctx mlt, mab⟩ : AbstractCore.Transition P2 Nonce)
      (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) := by
    intro hTD
    have hSV := mc_vote_due (mSt st) ⟨.local_ mdest mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
      (mdest, gLeader st, rb st) ⟨hmloc.1, hNV.2.2.2.2.1⟩ hTD
        ⟨rfl, hb, hlowRB, h2⟩
    exact hnm (hCK.2.2 ⟨by rw [hSm]; exact hstab, hSV⟩).1
  have hDS := mc_due_step (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
      ⟨trivial, hClk⟩
  simp only at hDS
  rcases hDS with hTD | hDS
  · exact absurd hTD hnt
  · unfold dueBound
    rw [hCl, show st'.nodes[mdest]!.get!.first.second.second.sent =
      (CoreView.mergeNode st'.nodes[mdest]!.get!.first.second).sent from rfl,
      hNL, hRF.2.2.2.2.2.2, hD', ← hDm]
    leaf_norm at hDS ⊢
    exact hDS

theorem vh_h_reach {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : VhHCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : (match tr.base with
      | .local_ h _ _ => st.nodes[h]!.get!.first.second.first.ledger.exec < rb st ∧
          (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st
      | .global _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ h _ _ =>
      let kv := (h, gLeader st, rb st)
      Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h1, hVC⟩ := h1
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 hloc hQ hVC ⊢
  obtain ⟨hV, hlowRB, hlowRB'⟩ := hVC
  have hV' := hV
  obtain ⟨hRF, hLen', -, -, hhs', hhl, hP, hLn, hDBl, -, -, hGI, hGI', hTI, -,
    -, -, hDl, hDh, -, hle, hle', -, -, hRLm, hRBm, hlm, hlm'⟩ := hV'
  have hNV := nodeViews_at st h hloc
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  simp only at hS
  generalize nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, hFe, -, -, hCl, -, -,
      hNL, hT', hD'⟩ := hS
  subst hmd
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true :=
    ⟨by rw [hLen]; exact hloc.1, by rw [hNV.2.2.2.2.1]; rfl⟩
  have hml : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hLen]; exact hRF.1.1, (hAll _ hRF.1.1).1.trans hRF.1.2⟩
  have hPm : (mSt st).extra.params.period = period st := by rw [hX]; rfl
  obtain ⟨hex, hex'⟩ := h2
  have hRBe : rb st = rLo st + period st := rfl
  have hn' : st'.nodes[mdest]!.get!.first.second.first.ledger.low < rb st := hlowRB'
  have hAB := aligned_below (st'.nodes[mdest]!.get!.first.second.first.ledger.low)
    (rLo st) (period st) ⟨hP, hlm', hRLm, by gsh_omega⟩
  merge_norm at hAB hex' hn'
  rw [hNL] at hAB hex' hn'
  have hge : st.nodes[mdest]!.get!.first.second.first.ledger.exec ≥ rLo st := by
    by_contra hlt
    have := mc_below_lo (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
        (rLo st) trivial
      ⟨by rw [hPm]; exact hP, by rw [hPm]; exact hRLm, by leaf_norm at *; gsh_omega⟩ hAB
    leaf_norm at *
    gsh_omega
  have hSV := mc_castAt (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
      (mdest, gLeader st, rb st) (rLo st)
    ⟨hmloc.1, hNV.2.2.2.2.1⟩
      ⟨by rw [hPm]; exact hP, by rw [hPm]; exact hRLm, rfl⟩
    ⟨by rw [hPm]; rfl, hge, hex⟩ hlowRB hn' hex'
  have hCK := ck_kept (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (mdest, gLeader st, rb st) hmloc hml
    (fun hdv => hhl
        (by simp only [AbstractCore.DeliversVote] at hdv; exact hdv.1))
  have := (hCK.2.2 ⟨by rw [hSm]; exact hstab, hSV⟩)
  rw [← hCk, hTm, hDm] at this
  exact this

end ReplicatedLogServiceRestriction
