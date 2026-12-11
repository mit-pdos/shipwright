import Lib4.ReplicatedLogService.WinRound4

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow (dueBoundOf)
open CoreKept

namespace ReplicatedLogServiceRestriction

theorem tsgmax_core {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    tsgmax st = CoreSH.tsgmax (lsView st) := rfl
theorem vAsks_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) :
    vAsks st h = CoreSH.vAsks (lsView st) (gLeader st) h := rfl
theorem askG_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) :
    askG st h = CoreSH.askG (lsView st) (gLeader st) h := rfl
theorem tsg_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) :
    tsg st h = CoreSH.tsg (lsView st) (gLeader st) h := rfl
theorem tsGs_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    tsGs st th = CoreSH.tsGs (lsView st) (gLeader st) th := rfl
theorem tshg_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    tshg st th = CoreSH.tshg (lsView st) (gLeader st) th := rfl
theorem NAnsAny_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    NAnsAny st th = CoreSH.NAnsAny (lsView st) th := rfl
theorem NAnsIs_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th v : Nat) :
    NAnsIs st th v = CoreSH.NAnsIs (lsView st) th v := rfl
theorem nAns_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    nAns st th = CoreSH.nAns (lsView st) th := rfl
theorem dN_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    dN st th = CoreSH.dN (lsView st) (gLeader st) th := rfl

set_option linter.unnecessarySeqFocus false

private theorem gsc_rfsh {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src at_ : NodeID}
    (h : RoundFactsSH wf pcall0 codec st src at_) :
    GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st ∧ NodesOk wf st ∧
      GBase st src at_ ∧ LOk st := by
  obtain ⟨hi, hb, hf⟩ := h
  obtain ⟨_, _, _, hn, _, _, _, _, _, _, _, _, _, _, hg, _, _, ht, -⟩ := hi
  exact ⟨hg, hf, ht, hn, hb, hb.2.2.1, hb.2.2.2.1⟩

private theorem gsc_tick_eq {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : GoodTickRel st st') : st' = { st with time := st.time + 1 } := by
  obtain ⟨hn, hv, hc, hs, hd, ht, -⟩ := h
  obtain ⟨s1, d1, t1, ⟨v1, c1⟩, n1⟩ := st'
  obtain ⟨s0, d0, t0, ⟨v0, c0⟩, n0⟩ := st
  simp only at hn hv hc hs hd ht
  subst hn hv hc hs hd ht
  rfl

private theorem gsc_tick_maxEpoch {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : maxEpoch { st with time := t } = maxEpoch st :=
  maxEpoch_same_nodes st { st with time := t } st.nodes.length rfl
private theorem gsc_tick_gLeader {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : gLeader { st with time := t } = gLeader st := by
  unfold gLeader; rw [gsc_tick_maxEpoch]

private theorem gsc_timeout_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (dest : Nat)
    (c : CoreAPI.Context)
    (t : Time) (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest c (.timeout t), abs⟩ node
    n'.ledger = node.ledger := by
  simp only [AbstractCore.nextNodeLocal]
  split
  · rfl
  · simp only [AbstractCore.suspect]
    split_ifs <;> rfl

private theorem gsc_rLh_step {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (hL : gLeader st' = gLeader st) (hD : st'.delay = st.delay)
    (hP : st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (hlow : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low)
    (hA : gLeader st ∈ st'.nodes[h]!.get!.first.second.first.answered →
      gLeader st ∈ st.nodes[h]!.get!.first.second.first.answered ∧
      st'.nodes[h]!.get!.first.second.first.answered.get! (gLeader st) =
        st.nodes[h]!.get!.first.second.first.answered.get! (gLeader st)) :
    rLh st' h ≤ rLh st h := by
  unfold rLh
  simp only [hL, hD, hP]
  split_ifs with h1 h2
  · obtain ⟨_, he⟩ := hA h1.1
    rw [he]
  · obtain ⟨hm, he⟩ := hA h1.1
    exact absurd ⟨hm, by rw [← he]; gsh_omega⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

private theorem gsc_ans_le {P1 P2 P4 : Type} (st : State P1 P2 P4) (th x : Nat)
    (hLOk : LOk st) (hx : x ≥ th)
    (hm : Dafny.IMap.Mem st.extra.first.second.first.stablereach (gLeader st, x)) :
    AnsAny st th ∧
      ans st th ≤ (st.extra.first.second.first.stablereach (gLeader st, x)).get! := by
  have hA : AnsAny st th := ⟨x, hx, hm⟩
  obtain ⟨v, hv⟩ := ans_exists st th x hLOk ⟨hx, hm⟩
  refine ⟨hA, ?_⟩
  unfold ans
  simp only [hA, ↓reduceIte, show ∃ v, AnsIs st th v from ⟨v, hv⟩, ↓reduceDIte]
  exact (Classical.choose_spec (show ∃ v, AnsIs st th v from ⟨v, hv⟩)).2 x
      ⟨hx, hm⟩

theorem askG_in {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (h1 : GoodInvar st ∧ ClocksFresh st) (h2 : LOk st) :
    st.time ≤ askG st h ∧ askG st h + 1 ≤ st.time + cm st :=
  CoreSH.askG_in (lsView st) (gLeader st) h (dueBound_in st (gLeader st) h1 h2)

theorem tsg_in {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (h1 : GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st) (h2 : LOk st)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    st.time + st.delay + 1 ≤ tsg st h ∧ tsg st h ≤ st.time + tsgmax st :=
  CoreSH.tsg_in (lsView st) (gLeader st) h
    (dueBound_in st (gLeader st) ⟨h1.1, h1.2.1⟩ h2)
    ((h1.2.2.2.2.2.2.2.2 h h3).1 (gLeader st))

theorem tshg_in {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat)
    (h1 : GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st) (h2 : LOk st)
    (h3 : cands st th ≠ ∅) :
    st.time ≤ tshg st th ∧ tshg st th ≤ st.time + tsgmax st :=
  CoreSH.tshg_in (lsView st) (gLeader st) th
    (fun x hx => by
      simp only [CoreSH.cands, Finset.mem_filter, Finset.mem_range] at hx
      exact tsg_in st x h1 h2 ⟨hx.1, hx.2.1⟩) h3

theorem tsg_mono_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (hL : gLeader st' = gLeader st)
    (h3 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h4 : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low)
    (h5 : rLh st' h ≤ rLh st h)
    (h6 : dueBound st' (gLeader st) ≤ dueBound st (gLeader st))
    (h7 : AsksKept st st' h) : tsg st' h ≤ tsg st h :=
  CoreSH.tsg_mono_pure (lsView st) (lsView st') (gLeader st) (gLeader st') hL h
    h3 h4 h5 h6 h7

theorem tsg_limited {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (h : NodeID)
    (h1 : GoodInvar st' ∧ ClocksFresh st' ∧ LOk st')
    (h3 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h4 : st.time < rLh st h ∧ rLh st' h ≤ rLh st h) :
    tsg st' h ≤ tsg st h :=
  CoreSH.tsg_limited (lsView st) (lsView st') (gLeader st) (gLeader st') h h3 h4
    (askG_in st' h ⟨h1.1, h1.2.1⟩ h1.2.2)

theorem dC_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_) :
    st.time ≤ dC pcall0 codec st ∧ dC pcall0 codec st ≤ st.time + cC st := by
  obtain ⟨hg, hf, ht, -, -, hl⟩ := gsc_rfsh h1
  have hN : st.time ≤ dN st (thC pcall0 codec st) ∧
      dN st (thC pcall0 codec st) + 1 ≤ st.time + cm st :=
    CoreSH.dN_in (lsView st) (gLeader st) _
      (dueBound_in st (gLeader st) ⟨hg, hf⟩ hl)
  unfold dC cC
  simp only
  split_ifs with hc
  · have := tshg_in st _ ⟨hg, hf, ht⟩ hl hc
    constructor <;> gsh_omega
  · constructor <;> gsh_omega

theorem dC_tick {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_) (h2 : GoodTickRel st st') :
    dC pcall0 codec st' = dC pcall0 codec st := by
  have hT := h2
  obtain rfl := gsc_tick_eq st st' h2
  have hck := hT.2.2.2.2.2.2.2.2.1
  have hfr := hT.2.2.2.2.2.2.2.2.2.1
  have hsr := hT.2.2.2.2.2.2.2.2.2.2.2.1
  have hth : thC pcall0 codec { st with time := st.time + 1 } =
      thC pcall0 codec st := by
    unfold thC lMerge; rw [gsc_tick_maxEpoch, gsc_tick_gLeader]
  have hcands : ∀ th, cands { st with time := st.time + 1 } th = cands st th :=
    fun _ => rfl
  have htshg : ∀ th, tshg { st with time := st.time + 1 } th = tshg st th := by
    intro th
    rw [tshg_core, tshg_core, gsc_tick_gLeader]
    exact CoreSH.tshg_tick (lsView st) (gLeader st) th hck hfr hsr
  have hdN : ∀ th, dN { st with time := st.time + 1 } th = dN st th := by
    intro th
    rw [dN_core, dN_core, gsc_tick_gLeader]
    exact CoreSH.dN_tick (lsView st) (gLeader st) th hsr
  have htm : tsgmax { st with time := st.time + 1 } = tsgmax st := rfl
  unfold dC
  simp only [hth, hcands, htshg, hdN, htm]

theorem tsg_step_other_of {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (h : NodeID)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      (match tr.base with | .local_ dest _ _ => h ≠ dest | .global _ => True))
    (hF : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
      gLeader (nextState wf pcall0 cparams crypto codec st tr qy) =
        gLeader st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gLeader st' = gLeader st ∧
    st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
    tsg st' h ≤ tsg st h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  obtain ⟨hP2, hCG, hloc, -, -⟩ := h1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
      qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  simp only at h2 h3 hloc
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx lt, ab⟩ qy (gLeader st) ⟨hloc, hQ.1⟩
    ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  have hh :=
      mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy h ⟨hloc, hQ.1⟩ h3
  have hS :=
      mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy ⟨hloc, hQ.1⟩
  have hFr :=
      step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩ qy
  have hM := mc_local wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy hloc hQ.1
  simp only [false_and, ↓reduceIte] at hF hl hh hS hFr hM ⊢
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = st' at *
  generalize mTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, -, -, -⟩, hLen, hAll, hmd, -, hCk, hFe, -⟩ := hS
  subst hmd
  have hAK := asksKept_at (mpc pcall0 codec) crypto
    (coreCodec codec) st st' (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ h ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
    ⟨h3.1, h3.2.1, by rw [hLen]; exact h3.1, (hAll h h3.1).1.trans h3.2.1⟩
    ⟨by rw [hLen]; exact hloc.1, (hAll mdest hloc.1).1.trans hloc.2⟩ hX hCk hFe
    ⟨fun c _ hdv => h3.2.2
     (by simp only [AbstractCore.DeliversVote] at hdv; exact hdv.1.symm),
     fun hc => h3.2.2 (by simp only at hc; exact hc.1.symm)⟩
  have hRL : rLh st' h = rLh st h := by
    unfold rLh; rw [hh.2.2.1, hF.2, hFr.2.1, hM.1]
  refine ⟨hF.1, hF.2, hh.1, hh.2.1, ?_⟩
  exact tsg_mono_pure st st' h hF.2 ⟨hFr.2.2.2.2, hFr.2.1, hM.1⟩
    (by rw [hh.2.2.1]) (le_of_eq hRL) (le_of_eq hl.2.2.2.2.2) hAK

theorem tsg_step_h_of {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (th : Nat)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : match tr.base with | .local_ dest _ _ => dest ∈ cands st th
                              | .global _ => False)
    (h4 : RoundFactsSH wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (hF : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
      gLeader (nextState wf pcall0 cparams crypto codec st tr qy) =
        gLeader st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gLeader st' = gLeader st ∧
    match tr.base with
    | .local_ h _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
      (tsg st' h ≤ tsg st h ∨
        (AnsAny st' th ∧ max2 (ans st' th + 1) st'.time ≤ tsg st h))
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hb', hgl⟩ := hF
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hLOk' : LOk (nextState wf pcall0 cparams crypto codec st tr qy) :=
      gBase_lOk _ src at_ hb'
  have hCF : ClocksFresh st := hP2.2.1
  obtain ⟨hGI, -, hTI, -, -, -⟩ := gsc_rfsh (⟨hIH, hCG.1, hCF⟩ :
    RoundFactsSH wf pcall0 codec st src at_)
  obtain ⟨hGI', hCF', -, -, -, -⟩ := gsc_rfsh h4
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 h3 hloc hQ
  have hc := Finset.mem_filter.mp h3
  have hhr := Finset.mem_range.mp hc.1
  have hTS := tsg_in st h ⟨hGI, hCF, hTI⟩ hLOk ⟨hhr, hc.2.1⟩
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ h ctx lt, ab⟩ (some q) (gLeader st) ⟨hloc, rfl⟩
    ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ h ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
  have hM := mc_local wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) hloc rfl
  have hNB := mc_not_both_at wf pcall0 cparams crypto codec st
    ⟨.local_ h ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩ hQ.2
  have hMS := mTr_shape wf pcall0 cparams crypto codec st
      ⟨.local_ h ctx lt, ab⟩ (some q)
  simp only at hl hS hM hNB hMS hLOk' hGI' hCF' hb' hgl ⊢
  generalize nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, hFe, -, hSt, hCl, hLen',
      hhs', hNL, hT', hD'⟩ := hS
  subst hmd
  have hhm : (mSt st).nodes[mdest]!.isSome = true :=
      (hAll mdest hhr).1.trans hloc.2
  have hn : (mSt st).nodes[mdest]!.get! =
      CoreView.mergeNode st.nodes[mdest]!.get!.first.second :=
      (hAll mdest hhr).2 hloc.2
  have hLms : (mSt st).nodes[gLeader st]!.isSome = true :=
      (hAll _ hLOk.1).1.trans hLOk.2
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true := ⟨by rw [hLen]; exact hhr, hhm⟩
  have hDBeq := hl.2.2.2.2.2
  suffices hfin : tsg st' mdest ≤ tsg st mdest ∨
      (AnsAny st' th ∧ max2 (ans st' th + 1) st'.time ≤ tsg st mdest) by
    exact ⟨hb', hgl, hLen', hhs', hfin⟩
  have hMono : AsksKept st st' mdest → rLh st' mdest ≤ rLh st mdest →
      st'.nodes[mdest]!.get!.first.second.first.ledger.low ≥
        st.nodes[mdest]!.get!.first.second.first.ledger.low →
      tsg st' mdest ≤ tsg st mdest :=
    fun hAK hR hlo => tsg_mono_pure st st' mdest hgl ⟨hT', hD', hM.1⟩ hlo hR
      (le_of_eq hDBeq) hAK
  have hLowNT : (∀ t, mlt ≠ .timeout t) →
      st'.nodes[mdest]!.get!.first.second.first.ledger.low ≥
        st.nodes[mdest]!.get!.first.second.first.ledger.low := by
    intro hnt
    have hL := mc_ledger (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩
        (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) trivial
    simp only at hL
    merge_norm
    rw [hNL, hL]
    split_ifs with hif
    · cases mlt with
      | timeout t => exact absurd rfl (hnt t)
      | _ => exact hif.elim
    have := step_stop mctx.wellformed (mSt st).extra.params.issuers
      (mSt st).extra.params.period
      st.nodes[mdest]!.get!.first.second.first.ledger (mctx.record) (mctx.run)
    have := (ledgerAfter_grows (lpc pcall0 codec)
      (mSt st).extra.priv
      (ExecutionLedger.step mctx.wellformed (mSt st).extra.params.issuers
        (mSt st).extra.params.period
        st.nodes[mdest]!.get!.first.second.first.ledger (mctx.record)
          (mctx.run)).1 (mctx.stable)).2.1
    simp only at *
    (leaf_norm at *; gsh_omega)
  cases mlt with
  | timeout t =>
    have hK :=
      gsc_timeout_keeps (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      mdest mctx t mab (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
    simp only at hK
    have hans :=
      gsh_timeout_answered (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      mdest mctx t mab (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
    have hlo : st'.nodes[mdest]!.get!.first.second.first.ledger.low =
        st.nodes[mdest]!.get!.first.second.first.ledger.low := by
      merge_norm; rw [hNL, hK]
    have hR := gsc_rLh_step st st' mdest hgl hD' hM.1 (le_of_eq hlo.symm)
      (fun hm => by merge_norm at hm ⊢; rw [hNL, hans] at hm ⊢; exact ⟨hm, rfl⟩)
    have hAK := asksKept_at (mpc pcall0 codec) crypto
      (coreCodec codec) st st' (mSt st)
      ⟨.local_ mdest mctx (.timeout t), mab⟩ mdest
        ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
      ⟨hhr, hloc.2, by rw [hLen]; exact hhr, hhm⟩ hmloc hX hCk hFe
      ⟨fun c _ hdv => by
        simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at hdv,
       fun hc => by simp [EnumeratedNetwork.transitionEvent] at hc⟩
    exact Or.inl (hMono hAK hR (le_of_eq hlo.symm))
  | interrupt =>
    have hP := mc_post (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx .interrupt, mab⟩
        (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) (fun h => h)
    simp only at hP
    have hans : st'.nodes[mdest]!.get!.first.second.first.answered =
        st.nodes[mdest]!.get!.first.second.first.answered := by
      merge_norm
      rw [hNL, hP.2.2.2.2.2.2.2.2.2.2]
      simp [mcAnswered, AbstractCore.answered,
        AbstractCore.staleAsker, EnumeratedNetwork.transitionEvent]
    have hlo := hLowNT (fun t h => by cases h)
    have hR := gsc_rLh_step st st' mdest hgl hD' hM.1 hlo
      (fun hm => by rw [hans] at hm ⊢; exact ⟨hm, rfl⟩)
    have hAK := asksKept_at (mpc pcall0 codec) crypto
      (coreCodec codec) st st' (mSt st)
      ⟨.local_ mdest mctx .interrupt, mab⟩ mdest
        ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
      ⟨hhr, hloc.2, by rw [hLen]; exact hhr, hhm⟩ hmloc hX hCk hFe
      ⟨fun c _ hdv => by
        simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at hdv,
       fun hc => by simp [EnumeratedNetwork.transitionEvent] at hc⟩
    exact Or.inl (hMono hAK hR hlo)
  | message cr sr msg ps =>
    have hevt : EnumeratedNetwork.transitionEvent crypto
        (.local_ mdest mctx (.message cr sr msg ps)) =
        .message msg (EnumeratedNetwork.signMessages crypto ps sr) := rfl
    have hNB' : ((mpc pcall0 codec).ckvote
        (mSt st).extra.priv msg
        (EnumeratedNetwork.signMessages crypto ps sr)).isSome = true →
        ((mpc pcall0 codec).fetch msg).isNone = true := by
      cases lt with
      | message cr' sr' msg' ps' =>
        simp only at hMS
        have he := hMS.2.2.2
        rw [← he, hevt] at hNB
        exact hNB
      | interrupt => exact False.elim (by simpa using hMS.2.2)
      | timeout _ => exact False.elim (by simpa using hMS.2.2)
    have hlo := hLowNT (fun t h => by cases h)
    have hP := mc_post (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
        (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) (fun h => h)
    simp only at hP
    have hans : st'.nodes[mdest]!.get!.first.second.first.answered =
        AbstractCore.answered (mpc pcall0 codec)
          (mSt st).extra.priv (mSt st).extra.params (mSt st).nodes.length
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) mdest
          (.message msg (EnumeratedNetwork.signMessages crypto ps sr))
          (mcNow (mSt st) ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)) := by
      merge_norm
      rw [hNL, hP.2.2.2.2.2.2.2.2.2.2]
      rfl
    by_cases hY :
        AbstractCore.staleAsker (mpc pcall0 codec)
        (mSt st).extra.priv
        (mSt st).nodes.length
          (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) mdest
        (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) =
          some (gLeader st) ∧
      AbstractCore.MayAnswer
        (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
        (mSt st).extra.params (gLeader st)
        (mcNow (mSt st) ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second))
    ·
      have hSS : AbstractCore.SendsStable
          (mpc pcall0 codec) crypto (mSt st)
          ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
          (gLeader st, st.nodes[mdest]!.get!.first.second.first.ledger.low) := by
        refine Or.inl ?_
        unfold AbstractCore.SendsStableAns
        simp only [hn]
        exact ⟨hY.1, hY.2, rfl⟩
      have hSK := (st_kept (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
        (gLeader st, st.nodes[mdest]!.get!.first.second.first.ledger.low) hmloc
        ⟨by rw [hLen]; exact hLOk.1, hLms⟩ (fun hD => h2 hD.1)).2.2
        ⟨by rw [hSm]; exact hP2.1.2.2.1, hSS⟩
      rw [← hSt, hTm, hDm] at hSK
      have hAl :=
        gsc_ans_le st' th st.nodes[mdest]!.get!.first.second.first.ledger.low
        hLOk' hc.2.2 (by rw [hgl]; exact hSK.1)
      rw [hgl] at hAl
      refine Or.inr
        ⟨hAl.1, gsh_max2_le _ _ _ (by have := hSK.2; have := hAl.2; gsh_omega)
        (by rw [hT']; gsh_omega)⟩
    ·
      have hAk : gLeader st ∈ st'.nodes[mdest]!.get!.first.second.first.answered →
          gLeader st ∈ st.nodes[mdest]!.get!.first.second.first.answered ∧
          st'.nodes[mdest]!.get!.first.second.first.answered.get! (gLeader st) =
            st.nodes[mdest]!.get!.first.second.first.answered.get!
              (gLeader st) := by
        rw [hans]
        unfold AbstractCore.answered
        simp only
        split
        next av hav =>
          split_ifs with hmay
          · exact gsh_answered_insert_keep _ av (gLeader st) _
              (fun e => hY ⟨by rw [hav, e], by rw [← e]; exact hmay⟩)
          · exact fun hm => ⟨hm, rfl⟩
        · exact fun hm => ⟨hm, rfl⟩
      have hR := gsc_rLh_step st st' mdest hgl hD' hM.1 hlo hAk
      by_cases hdvdf :
          (∃ c, 0 < c ∧ c ≤ st.nodes[mdest]!.get!.first.second.first.ledger.low ∧
          AbstractCore.DeliversVote
            (mpc pcall0 codec) crypto (mSt st)
            ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
              (gLeader st, mdest, c)) ∨
        (∃ s, s < st.nodes[mdest]!.get!.first.second.first.ledger.low ∧
          (mpc pcall0 codec).fetch msg = some (gLeader st, s))
      ·
        have hlL : gLeader st < (mSt st).nodes.length := by
          rw [hLen]; exact hLOk.1
        have hSA : AbstractCore.staleAsker
            (mpc pcall0 codec) (mSt st).extra.priv
            (mSt st).nodes.length
              (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) mdest
            (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) =
              some (gLeader st) := by
          rcases hdvdf with ⟨c, hc0, hcl, hdv⟩ | ⟨s, hs, hf⟩
          · simp only [AbstractCore.DeliversVote, hevt] at hdv
            exact staleAsker_l _ _ _ _ mdest _ (gLeader st) c
              ⟨hlL, fun e => h2 (Eq.symm e), hc0, hcl⟩
              (Or.inl ⟨hdv.2.1, hdv.2.2.1, hdv.2.2.2, hNB' hdv.2.1⟩)
          · exact staleAsker_l _ _ _ _ mdest _ (gLeader st) 1
              ⟨hlL, fun e => h2 (Eq.symm e), Nat.one_pos,
                by (leaf_norm at *; gsh_omega)⟩
                (Or.inr ⟨s, hs, hf⟩)
        have hnm := fun hm => hY ⟨hSA, hm⟩
        have hnow := mcNow_fresh st (mSt st)
          ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
          (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) hCF hloc
            ⟨hX, hTm⟩
        have hlt : st.time < rLh st mdest := by
          simp only [AbstractCore.MayAnswer, not_or, not_not, not_lt,
              imp_false] at hnm
          obtain ⟨hm1, hm2, hm3⟩ := hnm
          unfold rLh
          rw [ite_eq_left ⟨hm1, hm2⟩]
          rw [hX] at hm3
          (leaf_norm at *; gsh_omega)
        exact Or.inl (tsg_limited st st' mdest ⟨hGI', hCF', hLOk'⟩
          ⟨hT', hD', hM.1⟩ ⟨hlt, hR⟩)
      · have hAK := asksKept_at (mpc pcall0 codec) crypto
          (coreCodec codec) st st'
          (mSt st) ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩ mdest
          ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
            ⟨hhr, hloc.2, by rw [hLen]; exact hhr, hhm⟩ hmloc hX hCk hFe
          ⟨fun c hc hdv => hdvdf (Or.inl ⟨c, hc.1, hc.2, hdv⟩),
           fun hcd => hdvdf (Or.inr hcd.2)⟩
        exact Or.inl (hMono hAK hR hlo)

theorem nAns_step {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (th : Nat)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : match tr.base with
      | .local_ dest _ _ => ∀ x : Nat, x ≥ th →
        ¬ DeliversStable (mpc pcall0 codec) crypto (mSt st)
          (mTr wf pcall0 cparams crypto codec st tr qy) (dest, x)
      | .global _ => False)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    (∀ d x : Nat, d < st.nodes.length ∧ st.nodes[d]!.isSome = true ∧ x ≥ th ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (d, x) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (d, x) ∧
      (st'.extra.first.second.first.stablereach (d, x)).get! ≤
        (st.extra.first.second.first.stablereach (d, x)).get!) ∧
    (NAnsAny st th → NAnsAny st' th ∧ nAns st' th ≤ nAns st th) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ dest ctx lt =>
  have hloc : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := h1.1
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy h1
  have hFr :=
      step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩ qy
  simp only at h2
  simp only [false_and, ↓reduceIte] at hS hFr ⊢
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = st' at *
  generalize mTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, -, -, -⟩, hLen, hAll, hmd, -, -, -, -, hSt, -⟩ := hS
  subst hmd
  have hK : ∀ d x : Nat, d < st.nodes.length ∧ st.nodes[d]!.isSome = true ∧
      x ≥ th ∧ Dafny.IMap.Mem st.extra.first.second.first.stablereach (d, x) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (d, x) ∧
      (st'.extra.first.second.first.stablereach (d, x)).get! ≤
        (st.extra.first.second.first.stablereach (d, x)).get! := by
    rintro d x ⟨hd, hds, hx, hm⟩
    have hnd : ¬ DeliversStable (mpc pcall0 codec) crypto (mSt st)
        ⟨.local_ mdest mctx mlt, mab⟩ (d, x) := by
      intro hD
      have hdl : mdest = d := hD.1
      subst hdl
      exact h2 x hx hD
    have hK := (st_kept (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (d, x)
      ⟨by rw [hLen]; exact hloc.1, (hAll mdest hloc.1).1.trans hloc.2⟩
      ⟨by rw [hLen]; exact hd, (hAll d hd).1.trans hds⟩ hnd).1
    rw [hX] at hK
    rw [hSt]
    exact hK hm
  refine ⟨hK, fun hA => ?_⟩
  exact CoreSH.nAns_mono (lsView st) (lsView st') th
    ⟨hFr.2.2.1, fun d hd => hFr.2.2.2.1 d hd⟩ hK hA

theorem dN_step_other {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (th : Nat)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : match tr.base with
      | .local_ dest _ _ => ∀ x : Nat, x ≥ th →
        ¬ DeliversStable (mpc pcall0 codec) crypto (mSt st)
          (mTr wf pcall0 cparams crypto codec st tr qy) (dest, x)
      | .global _ => False)
    (hF : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
      gLeader (nextState wf pcall0 cparams crypto codec st tr qy) =
        gLeader st) :
    dN (nextState wf pcall0 cparams crypto codec st tr qy) th ≤ dN st th := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hP2, hCG, hloc, -, -⟩ := h1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hN := nAns_step wf pcall0 cparams crypto codec st tr qy th ⟨hloc, hQ.1⟩
    h3 hcore
  have hFr := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  simp only at h2 hloc
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx lt, ab⟩ qy (gLeader st) ⟨hloc, hQ.1⟩
    ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  simp only [false_and, ↓reduceIte] at hl hFr hN
  rw [dN_core, dN_core]
  exact CoreSH.dN_mono_pure (lsView st)
    (lsView (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩ qy))
    (gLeader st) _ hF.2 th ⟨hFr.2.2.1, fun d hd => hFr.2.2.2.1 d hd⟩
    ⟨hFr.2.2.2.2, hFr.2.1⟩ (le_of_eq hl.2.2.2.2.2) hN.1

end ReplicatedLogServiceRestriction
