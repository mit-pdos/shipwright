import Lib4H.HotStuffLogService.FetchDecideFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace FetchDecideFacts2

open LiveRef LiveGlue
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT

variable {M CS P1 P2 Nonce : Type}

theorem nextNode_decided_le {Private : Type} {P PL PC : AbstractChainState.QC → Prop}
    (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) (id : NodeID)
    (node : AbstractChainState.Node) (hn : AbstractChainState.Inv P PL PC node) :
    AbstractChainState.QCLe node.decidedQC
      (AbstractChainState.nextNode pcall crypto st tr id node).decidedQC := by
  unfold AbstractChainState.nextNode
  split
  · split
    · exact AbstractChainState.nextNodeLocal_decided_le pcall crypto st tr node hn
    · exact AbstractChainState.QCLe.refl _
  · exact AbstractChainState.QCLe.refl _

theorem missingFrom_moved (cert : View → Option Block) (s s' : Dafny.Map View Block)
    (f f' : Nat) (hst' : ∀ v b, s'.get? v = some b → cert v = some b)
    (hss : ∀ v b, s.get? v = some b → s'.get? v = some b)
    (hwf : AbstractChain.ChainWellFormed cert) (hff : f ≤ f') :
    ∀ k (blk : Block) (w v : View), blk.height = k → cert w = some blk →
      AbstractChainState.missingFrom s blk f = some v → s'.get? v = none →
      AbstractChainState.missingFrom s' blk f' = some v ∨
        ∃ pb, cert v = some pb ∧ pb.height < f' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro blk w v hk hc hm hv'
  by_cases h1' : blk.height ≤ f'
  · obtain ⟨pb, hcp, -, -, hlt, -⟩ := missingFrom_chain cert s f
      (fun u b h => hst' u b (hss u b h)) hwf _ blk w v rfl hc hm
    exact Or.inr ⟨pb, hcp, by omega⟩
  have h1 : ¬ blk.height ≤ f := by omega
  rw [AbstractChainState.missingFrom, if_neg h1] at hm
  rw [AbstractChainState.missingFrom, if_neg h1']
  have hpo := hwf w blk hc
  unfold AbstractChain.ParentOk at hpo
  cases hp : blk.parentView with
  | none => simp only [hp] at hm; cases hm
  | some p =>
    simp only [hp] at hm hpo
    obtain ⟨-, pb, hcp, hhp⟩ := hpo
    cases hs : s.get? p with
    | none =>
      simp only [hs, Option.some.injEq] at hm
      subst hm
      simp [hv']
    | some pb' =>
      have h2 := hst' p pb' (hss p pb' hs)
      rw [hcp] at h2
      obtain rfl := Option.some.inj h2
      simp only [hs] at hm
      rw [dif_pos (by omega)] at hm
      simp only [hss p _ hs]
      rw [dif_pos (by omega)]
      exact ih pb.height (by omega) pb p v rfl hcp hm hv'

theorem blockOk_of_cert (cert : View → Option Block) (store : Dafny.Map View Block)
    (hst : ∀ v b, store.get? v = some b → cert v = some b)
    (hwf : AbstractChain.ChainWellFormed cert) {w : View} {b : Block} (hc : cert w = some b) :
    AbstractChainState.BlockOk store b := by
  intro hpos
  have hpo := hwf w b hc
  unfold AbstractChain.ParentOk at hpo
  cases hp : b.parentView with
  | none => simp only [hp] at hpo; omega
  | some p =>
    simp only [hp] at hpo
    obtain ⟨-, pb, hcp, hh⟩ := hpo
    refine ⟨p, rfl, fun pb' hs => ?_⟩
    have e := hst p pb' hs
    rw [hcp] at e
    obtain rfl := Option.some.inj e
    omega

theorem storeOk_of_cert (cert : View → Option Block) (store : Dafny.Map View Block)
    (hst : ∀ v b, store.get? v = some b → cert v = some b)
    (hwf : AbstractChain.ChainWellFormed cert) : AbstractChainState.StoreOk store :=
  fun _ _ h => blockOk_of_cert cert store hst hwf (hst _ _ h)

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem decidedCovers_next (src : NodeID) {node node' : Node} {h : Nat}
    (hI : InvarLive wf pcall0 crypto codec st)
    (hI' : InvarLive wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node')
    (hdc : DecidedCovers node.first.second h) :
    DecidedCovers node'.first.second h := by
  obtain ⟨dh, hdh, hle⟩ := hdc
  obtain ⟨d, hd, hdh2⟩ := Option.bind_eq_some_iff.mp hdh
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hdh2
  have hj := (node_join wf pcall0 crypto codec st tr qy hn hn').1
  have hInv := (hI.1.1.2.2.2 src node hn).1
  have hL := hInv.2
  have hL' := (hI'.1.1.2.2.2 src node' hn').1.2
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  have hq := nextNode_decided_le (csPC pcall0 codec) crypto (csSt st)
    (JoinStep.csTr wf crypto codec st tr qy) src node.first.second hInv
  rw [← hj] at hq
  obtain ⟨d', hd', hvle⟩ := hq d hd
  have hPd := hL.decided.2.1 d hd
  have hPd' := hL'.decided.2.1 d' hd'
  obtain ⟨b', hb', hhb⟩ := hmono hI'.1.1.1 (InvarChain.certP_mono hg hPd.1)
    (InvarChain.certPC_mono hg hPd.2.2) hPd'.1 hvle hb
  exact decidedCovers_of hd' hb' (Nat.le_trans hle hhb)

theorem missingMoved_of (src : NodeID) {node node' : Node}
    (hinv : Invar wf pcall0 crypto codec st)
    (hinv' : Invar wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node')
    (hu : DecidedViewUnique st.extra.first.first) {v : View}
    (hv : AbstractChainState.missing node.first.second = some v)
    (htc : node'.first.second.target = node.first.second.target)
    (hne : AbstractChainState.missing node'.first.second ≠ some v) :
    (node'.first.second.store.get? v).isSome = true ∨
    gapCountV (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        node'.first.second (targetH node.first.second) <
      gapCountV st.extra.first.first node.first.second (targetH node.first.second) := by
  by_cases hsv : (node'.first.second.store.get? v).isSome = true
  · exact Or.inl hsv
  right
  have hsv' : node'.first.second.store.get? v = none := Option.not_isSome_iff_eq_none.mp hsv
  have hfm : node.first.second.frontier ≤ node'.first.second.frontier := by
    rw [(node_join wf pcall0 crypto codec st tr qy hn hn').1]
    exact (nextNode_frontier _ crypto _ _ _ _).1
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  have hI := hinv.2.2.2 src node hn
  have hI' := hinv'.2.2.2 src node' hn'
  have hkv := storeKeptV_next wf pcall0 crypto codec st tr qy hinv hn hn'
  have hss : ∀ u b, node.first.second.store.get? u = some b →
      node'.first.second.store.get? u = some b := by
    intro u b h
    have h1 := hkv u (by rw [h]; rfl)
    cases h2 : node'.first.second.store.get? u with
    | none => rw [h2] at h1; cases h1
    | some b' =>
      have e1 := storeCert hI' h2
      rw [hg.2.1 u b (storeCert hI h)] at e1
      rw [Option.some.inj e1]
  have hm0 := hv
  unfold AbstractChainState.missing at hm0 hne
  rw [htc] at hne
  cases hq : node.first.second.target with
  | none => simp [hq] at hm0
  | some q =>
    obtain ⟨c, val⟩ := q
    cases hb : HotStuffBlock.blockOfValue val with
    | none => simp [hq, hb] at hm0
    | some b0 =>
      simp only [hq, hb] at hm0 hne
      obtain ⟨hP, -, -⟩ := hI.1.2.decided.1 (c, val) hq
      have hcert : st.extra.first.first.certified c.view = some b0 := hP.2.2.trans hb
      rcases missingFrom_moved _ _ _ _ _ (fun u b h => storeCert hI' h) hss hinv'.1.1 hfm _ b0
          c.view v rfl (hg.2.1 _ _ hcert) hm0 hsv' with h | ⟨pb, hcp, hlt⟩
      · exact absurd h hne
      obtain ⟨n, hn1, hfn, hdn, hnone⟩ := fetchedDecidedView_of hinv hn v hv
      have hnlt : n < node'.first.second.frontier := by
        obtain ⟨-, -, b, -, -, hcb, -, hbn⟩ := hdn
        rw [hg.2.1 _ _ hcb] at hcp
        rw [← hbn, Option.some.inj hcp]; exact hlt
      have hdv := decidedView_next wf pcall0 crypto codec st tr qy
      unfold gapCountV
      refine PhaseViews.countP_lt_of_imp _ _ _ (gapPV_imp hfm hkv hdv)
        (x := n) (List.mem_range.mpr (Nat.lt_succ_of_le hn1)) ?_ ?_
      · unfold gapPV
        simp only [decide_eq_true_eq]
        refine ⟨hfn, fun ⟨u, hu1, hu2⟩ => ?_⟩
        rw [hu _ _ _ hu1 hdn, hnone] at hu2
        simp at hu2
      · unfold gapPV
        simp only [decide_eq_false_iff_not, not_and]
        intro h; omega

end Steps

end FetchDecideFacts2

end HotStuffLogServiceRestriction
