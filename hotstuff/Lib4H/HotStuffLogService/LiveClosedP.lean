import Lib4H.HotStuffLogService.PhaseGhostP
import Lib4H.HotStuffLogService.ProposedSends
import Lib4H.HotStuffLogService.SrcProposes

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 MeasureV4 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseViewsX
open ViewsHyps (K0Proposable)
open LiveGap (ChainNoGapFrom)

variable {M CS P1 P2 Nonce : Type}

def LeaderLinkedH (st : State P1 P2) : Prop :=
  (∃ d n, HonestNode st.nodes d n) → ClientsMarks.LeaderLinked st

def SrcLinks (st : State P1 P2) : Prop :=
  ClientsMarks.InflightSent st ∧ ClientsMarks.DecidedAboveExec st ∧ LeaderLinkedH st

theorem leaderLinkedH_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hl : InitLinked (Nonce := Nonce) pcall0 st) : LeaderLinkedH st := by
  rintro ⟨d, n, hn⟩
  obtain ⟨cparams, hi, hr⟩ := hl
  refine SrcGuardFacts.leaderLinked_initAt pcall0 cparams hi hr ?_
  have e : st.nodes[d]? = some (some n) := hn
  have h1 := congrArg (fun l : List Bool => l[d]?) hi.1
  simp only [EnumeratedNetwork.honestNodes, List.getElem?_map, e] at h1
  cases hc : cparams[d]? with
  | none => rw [hc] at h1; simp at h1
  | some o =>
    cases o with
    | none => rw [hc] at h1; simp at h1
    | some c => exact ⟨d, c, hc⟩

theorem honest_bwdN (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {id : NodeID} {n' : Node}
    (h : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n') :
    ∃ n, HonestNode st.nodes id n :=
  let ⟨n, hn, _⟩ := JoinStep.next_honest_cases _ _ _ st (rTr wf crypto codec tr qy) h
  ⟨n, hn⟩

theorem srcLinks_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) (hl : LeaderLinkedH st) : SrcLinks st :=
  ⟨ClientsMarks.inflightSent_init hi, ClientsMarks.decidedAboveExec_init hi, hl⟩

theorem srcLinks_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (h : SrcLinks st) :
    SrcLinks (nextState wf pcall0 crypto codec st tr qy) := by
  have hL' : LeaderLinkedH (nextState wf pcall0 crypto codec st tr qy) := by
    rintro ⟨d, n', hn'⟩
    obtain ⟨n, hn⟩ := honest_bwdN wf pcall0 crypto codec st tr qy hn'
    exact SrcGuardFacts.leaderLinked_next wf pcall0 crypto codec st tr qy (h.2.2 ⟨d, n, hn⟩)
  refine ⟨?_, ClientsMarks.decidedAboveExec_next wf pcall0 crypto codec st tr qy h.2.1, hL'⟩
  by_cases hx : ∃ d n, HonestNode st.nodes d n
  · exact ProposedSends.inflightSent_next_holds wf pcall0 crypto codec st tr qy hI hq
      (h.2.2 hx) h.1
  · intro id n' hn'
    obtain ⟨n, hn⟩ := honest_bwdN wf pcall0 crypto codec st tr qy hn'
    exact absurd ⟨id, n, hn⟩ hx

theorem filter3_some {α : Type} (p : α → Bool) (a b c : Option α) (e : α)
    (h : (a.filter p <|> b.filter p <|> c.filter p) = some e) : p e = true := by
  have hf : ∀ (o : Option α) x, o.filter p = some x → p x = true := fun o x h => by
    rw [Option.filter_eq_some_iff] at h; exact h.2
  rcases ha : a.filter p with _ | x
  · rcases hb : b.filter p with _ | y
    · rw [ha, hb] at h; exact hf c e h
    · rw [ha, hb] at h; obtain rfl : y = e := Option.some.inj h; exact hf b _ hb
  · rw [ha] at h; obtain rfl : x = e := Option.some.inj h; exact hf a _ ha
theorem cur_le_pview (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    q.first.second.curView () ≤
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview := by
  show _ ≤ (match (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered with
      | some (v, _) => v | none => q.first.second.curView ())
  split
  · rename_i v pr h
    have := filter3_some _ _ _ _ _ h
    exact Nat.le_of_lt (of_decide_eq_true this)
  · exact le_refl _

def SrcPickRest (p src : NodeID) (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    dest = p →
    ∀ node, HonestNode (chainSt st).nodes dest node → ∀ u,
      dest = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      (chainSt st).extra.send u = none →
      (∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u') →
      ∀ q trctx, qy = some q → ctx = (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first →
        let r := HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest
        r.pview = u →
        ∀ N : Node, HonestNode st.nodes dest N → N.first.first = node →
          (N.second.decided.contains (nextKey st p src) = false ∧
            (nextKey st p src).2 = r.expected (nextKey st p src).1) ∧ PickGood wf q.second r
  | .global _ => True

theorem srcGuardRest_of (p src : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hL : SrcLinks st) (hall : AllHold st (nextKey st p src)) (hHS : ViewsHyps.HeldSub st)
    (hP : SrcPickRest (M := M) (CS := CS) p src wf crypto codec st tr qy) :
    SrcGuardRest (M := M) (CS := CS) p wf crypto codec st tr qy := by
  unfold SrcPickRest at hP
  unfold SrcGuardRest
  cases hbase : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => trivial
  | local_ d c l =>
    rw [hbase] at hP
    intro hdp node hn u hl hs htop q trctx hqq hc r hpv
    obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hn
    obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
    obtain ⟨⟨h4, h5⟩, hG⟩ := hP hdp _ hn u hl hs htop q trctx hqq hc hpv N hN rfl
    obtain ⟨q', trctx', l0, hq', -, -, -, hcs, hcl⟩ :=
      JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv hbase hN
    obtain rfl := Option.some.inj (hq'.symm.trans hqq)
    have hcur : N.first.second.curView ≤ u := by
      have := cur_le_pview wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q'
        trctx.checkRequest
      rw [hcs.1, hpv] at this
      exact this
    have hmem : nextKey st p src ∈ N.second.held := hall d N hN
    have hNu : ¬ ProposalFresh.Unproposable N.second r.pview r.expected (nextKey st p src) := by
      rintro (a1 | a2 | a3 | a4 | a5)
      · exact a1 (hHS d N hN _ hmem)
      · exact absurd ((Dafny.Map.mem_iff_contains _ _).1 hmem) (by rw [a2]; decide)
      · rw [hpv] at a3
        exact ClientsMarks.not_inflight_ge_of hL.1 hN hs hcur _ a3
      · rw [h4] at a4; exact Bool.false_ne_true a4
      · exact a5 h5
    obtain ⟨t, ht⟩ := heldRequest_some_of N.second r.pview r.expected _ hNu
    have hH : HoldsPick q'.second r := ⟨t, by rw [hcl.1]; exact ht⟩
    refine ⟨ClientsMarks.entryKnown_of wf codec _ q' _ hcs, ?_, hH, hG⟩
    unfold LeadsFresh
    rw [hpv]
    exact ClientsMarks.leadsFresh_of (pcall0 := pcall0) (codec := codec)
      (evt := EnumeratedNetwork.transitionEvent crypto tr.base) hL.1 hN hcl (hL.2.2 ⟨d, N, hN⟩) hl.symm hs

def xsP (st : State P1 P2) : Prop :=
  EntryLearned2.EntryProofLearned st ∧ PhaseGhost.HonestEntryLearned st ∧
    TimelyBase.EntryBelowCur st ∧ TimelyBase.CommitEntriesHit st ∧
    TimelyFacts.SendNoneByzLS st ∧ SrcLinks st

theorem xsP_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) (hl : LeaderLinkedH st) : xsP st :=
  ⟨EntryLearned2.entryProofLearned_init hi, EntryLearned.honestEntryLearned_init hi,
    TimelyFacts.entryBelowCur_init hi, TimelyBase.commitEntriesHit_init hi,
    TimelyParams.sendNoneByz_init hi, srcLinks_init hi hl⟩

theorem xsP_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hcl : CoverFacts.HonestCommitLearned st) (h : xsP st) :
    xsP (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨hep, hel, heb, hch, hsn, hsl⟩ := h
  have hcl' := CoverFacts2.honestCommitLearned_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1
    hcl
  exact ⟨EntryArms3.entryProofLearnedStep_holds wf pcall0 crypto codec st tr qy hI.1.1 hq
      hI.1.2.2 hep,
    EntryLearned2.honestEntryLearned_next wf pcall0 crypto codec st tr qy hI.1.1 hq hel hcl'
      (EntryArms3.enterReportsStep_holds wf pcall0 crypto codec st tr qy hI.1.1 hq hI.1.2.2
        hep),
    TimelyFacts.entryBelowCur_next wf pcall0 crypto codec st tr qy hq heb,
    TimelyFacts.commitEntriesHit_next' wf pcall0 crypto codec st tr qy hq
      (TimelyFacts.commitEntryHitAt_of wf pcall0 crypto codec st hI heb) hch,
    TimelyParams.sendNoneByz_next wf pcall0 crypto codec st tr qy hsn,
    srcLinks_next wf pcall0 crypto codec st tr qy hI hq hsl⟩

theorem le_foldr_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (i : Nat) (a : α), l[i]? = some a → f a ≤ (l.map f).foldr max 0
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; exact Nat.le_max_left _ _
  | _ :: l, i + 1, a, h => by
      simp only [List.getElem?_cons_succ] at h
      exact Nat.le_trans (le_foldr_max f l i a h) (Nat.le_max_right _ _)

theorem entriesFinite_of_below {st : State P1 P2} (hE : TimelyBase.EntryBelowCur st) :
    MeasureV5.EntriesFinite st := by
  refine ⟨(st.nodes.map (fun o : Option Node => o.elim 0 (fun n => n.first.second.curView))).foldr
    max 0 + 1, ?_⟩
  intro u hu ⟨id, n, hn, he⟩
  have h1 := hE id n u hn he
  have h2 : n.first.second.curView ≤ _ :=
    le_foldr_max (fun o : Option Node => o.elim 0 (fun n => n.first.second.curView)) st.nodes id
      (some n) hn
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_succ_self _)) (Nat.not_lt.mpr hu)

section Map

variable {learn : State P1 P2 → Nat} {learnTask : State P1 P2 → ProofBuilder.AbstractTask Task}
    {xs : State P1 P2 → Prop}
    {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {params : List (Option ImplParameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)}

theorem ghostStepX (V : LsParams P1 P2)
    (hgk : ∀ value st h src cnt,
      V.gkey value st h src cnt = PhaseGhostP.keyGhostP (h0X wf value) st h src cnt)
    (hgt : ∀ st h src, V.gtask st h src = PhaseGhostP.ctaskGhostP st h)
    (hxs : ∀ st, xs st → xsP st)
    (hscl : ∀ st tr qy h src cnt,
      StepPre (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 crypto codec st tr qy h
        src cnt → LiveCtxCore.SendCoversLock st)
    (hgs : ∀ st tr qy h src cnt,
      StepPre (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 crypto codec st tr qy h
        src cnt → 0 < Task.aComp st h src cnt → GPreX wf pcall0 crypto codec st tr qy h src →
      MeasureV5.advC st = 0 → ProposalGuardAt h wf pcall0 crypto codec st tr qy) :
    GhostStepAt (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 params crypto codec := by
  intro st tr qy h src cnt hp hpos hk hd hh
  have hI := hp.1
  have hx : ExtraX reqValue wf st := hp.2.1.1
  have hcl : CoverFacts.HonestCommitLearned st := hp.2.1.2.2.1
  have hT : xsP st := hxs st hp.2.1.2.2.2.2.2.2.2.2
  have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
  have hall : AllHold st (nextKey st h src) := hp.2.2.2.2.1.2
  have hcnt : Task.frontierOf st h src ≤ cnt := Nat.le_of_eq hp.2.2.2.2.2.symm
  rcases absFair_or_entered wf pcall0 params crypto codec st tr qy h src cnt hcnt
    hx.2.2.2.2.2.1 hall with hf | hent
  · exact Or.inl hf
  have hg : GPreX wf pcall0 crypto codec st tr qy h src := ⟨hI, hq, hx, hk, hd, hh⟩
  have hcl' := CoverFacts2.honestCommitLearned_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1
    hcl
  show _ ∨ _ ∨ _ ∨ lsLess (V.gkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (V.gkey reqValue st h src cnt) ∨
    (V.gkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        V.gkey reqValue st h src cnt ∧
      V.gtask (nextState wf pcall0 crypto codec st tr qy) h src = V.gtask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (V.gtask st h src))
  rw [hgk, hgk, hgt, hgt]
  rcases PhaseGhostP.step_ghostP wf pcall0 params crypto codec st tr qy (h0X wf reqValue) h src
      cnt hcnt hI hq
    { h0Kept := fun hk' => h0X_kept wf pcall0 crypto codec st tr qy h src hI hd
        (congrArg Prod.snd hk')
      vgExists := by
        have hd' : ∃ m, ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st)) m
            (nextKey st h src) := hd
        unfold h0X; rw [dif_pos hd']
        exact CoverFacts2.vgOk_of_execAt _ wf (lenC st) hI.1.1.1.1 (Nat.find_spec hd')
      commitLearned := hcl'
      entryLearned := EntryLearned2.honestEntryLearned_next wf pcall0 crypto codec st tr qy
        hI.1.1 hq hT.2.1 hcl'
        (EntryArms3.enterReportsStep_holds wf pcall0 crypto codec st tr qy hI.1.1 hq hI.1.2.2
          hT.1)
      noGapFrom0 := hx.2.2.2.2.1
      chainStable := chainStable_C st
      core := LiveCtxLinks.liveStepCore_final_q wf pcall0 crypto codec st tr qy hq
          (LiveCtxStep.anyEntered_of hent) hx.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.1
          (LiveCtxInv.votedEntered_of hx.2.2.2.2.2.2.2.2.2.1) hx.2.2.2.2.2.2.2.2.2.2
          (hscl st tr qy h src cnt hp)
      srcProposes := hgs st tr qy h src cnt hp hpos hg
      timelyAt := fun _ hw => TimelyParams.timelyAt_final' wf pcall0 crypto codec st tr qy hI hq
        hT.2.2.2.1 hT.2.2.1 hT.2.2.2.2.1 hent hw
      entriesFinite := entriesFinite_of_below
        (TimelyFacts.entryBelowCur_next wf pcall0 crypto codec st tr qy hq hT.2.2.1)
      hent := hent
      srcHonest := let ⟨_, hn⟩ := honest_of_aComp_pos hpos
        ⟨_, PhaseViews.honest_chainSt hn⟩ } with r | r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr (Or.inl r.2.2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr r)))

end Map

end LiveClosedLS

end HotStuffLogServiceRestriction
