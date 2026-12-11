import Lib4H.HotStuffLogService.CatchP
import Lib4H.HotStuffLogService.CtxCoversLS

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace AcceptPositionL

open LiveRef LiveGlue LiveTaskLS LiveClosedLS PhaseViewsL Measure MeasureV6
open ReplicatedLogServiceRestriction (toPos posState posState_honest frontOfP LagsP contextStep_pos)

variable {M CS P1 P2 Nonce : Type}

def extraLLAux (wf : Runtime.Message → Bool) : Assemble.AuxInv M CS P1 P2 :=
  fun pcall0 codec st => LiveInv pcall0 codec st ∧ ExtraLL wf pcall0 codec st

theorem extraLL_init (wf : Runtime.Message → Bool) {pcall0 : PrePrivateCall M CS CL P1 P2}
    (codec : Codec.Bytes (Message M CS CL)) {st : State P1 P2} (hi : ChildInit pcall0 st)
    (hl : InitLinked (Nonce := Nonce) pcall0 st) : ExtraLL wf pcall0 codec st :=
  ⟨⟨ExecKey.expectedCanon_init (value := reqValue) (wf := wf) (size := lenC st) hi,
      LiveClosedLS.decidedNonBatch_initX _ hi,
      LedgerCover.cover_init hi, SendOrigin.sendOriginInv_init _ wf (lenC st) hi,
      LiveGap.chainNoGapFrom_init hi 0, FirstEntry2.issuedEntered_init hi,
      VotedStored.certVotedLS_init hi, VotedStored.votedOk_init hi,
      LiveCtxInv.ctxInvX_init hi⟩,
    CoverFacts.commitBound_init hi, CoverFacts.honestCommitLearned_init hi,
    CoverFacts4.accInv_init hi _, PendingAcc.pendingAccInv_init hi codec,
    FetchDecideFacts.retargetInv_init hi, DecidedSome.execGeFrontier_init hi,
    DecidedSome.dcInv_init hi,
    ⟨xsP_init hi (leaderLinkedH_init hl), xsL_init hi⟩⟩

theorem extraX_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hx : ExtraX reqValue wf st) :
    ExtraX reqValue wf (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨hc, hnb, hcov, hso, hng, hie, hcv, hvo, hci⟩ := hx
  have hlen := lenC_next wf pcall0 crypto codec st tr qy
  refine ⟨?_, RunExec.decidedNonBatch_next wf pcall0 crypto codec st tr qy hI.1 hq,
    LedgerCover.cover_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1 hcov, ?_,
    LiveCurEntered.chainNoGapFrom_next_above wf pcall0 crypto codec st tr qy 0 hng hq.1,
    FirstEntry2.issuedEntered_next wf pcall0 crypto codec st tr qy hI hq hie,
    VotedStored.certVotedLS_next wf pcall0 crypto codec st tr qy hcv,
    VotedStored.votedOk_next wf pcall0 crypto codec st tr qy hI hq
      (VoteStores.voteStoresStep wf pcall0 crypto codec) hvo,
    LiveCtxInv.ctxInvX_next wf pcall0 crypto codec st tr qy hI hq hci⟩
  · rw [hlen]
    exact ExecKey.expectedCanon_next wf (lenC st) pcall0 crypto codec st tr qy hI.1.1 hq.1 rfl hc
  · rw [hlen]
    exact SendOrigin.sendOriginInv_next wf (lenC st) pcall0 crypto codec st tr qy hI.1.1 hq.1 rfl
      hc (SendOriginStep.newSendOriginStep_holds wf pcall0 crypto codec st tr qy hI hq) hso

theorem extraLL_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (h : ExtraLL wf pcall0 codec st) :
    ExtraLL wf pcall0 codec (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨hx, hcb, hcl, hacc, hpa, hrt, heg, hdc, hxP, hxL⟩ := h
  exact ⟨extraX_next wf pcall0 crypto codec st tr qy hI hq hx,
    CoverFacts.commitBound_next wf pcall0 crypto codec st tr qy hcb,
    CoverFacts2.honestCommitLearned_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1 hcl,
    CoverFacts4.accInv_next wf pcall0 crypto codec st tr qy hq hacc,
    PendingAcc.pendingAccInv_next wf pcall0 crypto codec st tr qy hI hq hacc hpa,
    FetchDecideFacts.retargetInv_next wf pcall0 crypto codec st tr qy hI hrt,
    DecidedSome.execGeFrontier_next wf pcall0 crypto codec st tr qy hI hq hx.2.2.1 heg,
    DecidedSome.dcInv_next wf pcall0 crypto codec st tr qy hI hq hdc,
    xsP_next wf pcall0 crypto codec st tr qy hI hq hcl hxP,
    xsL_next wf pcall0 crypto codec st tr qy hI hq hx hxL⟩

theorem extraLLAux_kept (wf : Runtime.Message → Bool) :
    Assemble.AuxKept (Nonce := Nonce) (extraLLAux (M := M) (CS := CS) (P1 := P1) (P2 := P2) wf)
      wf :=
  fun _ _ codec =>
    ⟨fun _ hi hl => ⟨liveInv_init codec hi, extraLL_init wf codec hi hl⟩,
     fun st tr qy hL hqv hT h =>
      ⟨liveInv_next wf _ _ codec st tr qy hL.1 hqv hT h.1,
       extraLL_next wf _ _ codec st tr qy ⟨hL.1, h.1⟩ ⟨hqv, hT⟩ h.2⟩⟩

section Bridges

variable {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
  {params : List (Option ImplParameters)} {codec : Codec.Bytes (Message M CS CL)}
  {st : State P1 P2}

theorem honest_pos {i : NodeID} {y : AbstractReplicatedLogService.Node}
    (hy : HonestNode (posState (aState pcall0 params codec st)).nodes i y) :
    ∃ n, HonestNode st.nodes i n ∧ toPos (interpretNode codec st i n) = y := by
  obtain ⟨z, hz, rfl⟩ := (posState_honest _ i y).1 hy
  obtain ⟨n, hn, rfl⟩ := (aState_honest pcall0 params codec st i z).1 hz
  exact ⟨n, hn, rfl⟩

theorem honest_pos_of {i : NodeID} {n : Node} (hn : HonestNode st.nodes i n) :
    HonestNode (posState (aState pcall0 params codec st)).nodes i
      (toPos (interpretNode codec st i n)) :=
  (posState_honest _ i _).2 ⟨_, (aState_honest pcall0 params codec st i _).2 ⟨n, hn, rfl⟩, rfl⟩

theorem frontierAt_of (hF : NodesFoldStep.NodesFold wf st) {i src : NodeID} {n : Node}
    (hn : HonestNode st.nodes i n) (hs : src < st.extra.second.params.issuers) :
    AbstractReplicatedLogService.frontierAt wf (posState (aState pcall0 params codec st))
        (toPos (interpretNode codec st i n)).exec src = expectedAt st i src := by
  rw [LiveGlue.expectedAt_honest hn]
  exact ((hF i n hn).2.2.2.2.2.2 src hs).symm

theorem frontOf_eq (hF : NodesFoldStep.NodesFold wf st) {h src : NodeID} {n : Node}
    (hn : HonestNode st.nodes h n) (hs : src < st.extra.second.params.issuers) :
    frontOfP wf (posState (aState pcall0 params codec st)) h src = expectedAt st h src := by
  show (match (posState (aState pcall0 params codec st)).nodes[h]? with
    | some (some n) => AbstractReplicatedLogService.frontierAt wf
        (posState (aState pcall0 params codec st)) n.exec src
    | _ => 0) = _
  rw [show (posState (aState pcall0 params codec st)).nodes[h]? = some (some _) from
    honest_pos_of hn]
  exact frontierAt_of hF hn hs

end Bridges

noncomputable def measureL (wf : Runtime.Message → Bool) : MeasureP M CS P1 P2 LsPrefix :=
  { Less := lsLess
    less_wf := lsLess_wf
    pfx0 := mk8 0 0 0 0 0 0 0 0
    measure := fun pcall0 codec atask st =>
      match atask with
      | .advanceF h src =>
        if LagsP wf (posState (aState pcall0 [] codec st)) h src then
          (lagKeyOf 0 0 (lagSlots pcall0 codec holderRankC st h (CatchP.tAt wf st h src)),
            lagTask pcall0 codec holderC .tickF st h (CatchP.tAt wf st h src))
        else
          (lsKey (lsPXL wf pcall0 codec) reqValue st h src,
            lsTask (lsPXL wf pcall0 codec) reqValue st h src)
    extra := extraLLAux wf }

theorem measureL_kept (wf : Runtime.Message → Bool) :
    Assemble.AuxKept (Nonce := Nonce) (measureL (M := M) (CS := CS) (P1 := P1) (P2 := P2) wf).extra
      wf :=
  extraLLAux_kept wf

section Measure

variable {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
  {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2} {h src : NodeID}

theorem measureL_lag (hl : LagsP wf (posState (aState pcall0 [] codec st)) h src) :
    (measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src) st =
      (lagKeyOf 0 0 (lagSlots pcall0 codec holderRankC st h (CatchP.tAt wf st h src)),
        lagTask pcall0 codec holderC .tickF st h (CatchP.tAt wf st h src)) := by
  simp only [measureL, if_pos hl]

theorem measureL_deliver (hl : ¬ LagsP wf (posState (aState pcall0 [] codec st)) h src) :
    (measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src) st =
      (lsKey (lsPXL wf pcall0 codec) reqValue st h src,
        lsTask (lsPXL wf pcall0 codec) reqValue st h src) := by
  simp only [measureL, if_neg hl]

end Measure

theorem step_L [DecidableEq (Message M CS CL)] (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (params : List (Option ImplParameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (h src : NodeID)
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hL : InvarL wf pcall0 crypto codec st) (hA : extraLLAux wf pcall0 codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) (hT : InvarAuthStep.TargetCtx st tr.base)
    (hcs : AbstractReplicatedLogService.ContextStep (posState (aState pcall0 params codec st))
      ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    lsLess ((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src)
        (nextState wf pcall0 crypto codec st tr qy)).1
      ((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src) st).1 ∨
    (((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src)
        (nextState wf pcall0 crypto codec st tr qy)).1 =
        ((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src) st).1 ∧
      ((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src)
        (nextState wf pcall0 crypto codec st tr qy)).2 =
        ((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src) st).2 ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        ((measureL (M := M) (CS := CS) wf).measure pcall0 codec (.advanceF h src) st).2) := by
  have hinv : InvarLive wf pcall0 crypto codec st := ⟨hL.1, hA.1⟩
  have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hqv, hT⟩
  have hX : ExtraLL wf pcall0 codec st := hA.2
  by_cases hpf : AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy
  · exact Or.inl hpf
  right
  have hpf2 : ¬ AbstractReplicatedLogService.Fair wf (interpretPrivateCallP wf pcall0 codec)
      crypto (.advanceF h src) (posState (aState pcall0 params codec st))
      ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩ := by
    intro hf; apply hpf; unfold AbsFair; rw [aStateP_eq]; exact hf
  simp only [AbstractReplicatedLogService.Fair, not_forall] at hpf2
  obtain ⟨a, ha, hen, hnot⟩ := hpf2
  obtain ⟨⟨a0, ha0, hheld, hcase⟩, -, -, hstab⟩ := hen
  have e0 : a0 = a := ha0.unique ha
  rw [e0] at hheld hcase
  obtain ⟨hfh, hfh', hlag⟩ := advance_frame wf pcall0 crypto codec params st tr qy h src a hL hqv
    hcs ha hnot
  obtain ⟨nh, hnh, rfl⟩ := honest_pos ha
  have hs : src < st.extra.second.params.issuers := by
    obtain ⟨k, hk⟩ := hheld
    exact hA.1.2.2.2.2.2.2 h nh hnh (src, k) ((Dafny.Map.mem_keys _ _).1 hk)
  set st' := nextState wf pcall0 crypto codec st tr qy with hst'
  have hs' : src < st'.extra.second.params.issuers := by
    have e : st'.extra.second.params.issuers = st.extra.second.params.issuers :=
      lenC_next wf pcall0 crypto codec st tr qy
    rw [e]; exact hs
  have hL' := invarL_next wf pcall0 crypto codec st tr qy hL hqv hT
  obtain ⟨nh', hnh'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hnh
  have hE := (frontOf_eq (params := params) hL.2.2 hnh hs).symm.trans hfh
  have hE' := (frontOf_eq (params := params) hL'.2.2 hnh' hs').symm.trans hfh'
  have hkey : nextKey st' h src = nextKey st h src := by
    unfold nextKey; rw [hE, hE']
  by_cases hLg : LagsP wf (posState (aState pcall0 [] codec st)) h src
  ·
    have hLg' : LagsP wf (posState (aState pcall0 [] codec st')) h src := hlag hLg
    rw [measureL_lag hLg, measureL_lag hLg']
    obtain ⟨i, y, hy, hlt⟩ := hLg
    obtain ⟨ni, hni, rfl⟩ := honest_pos hy
    rw [frontOf_eq hL.2.2 hnh hs, frontierAt_of hL.2.2 hni hs] at hlt
    rcases CatchP.step_catch wf pcall0 crypto codec st tr qy h src i hinv hq hstab hX hnh hni hlt
        hkey with h5 | ⟨e1, e2, e3⟩
    · exact Or.inl (lsLess_lagKeyOf h5)
    · exact Or.inr ⟨by rw [e1], e2, e3⟩
  have hall := hcase.resolve_left (fun ⟨i, y, hy, hlt⟩ => hLg ⟨i, y, hy, hfh.trans_lt hlt⟩)
  by_cases hLg' : LagsP wf (posState (aState pcall0 [] codec st')) h src
  ·
    rw [measureL_deliver hLg, measureL_lag hLg']
    refine Or.inl (lex_lt_at0 ?_)
    show 0 < pA (lsKeyAt (lsPXL wf pcall0 codec) reqValue st h src (Task.frontierOf st h src))
    rw [pA_lsKey, aComp_honest hnh, ← expectedAt_eq]
    omega
  rw [measureL_deliver hLg, measureL_deliver hLg']
  have hD : DeliverCase st h src := by
    refine ⟨fun m n hn => ?_, fun m n hn => ?_⟩
    · exact (LiveGlue.expectedAt_honest hn src).symm.trans ((frontierAt_of hL.2.2 hn hs).symm.trans
        ((hall m _ (honest_pos_of (params := params) hn)).1.trans hE.symm))
    · have hm := (hall m _ (honest_pos_of (params := params) hn)).2
      rw [← hE] at hm
      exact (Dafny.Map.mem_keys _ _).1 hm
  rcases LiveTaskLS.step_deliver wf pcall0 params crypto codec (lsPXL wf pcall0 codec)
      LiveClosedLS.lsLiveOpen_L h src st tr qy hinv hX hqv hT hD with h1 | h1 | h1 | h1
  · exact absurd h1 hpf
  · exact absurd hkey h1
  · exact Or.inl h1
  · exact Or.inr h1

theorem taskCondP_L [DecidableEq (Message M CS CL)] (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (params : List (Option ImplParameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) :
    TaskCondP (Nonce := Nonce) (measureL (M := M) (CS := CS) wf).withCtx wf pcall0 params crypto
      codec := by
  intro atask st tr qy hpre
  obtain ⟨hI, hqv, hcs⟩ := hpre
  have hcs' := (contextStepP_iff pcall0 params codec st _).1 hcs
  have hT : InvarAuthStep.TargetCtx st tr.base :=
    InvarAuthStep.targetCtx_of wf pcall0 params crypto codec st _ hcs'
  rcases atask with ⟨h, src⟩
  rcases step_L wf pcall0 params crypto codec h src st tr qy hI.1 hI.2.2 hqv hT
      ((contextStep_pos _ _).2 hcs') with h1 | h2 | ⟨e1, e2, h3⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h3, e1.symm, e2.symm⟩)

end AcceptPositionL

end HotStuffLogServiceRestriction
