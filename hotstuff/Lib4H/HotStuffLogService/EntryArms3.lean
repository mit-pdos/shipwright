import Lib4H.HotStuffLogService.EntryArms2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace EntryArms3

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 InvarChain
open PhaseGhost EntryLearned CoverFacts4 EntryLearned2 EntryArms EntryArms2

section Step

variable {M CS P1 P2 Nonce : Type}

theorem proposal_pentry (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    {x : View × HotStuffBlock.Block × Option ValueCertificate × ViewProof × RClientsAPI.Key}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q chk).proposal = some x) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry = some x.2.2.2.1 := by
  simp only [HotStuffLogServiceImplementation.readings] at h ⊢
  split at h
  · cases h
  · rename_i entry hpe
    split_ifs at h
    all_goals
      split at h
      · obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · cases h
          exact hpe
        · cases h
      · cases h

theorem interruptEntry_pentry (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) {w : View} {p : ViewProof}
    (h : AbstractChain.interruptEntry (HotStuffLogServiceImplementation.chainInterrupt
      (HotStuffLogServiceImplementation.readings wf codec evt q chk)) w = some p) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview = w ∧
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry = some p := by
  have hprop := @InvarCover.proposal_pview M CS wf codec evt q chk
  have hpe := @proposal_pentry M CS wf codec evt q chk
  generalize HotStuffLogServiceImplementation.readings wf codec evt q chk = r at *
  unfold HotStuffLogServiceImplementation.chainInterrupt at h
  cases hpr : r.proposal with
  | some x =>
    obtain ⟨v, b, qc, e, k⟩ := x
    rw [hpr] at h
    have hv := hprop hpr
    have he := hpe hpr
    simp only at hv he h
    simp only [AbstractChain.interruptEntry] at h
    split_ifs at h with hw
    cases h
    exact ⟨hv.symm.trans hw, he⟩
  | none =>
    rw [hpr] at h
    simp only at h
    cases he : r.pentry with
    | none => rw [he] at h; simp [AbstractChain.interruptEntry] at h
    | some e =>
      rw [he] at h
      simp only at h
      simp only [AbstractChain.interruptEntry] at h
      split_ifs at h with hw
      cases h
      exact ⟨hw, rfl⟩

theorem pentry_cases (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    (∃ w p, (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered = some (w, p) ∧
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview = w ∧
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry = some p) ∨
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry =
      q.first.second.entryProof (q.first.second.curView ()) := by
  cases h : (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered with
  | none =>
    right
    unfold HotStuffLogServiceImplementation.readings at h ⊢
    simp only at h ⊢
    rw [h]
  | some x =>
    left
    obtain ⟨w, p⟩ := x
    refine ⟨w, p, rfl, ?_⟩
    unfold HotStuffLogServiceImplementation.readings at h ⊢
    simp only at h ⊢
    rw [h]
    exact ⟨rfl, rfl⟩

theorem intArm (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hMV : MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec))
    (hqv : StepQueryValid pcall0 crypto codec st tr qy) (hepl : EntryProofLearned st)
    (id : NodeID) (n n' : Node) (u : View) (p : ViewProof) (q : Query) (trctx : ReplicatedLogServiceAPI.Context)
    (l0 lC : EnumeratedNetwork.LocalTransition Nonce)
    (hn : HonestNode st.nodes id n)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n')
    (hnone : (n.first.first.views (u + 1)).entry = none)
    (he : (n'.first.first.views (u + 1)).entry = some p) (hce : AbstractChain.CommitEntry p u)
    (hq : qy = some q) (htb : tr.base = .local_ id trctx l0)
    (hbC : (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ id
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first lC)
    (hsees : AbstractChain.SeesInterrupt (chainPC pcall0 codec)
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first lC (u + 1))
    (hie : AbstractChain.interruptEntry ((HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.interrupt ())
        (u + 1) = some p) :
    Reported wf pcall0 crypto codec st tr qy id n n' u := by
  subst hq
  obtain ⟨q', trctx', l0', hq', htb', -, -, -, hchq, hcsq⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hqv.1 hn hbC
  cases hq'
  rw [htb] at htb'
  obtain ⟨-, rfl, rfl⟩ := EnumeratedNetwork.Transition.local_.inj htb'
  obtain ⟨hpv, hpe⟩ := interruptEntry_pentry wf codec _ q trctx.checkRequest hie
  obtain ⟨c, hdec, hcu⟩ := hce
  have hv := hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
  have hroute : ∀ w, AbstractChain.msgViewOf (chainPC pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto tr.base) = some w →
      ∃ cr src msg ps, l0 = .message cr src msg ps ∧ lC = l0 ∧
        (chainPC pcall0 codec).msgView msg = some w := by
    intro w hw
    rw [htb] at hw
    cases l0 with
    | interrupt => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
    | timeout t => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
    | message cr src msg ps =>
      have hw' : (chainPC pcall0 codec).msgView msg = some w := hw
      exact ⟨cr, src, msg, ps, rfl,
        chain_l_eq wf pcall0 crypto codec st tr q hMV hn hbC htb hw', hw'⟩
  rcases pentry_cases wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      trctx.checkRequest with
    ⟨w, p', hent, hpw, hpp⟩ | hpp
  · rw [hpp] at hpe
    cases hpe
    rw [hpw] at hpv
    subst hpv
    rcases entered_cases wf codec _ q trctx.checkRequest hent with ⟨v, c0, val, hc0, hpc⟩ | ⟨vp, hpc⟩ | hnow
    · subst hpc
      rw [HotStuffBlock.decodeEntry_entryCommit] at hdec
      cases hdec
      obtain ⟨hmv, hcv, -⟩ := (hv.1 _).2 v c val hc0
      obtain ⟨w', hmw, hstep⟩ := ((hv.1 _).1).1 (Option.isSome_iff_exists.2 ⟨_, hc0⟩)
      rw [hmv] at hmw
      cases hmw
      obtain ⟨cr, src, msg, ps, rfl, rfl, -⟩ := hroute v hmv
      obtain ⟨n0, hn0, hor⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr _ hn'
      obtain rfl := HonestNode.unique hn hn0
      rcases hor with e | ⟨e1, -⟩
      · rw [e] at he; rw [he] at hnone; cases hnone
      · left
        refine ⟨v, (hcu.symm.trans hcv).le, ?_⟩
        rw [e1]
        exact chain_commit_of_step _ crypto _ _ id _ v hbC
          (HonestNode.lt (honest_nodes1 (honest_nodes1 hn))) (by rw [hbC]; rw [htb] at hstep; exact hstep)
    · subst hpc
      rw [HotStuffBlock.decodeEntry_entryViewChange] at hdec
      cases hdec
    · obtain ⟨hmw, -⟩ := (hv.2.2.2.1 _).2 (u + 1) p hnow
      obtain ⟨cr, src, msg, ps, rfl, rfl, hmsg⟩ := hroute (u + 1) hmw
      simp only [AbstractChain.SeesInterrupt, hmsg] at hsees
      exact absurd rfl hsees.1
  · right; left
    rw [hpp] at hpe
    have hcs := hcsq
    unfold AbstractChainState.QueryValid ifHonest at hcs
    have e : (csSt st).nodes[id]? = some (some n.first.second) :=
      honest_nodes2 (honest_nodes1 hn)
    rw [e] at hcs
    rw [hcs.2.1, hcs.1] at hpe
    simp [AbstractChainState.entryProof] at hpe
    subst hpe
    obtain ⟨cv, hcv, hle⟩ := hepl id n hn c hdec
    exact ⟨cv, hcv, hcu ▸ hle⟩

theorem interruptArmReports_holds (wf : Runtime.Message → Bool) :
    InterruptArmReports (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy _hinv hqv hMV hepl id n n' u p q trctx l0 lC hn hn' hnone he
    hce hq htb hbC hsees hie
  exact intArm wf pcall0 crypto codec st tr qy hMV hqv hepl id n n' u p q trctx l0 lC hn hn' hnone
    he hce hq htb hbC hsees hie

theorem entryProofLearnedStep_holds (wf : Runtime.Message → Bool) :
    EntryProofLearnedStep (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf :=
  entryProofLearnedStep_of wf (fromEnterLearned_of wf)

theorem enterReportsStep_holds (wf : Runtime.Message → Bool) :
    EnterReportsStep (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf :=
  enterReportsStep_of wf
    (msgArmReports_of wf (msgCommitView_holds wf) (entryCheckGivesCert_holds wf))
    (interruptArmReports_holds wf)

end Step

end EntryArms3

end HotStuffLogServiceRestriction
