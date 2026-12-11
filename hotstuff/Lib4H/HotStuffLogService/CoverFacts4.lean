import Lib4H.HotStuffLogService.LearnArms2
import Lib4H.HotStuffLogService.EntryLearned

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CoverFacts4

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 InvarChain

variable {M CS P1 P2 Nonce : Type}

def commitAcc (pc : AbstractChain.PrivateCall P1) (priv : P1) (c : ValueCertificate) :=
  if pc.checkEntry priv (c.view + 1) (HotStuffBlock.entryCommit c) then pc.checkAny priv c
  else none

def PCa (pc : AbstractChain.PrivateCall P1) (st : State P1 P2)
    (cv : AbstractChainState.QC) : Prop :=
  CoverFacts3.PCs st cv ∧ commitAcc pc (Ex st).priv cv.1 = some cv.2

theorem commitAcc_mono {pc : AbstractChain.PrivateCall P1} {priv priv' : P1}
    (hm : AbstractChain.CheckMonotonic pc priv priv') {c : ValueCertificate} {v}
    (h : commitAcc pc priv c = some v) : commitAcc pc priv' c = some v := by
  unfold commitAcc at h ⊢
  split at h
  · rename_i he
    rw [if_pos (hm.2.2.2.2.1 _ _ he), hm.1 c (by rw [h]; rfl), h]
  · cases h

theorem acc_nextExtra (pc : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    {c : ValueCertificate} {v} (h : commitAcc pc S.extra.priv c = some v) :
    commitAcc pc (AbstractChain.nextExtra pc crypto S T).priv c = some v := by
  simp only [AbstractChain.nextExtra]
  split_ifs with hm
  · exact commitAcc_mono hm h
  · exact h

theorem acc_nextBase (pc : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    {c : ValueCertificate} {v} (h : commitAcc pc S.extra.priv c = some v) :
    commitAcc pc (AbstractChain.nextBase pc crypto S T).priv c = some v := by
  rw [AbstractChain.nextBase_honest]
  split
  · exact h
  · split
    · exact acc_nextExtra pc crypto S T h
    · exact h

section Step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem acc_next {c : ValueCertificate} {v}
    (h : commitAcc (chainPC pcall0 codec) (Ex st).priv c = some v) :
    commitAcc (chainPC pcall0 codec) (Ex (nextState wf pcall0 crypto codec st tr qy)).priv c =
      some v := by
  show commitAcc _ (nextState wf pcall0 crypto codec st tr qy).extra.first.first.priv c = some v
  rcases chain_extra_cases wf pcall0 crypto codec st tr qy with e | ⟨S, T, hS, e⟩
  · rw [e]; exact h
  · rw [e]; apply acc_nextBase; rw [hS]; exact h

theorem pca_next {cv : AbstractChainState.QC} (h : PCa (chainPC pcall0 codec) st cv) :
    PCa (chainPC pcall0 codec) (nextState wf pcall0 crypto codec st tr qy) cv :=
  ⟨CoverFacts3.pcs_next wf pcall0 crypto codec st tr qy h.1,
    acc_next wf pcall0 crypto codec st tr qy h.2⟩

end Step

theorem checkCommit_eq (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (pcall : AbstractChain.PrivateCall P1) (S : AbstractChain.State P1) (id : NodeID)
    (evt : Event) (q : Query) (ctx : ReplicatedLogServiceAPI.Context)
    (hq : AbstractChain.QueryValid pcall S id evt q.first.first) (c : ValueCertificate) :
    (HotStuffLogServiceImplementation.context wf codec evt q ctx).first.second.checkCommit c () =
      commitAcc pcall S.extra.priv c := by
  obtain ⟨_, hchk, hent, _⟩ := hq
  simp only [HotStuffLogServiceImplementation.context,
    HotStuffLogServiceImplementation.commitCheck, commitAcc, hent, hchk]

theorem contextLearns_acc (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (pcall : AbstractChain.PrivateCall P1) (S : AbstractChain.State P1) (id : NodeID)
    (evt : Event) (q : Query) (ctx : ReplicatedLogServiceAPI.Context)
    (nc : AbstractChain.Node) (hn : HonestNode S.nodes id nc)
    (hq : AbstractChain.QueryValid pcall S id evt q.first.first) :
    AbstractChainState.ContextLearns (fun _ => True) (fun _ => True)
      (fun cv => commitAcc pcall S.extra.priv cv.1 = some cv.2)
      (HotStuffLogServiceImplementation.context wf codec evt q ctx).first.second := by
  have hcc := checkCommit_eq wf codec pcall S id evt q ctx hq
  obtain ⟨hnode, hchk, hent, hhq, hsec, hes⟩ := hq
  obtain ⟨hcom, -⟩ := hnode nc hn
  refine ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩, ?_,
    fun _ _ => trivial, fun _ _ _ => trivial, ?_⟩
  · intro c h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.readings] at h
    obtain ⟨w, cc, val⟩ := c
    obtain ⟨_, -, hc, -⟩ := (hcom _).2 w cc val h
    refine ⟨trivial, trivial, ?_⟩
    show commitAcc pcall S.extra.priv cc = some val
    unfold commitAcc
    rw [if_pos (hes.2.2.1 cc (by rw [hc]; rfl))]
    exact (hsec.2.2.2 _ _ hc).1
  · intro c val h
    rw [hcc c] at h
    exact ⟨trivial, trivial, h⟩

def AccInv (pc : AbstractChain.PrivateCall P1) (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n →
    AbstractChainState.Inv (fun _ => True) (fun _ => True)
      (fun cv => commitAcc pc (Ex st).priv cv.1 = some cv.2) n.first.second

theorem accInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) (pc : AbstractChain.PrivateCall P1) : AccInv pc st := by
  intro id n hn
  rw [(node_init hi hn).2.1]
  exact AbstractChainState.inv_initNode _ _ _

section Step2

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem commitCheckComplete_pca (hqv0 : StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l) :
    CommitCheckComplete (PCa (chainPC pcall0 codec) st) ctx := by
  have hqv := hqv0
  replace hqv := hqv.1
  obtain ⟨C1, l1, hb1, hc1, -⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0, -⟩ := transition1_ctx _ _ _ _ hb1 hn
  have hloc : ∃ trctx l', tr.base = .local_ id trctx l' := by
    rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
    · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
    · simp only [rTr, ProofBuilder.restrictTransition, htb] at hb0
      cases hb0
      exact ⟨_, _, rfl⟩
  obtain ⟨trctx, l', htb⟩ := hloc
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
    have := hqv.1.1 (by rw [htb]; exact ⟨HonestNode.lt hn, HonestNode.isSome hn⟩)
    exact Option.isSome_iff_exists.1 this
  have hQ := hqv.2 q rfl
  rw [htb] at hQ
  obtain ⟨trctx', htb', hC⟩ := rTr_ctx wf crypto codec tr q hb0
  have hchq : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id
      (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first := by
    rw [htb]; exact hQ.1.1
  intro c v0 hpc
  rw [hc1, hc0, hC, checkCommit_eq wf codec (chainPC pcall0 codec) (chainSt st) id _ q trctx'
    hchq c]
  exact hpc.2

theorem accInv_next (hqv0 : StepQueryValid pcall0 crypto codec st tr qy)
    (hA : AccInv (chainPC pcall0 codec) st) :
    AccInv (chainPC pcall0 codec) (nextState wf pcall0 crypto codec st tr qy) := by
  have hqv := hqv0
  replace hqv := hqv.1
  intro id node' hn'
  have hmono : ∀ n0 : AbstractChainState.Node,
      AbstractChainState.Inv (fun _ => True) (fun _ => True)
        (fun cv => commitAcc (chainPC pcall0 codec) (Ex st).priv cv.1 = some cv.2) n0 →
      AbstractChainState.Inv (fun _ => True) (fun _ => True)
        (fun cv => commitAcc (chainPC pcall0 codec)
          (Ex (nextState wf pcall0 crypto codec st tr qy)).priv cv.1 = some cv.2) n0 :=
    fun _ h => inv_mono (fun _ h => h) (fun _ h => h)
      (fun _ h => acc_next wf pcall0 crypto codec st tr qy h) h
  obtain ⟨n, hn, hcase⟩ := next_honest_cases _ _ _ st _ hn'
  have hpre := hA id n hn
  rcases hcase with e | ⟨_, e⟩
  · subst e; exact hmono _ hpre
  · subst e
    refine hmono _ ?_
    refine (AbstractChainState.nextNode_inv _ crypto _ _ id n.first.second hpre ?_).1
    intro dest ctx l hb hid
    subst hid
    obtain ⟨C1, l1, hb1, hc1, -⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
    obtain ⟨C, l0, hb0, hc0, -⟩ := transition1_ctx _ _ _ _ hb1 hn
    have hloc : ∃ trctx l', tr.base = .local_ id trctx l' := by
      rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
      · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
      · simp only [rTr, ProofBuilder.restrictTransition, htb] at hb0
        cases hb0
        exact ⟨_, _, rfl⟩
    obtain ⟨trctx, l', htb⟩ := hloc
    obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
      have := hqv.1.1 (by rw [htb]; exact ⟨HonestNode.lt hn, HonestNode.isSome hn⟩)
      exact Option.isSome_iff_exists.1 this
    have hQ := hqv.2 q rfl
    rw [htb] at hQ
    obtain ⟨trctx', htb', hC⟩ := rTr_ctx wf crypto codec tr q hb0
    rw [hc1, hc0, hC]
    have hchq : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first := by
      rw [htb]; exact hQ.1.1
    exact contextLearns_acc wf codec (chainPC pcall0 codec) (chainSt st) id _ q trctx'
      n.first.first (honest_nodes1 (honest_nodes1 hn)) hchq

end Step2

theorem honestCommitPCa_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hI : InvarLive wf pcall0 crypto codec st)
    (hA : AccInv (chainPC pcall0 codec) st) :
    ∀ id x cv, HonestNode (csSt st).nodes id x → x.commitQC = some cv →
      PCa (chainPC pcall0 codec) st cv := by
  intro id x cv hx hq
  refine ⟨LearnArms2.honestCommitPCs_of hI id x cv hx hq, ?_⟩
  obtain ⟨n, hn, rfl⟩ := IndepFacts.honest_cs_back hx
  exact ((hA id n hn).2.commitQC cv hq).2.2

end CoverFacts4

end HotStuffLogServiceRestriction
