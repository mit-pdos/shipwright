import Lib4H.HotStuffLogService.LiveCommitted
import Lib4H.HotStuffLogService.InvarAuthStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCommitHit

open LiveCommitSend MeasureV3 LiveCommitted InvarChain JoinStep
  InvarAuthStep LiveInvarNoGap

def NodeHit (committed : View → Bool) (node : AbstractChain.Node) : Prop :=
  ∀ w, ((((node.views w).commit).isSome = true → committed w = true) ∧
    (∀ p c, (node.views w).entry = some p →
      HotStuffBlock.decodeEntry p = some (.commit c) → committed c.view = true))

theorem nodeHit_mono {c c' : View → Bool} (hc : ∀ u, c u = true → c' u = true)
    {node : AbstractChain.Node} (h : NodeHit c node) : NodeHit c' node :=
  fun w => ⟨fun h1 => hc _ ((h w).1 h1), fun p cc he hd => hc _ ((h w).2 p cc he hd)⟩

theorem interruptEntry_checks {Private : Type}
    (pcall : AbstractChain.PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (i : ChainAPI.InterruptR) (w : View) (p : ViewProof)
    (hi : AbstractChain.InterruptOk pcall priv r i)
    (h : AbstractChain.interruptEntry i w = some p) :
    pcall.checkEntry priv w p = true := by
  cases i with
  | propose w' b qc entry =>
    simp only [AbstractChain.interruptEntry] at h
    split_ifs at h with hw
    cases h; subst hw; exact hi.1
  | wake w' entry =>
    simp only [AbstractChain.interruptEntry] at h
    split_ifs at h with hw
    cases h; subst hw; exact hi
  | noop => simp [AbstractChain.interruptEntry] at h

theorem acceptPay_entry_checks {Private : Type}
    (pcall : AbstractChain.PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) (p : ViewProof)
    (h : ((AbstractChain.acceptPay pcall priv r id evt w).bind fun q =>
      (HotStuffBlock.decodeProposal q).map (·.entry)) = some p) :
    pcall.checkEntry priv w p = true := by
  obtain ⟨pay, hpay, hq⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hdq, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hu : (AbstractChain.unsealAt pcall priv r w pay ()).isSome = true := by
    unfold AbstractChain.acceptPay at hpay
    split at hpay
    · split_ifs at hpay
      split at hpay
      · split_ifs at hpay with hh
        cases hpay; exact hh
      · cases hpay
    · cases hpay
  simp only [AbstractChain.unsealAt, hdq] at hu
  split_ifs at hu with h1
  · simp [RuntimeLibrary.futureNone] at hu
  · split at hu
    · simp [RuntimeLibrary.futureNone] at hu
    · split_ifs at hu with h2
      · simp only [Bool.and_eq_true] at h2; exact h2.1.1
      · simp at hu

theorem voteEntry_checks {Private : Type}
    (pcall : AbstractChain.PrivateCall Private) (priv : Private)
    (id : NodeID) (evt : Event) (w : View) (p : ViewProof)
    (h : AbstractChain.voteEntry pcall priv id evt w = some p) :
    pcall.checkEntry priv w p = true := by
  unfold AbstractChain.voteEntry at h
  split at h
  · split_ifs at h
    split at h
    · split_ifs at h with hc
      cases h; exact hc
    · cases h
  · cases h

theorem nvn_entry_checks {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State Private) (time : Time)
    (T : AbstractChain.Transition Private Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {dest : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ dest ctx l)
    (hi : AbstractChain.InterruptOk pcall S.extra.priv ctx.toReads (ctx.interrupt ()))
    (hn : vn.entry = none) {p : ViewProof}
    (h : (AbstractChain.nextViewNode pcall crypto S time T w vn).entry = some p) :
    pcall.checkEntry S.extra.priv w p = true := by
  unfold AbstractChain.nextViewNode at h
  simp only [hb, hn, Option.isSome_none] at h
  split_ifs at h <;>
    first
    | exact interruptEntry_checks pcall _ _ _ w p hi h
    | exact acceptPay_entry_checks pcall _ _ _ _ w p h
    | exact voteEntry_checks pcall _ _ _ w p h

theorem nvn_commit {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State Private) (time : Time)
    (T : AbstractChain.Transition Private Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {dest : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ dest ctx l)
    (h : ((AbstractChain.nextViewNode pcall crypto S time T w vn).commit).isSome = true) :
    vn.commit.isSome = true ∨ S.extra.committed w = true := by
  unfold AbstractChain.nextViewNode at h
  simp only [hb] at h
  split_ifs at h with hc
  · exact Or.inr hc.2.1
  · exact Or.inl h

theorem nodeHit_nextNode {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State Private) (T : AbstractChain.Transition Private Nonce)
    (id : NodeID) (node : AbstractChain.Node)
    (hpre : NodeHit S.extra.committed node)
    (hctx : ∀ ctx l, T.base = .local_ id ctx l →
      AbstractChain.InterruptOk pcall S.extra.priv ctx.toReads (ctx.interrupt ()) ∧
      AbstractChain.CheckEntrySecure pcall S) :
    NodeHit S.extra.committed (AbstractChain.nextNode pcall crypto S T id node) := by
  unfold AbstractChain.nextNode
  cases hb : T.base with
  | global g => exact hpre
  | local_ dest ctx l =>
    dsimp only
    split_ifs with hid
    · obtain ⟨rfl, -⟩ := hid
      obtain ⟨hi, hsec⟩ := hctx ctx l hb
      have hviews : ∀ w,
          (AbstractChain.nextNodeLocal pcall crypto S node T).views w =
            AbstractChain.nextViewNode pcall crypto S node.time T w
              (node.views w) := by
        intro w
        simp only [AbstractChain.nextNodeLocal, hb]
      intro w
      rw [hviews]
      refine ⟨fun h => ?_, fun p c he hd => ?_⟩
      · rcases nvn_commit pcall crypto S node.time T w (node.views w) hb h with h1 | h1
        · exact (hpre w).1 h1
        · exact h1
      · cases hn : (node.views w).entry with
        | some p0 =>
          rw [nvn_entry_keep _ _ _ _ _ _ _ (by simp [hn]), hn] at he
          exact (hpre w).2 p c (hn.trans he) hd
        | none =>
          have hchk := nvn_entry_checks pcall crypto S node.time T w _ hb hi hn he
          have hj := hsec.1 w p hchk
          unfold AbstractChain.EntryJustified at hj
          rw [hd] at hj
          obtain ⟨-, hv, hcm⟩ := hj
          rw [hv]; simpa using hcm
    · exact hpre

variable {M CS P1 P2 Nonce : Type}

def CommitHitInv (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → NodeHit (Ex st).committed n.first.first

theorem commitHitInv_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : CommitHitInv st := by
  intro id node hn w
  rw [(node_init hi hn).1]
  simp [AbstractChain.initNode, AbstractChain.initViewNode]

theorem committed_mono_nextBase {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (u : View) (h : S.extra.committed u = true) :
    (AbstractChain.nextBase pcall crypto S T).committed u = true := by
  rw [AbstractChain.nextBase_honest]
  split
  · exact h
  · split
    · simp only [AbstractChain.nextExtra, Bool.or_eq_true]; exact Or.inl h
    · exact h

theorem committed_mono_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (u : View)
    (h : (Ex st).committed u = true) :
    (Ex (nextState wf pcall0 crypto codec st tr qy)).committed u = true := by
  rcases InvarChain.chain_extra_cases wf pcall0 crypto codec st tr qy with
    e | ⟨S, T, hS, e⟩
  · simp only [Ex]; rw [e]; exact h
  · simp only [Ex]; rw [e]
    exact committed_mono_nextBase _ crypto S T u (hS ▸ h)

theorem chain_step_facts (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base)
    {d : NodeID} {c : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {m : AbstractChain.Node} (hm : HonestNode (chainSt st).nodes d m) :
    AbstractChain.InterruptOk (chainPC pcall0 codec) st.extra.first.first.priv
      c.toReads (c.interrupt ()) ∧
    AbstractChain.CheckEntrySecure (chainPC pcall0 codec) (chainSt st) := by
  have hm' : HonestNode (AbstractProtocol2Sum.nodes1
      (AbstractProtocol2Sum.nodes1 st.nodes)) d m := hm
  obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hm'
  obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    chainCtx_at wf pcall0 crypto codec st tr qy hqv h hN
  subst hc
  obtain ⟨hci, -, -, -, hev, -, hho⟩ := hinvE.1.2.2.2 d N hN
  exact ⟨s5_interruptOk wf codec pcall0 st _ q trctx.checkRequest N hm hch
      hcs hN hcl hci hev hho (hT.vouched htb hN) (hinvE.2.1 d N hN),
    hch.2.2.2.2.2⟩

theorem hitPre_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base) (h : CommitHitInv st) :
    ∀ id n', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n' →
      NodeHit (Ex st).committed n'.first.first := by
  intro id node' hn'
  obtain ⟨node, hn, e | ⟨e1, -⟩⟩ :=
    InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  · subst e; exact h id _ hn
  · rw [e1]
    exact nodeHit_nextNode _ crypto (chainSt st) _ id _ (h id node hn)
      (fun ctx l hb => chain_step_facts wf pcall0 crypto codec st tr qy hinvE
        hqv hT hb (honest_nodes1 (honest_nodes1 hn)))

theorem commitHitInv_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base) (h : CommitHitInv st) :
    CommitHitInv (nextState wf pcall0 crypto codec st tr qy) :=
  fun id n' hn' => nodeHit_mono (committed_mono_next wf pcall0 crypto codec st tr qy)
    (hitPre_next wf pcall0 crypto codec st tr qy hinvE hqv hT h id n' hn')

theorem commitHit_of_nodes {st : State P1 P2} {c : View → Bool}
    (h : ∀ id n, HonestNode st.nodes id n → NodeHit c n.first.first)
    {u : View} (hit : CommitHit st u) : c u = true := by
  obtain ⟨id, n, hn, h1 | ⟨p, he, cc, hd, hv⟩⟩ := hit
  · exact (h id n hn u).1 h1
  · have := (h id n hn (u + 1)).2 p cc he hd
    rw [hv] at this; exact this

theorem commitHitCommitted_of {st : State P1 P2} (h : CommitHitInv st) :
    CommitHitCommitted st :=
  fun _ hit => commitHit_of_nodes h hit

theorem sendBeforeCommit_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base)
    (h : CommitHitInv st) (hcp : CommittedPre st) (hsafe : ChainSafe (Ex st))
    (hps : PrecommittedSend st)
    (hsk : MeasureV2.SendsKept (Ex st)
      (Ex (nextState wf pcall0 crypto codec st tr qy))) :
    SendBeforeCommit st (nextState wf pcall0 crypto codec st tr qy) := by
  intro u _ ⟨⟨v, pf, hs'⟩, hit⟩
  have hc : (Ex st).committed u = true :=
    commitHit_of_nodes
      (hitPre_next wf pcall0 crypto codec st tr qy hinvE hqv hT h) hit
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsafe.2.2 u (Or.inr hc))
  obtain ⟨val, pf?, hsend, -⟩ := hps u (hcp u hc) b hb
  have e := hsk u _ hsend
  rw [hs'] at e
  cases e
  exact ⟨_, _, hsend⟩

end LiveCommitHit

end HotStuffLogServiceRestriction
