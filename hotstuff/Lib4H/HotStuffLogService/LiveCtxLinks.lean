import Lib4H.HotStuffLogService.LiveCtxStep
import Lib4H.HotStuffLogService.EntryArms2
import Lib4H.Chain.EnterSound
import Lib4H.HotStuffLogService.LiveGap
import Lib4H.HotStuffLogService.LiveInvarNoGap
import Lib4H.HotStuffLogService.Context

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCtxLinks

open LiveClosedLS LiveCtxCore LiveCtxStep

variable {M CS P1 P2 Nonce : Type}

theorem chain_views_local {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) (id : NodeID) (nd : AbstractChain.Node) (w : View)
    {cctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ id cctx l) (hlt : id < S.nodes.length) :
    (AbstractChain.nextNode pcall crypto S T id nd).views w =
      AbstractChain.nextViewNode pcall crypto S nd.time T w (nd.views w) := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  simp only [AbstractChain.nextNode, AbstractChain.nextNodeLocal, and_self, hlt, ite_true]

theorem step_link (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node)
    {ctx : ChainStateAPI.Context} {lt : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx lt) :
    ∃ q trctx cctx lC,
      (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ id cctx lC ∧
      ctx = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second ∧
      cctx = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      ∀ w, AbstractChain.msgViewOf (chainPC pcall0 codec)
          (EnumeratedNetwork.transitionEvent crypto tr.base) = some w →
        EnumeratedNetwork.transitionEvent crypto (InvarCover.chainTr wf crypto codec st tr qy).base
          = EnumeratedNetwork.transitionEvent crypto tr.base := by
  obtain ⟨C1, l1, hb1, -, -⟩ := InvarChain.transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
  obtain ⟨l2, hb2, -⟩ := InvarCover.transition1_fwd (AbstractProtocol2Sum.codec1 codec) _
    (AbstractProtocol2Sum.state1 st) (InvarCover.innerTr wf crypto codec st tr qy) hb1
    (honest_nodes1 hn)
  have hbC : (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ id C1.first l2 := hb2
  obtain ⟨q, trctx, l0, rfl, htb, hcc, -, ⟨lS, hbS, -⟩, hchq, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hq.1 hn hbC
  rw [hb] at hbS
  obtain ⟨-, hctx, -⟩ := EnumeratedNetwork.Transition.local_.inj hbS
  refine ⟨q, trctx, C1.first, l2, hbC, hctx, hcc, hchq, ?_⟩
  intro w hw
  rw [htb] at hw ⊢
  cases l0 with
  | interrupt => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
  | timeout t => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
  | message cr src msg ps =>
    have hw' : (chainPC pcall0 codec).msgView msg = some w := hw
    have e := EntryArms2.chain_l_eq wf pcall0 crypto codec st tr q hI.1.2.2 hn hbC htb hw'
    rw [hbC, e]
    rfl

theorem reportHeld_holds (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) :
    ReportHeld wf pcall0 crypto codec := by
  intro st tr qy id node hI hq hn ctx lt hb x hx
  obtain ⟨q, trctx, cctx, lC, hbC, hctx, hcc, hchq, hev⟩ :=
    step_link wf pcall0 crypto codec st tr qy hI hq hn hb
  have hlt := HonestNode.lt (honest_nodes1 (honest_nodes1 hn))
  have hv := hchq.1 node.first.first (honest_nodes1 (honest_nodes1 hn))
  subst hctx
  dsimp only
  obtain ⟨w, c, val⟩ := x
  rcases hx with hx | hx
  · have hx' : q.first.first.nowPrecommit cctx.toReads = some (w, c, val) := by
      rw [hcc]; exact hx
    obtain ⟨hmw, hcw, -⟩ := (hv.2.2.1 cctx.toReads).2 w c val hx'
    have hst := hv.2.2.2.2.2.2.2.2.1
    rw [← hev w hmw] at hst
    have h := AbstractChain.nowPrecommit_stores _ crypto _ node.first.first.time _
      node.first.first hbC hst hx'
    dsimp only
    rw [hcw, chain_views_local _ crypto _ _ id _ w hbC hlt]
    exact h
  · have hx' : q.first.first.nowCommit cctx.toReads = some (w, c, val) := by
      rw [hcc]; exact hx
    obtain ⟨hmw, hcw, -⟩ := (hv.1 cctx.toReads).2 w c val hx'
    obtain ⟨w', hmw', hs⟩ := ((hv.1 cctx.toReads).1).1 (by rw [hx']; rfl)
    rw [hmw] at hmw'
    cases hmw'
    rw [← hev w hmw] at hs
    dsimp only
    rw [hcw]
    exact Or.inr (EntryArms2.chain_commit_of_step _ crypto _ _ id _ w hbC hlt hs)

theorem lockSourceHeld_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) :
    LockSourceHeld wf pcall0 crypto codec :=
  lockSourceHeld_of wf pcall0 crypto codec (reportHeld_holds wf pcall0 crypto codec)

theorem entered_arms (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) {w : View} {p : ViewProof}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered = some (w, p)) :
    (∃ v c val, (HotStuffLogServiceImplementation.readings wf codec evt q chk).committed =
        some (v, c, val) ∧ w = v + 1) ∨
    (∃ v vp pl, (HotStuffLogServiceImplementation.readings wf codec evt q chk).nowVC =
        some (v, vp, pl) ∧ w = v + 1) ∨
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).nowEnter = some (w, p) := by
  unfold HotStuffLogServiceImplementation.readings at h
  simp only at h
  rcases EntryArms2.orElse3_some _ _ _ _ h with h1 | h1 | h1
  · obtain ⟨⟨v, c, val⟩, hy, hg⟩ :=
      EntryArms2.map_some _ _ _ (EntryArms2.filter_some _ _ _ h1)
    cases hg
    exact Or.inl ⟨v, c, val, hy, rfl⟩
  · obtain ⟨⟨v, vp, pl⟩, hy, hg⟩ :=
      EntryArms2.map_some _ _ _ (EntryArms2.filter_some _ _ _ h1)
    cases hg
    exact Or.inr (Or.inl ⟨v, vp, pl, hy, rfl⟩)
  · exact Or.inr (Or.inr (EntryArms2.filter_some _ _ _ h1))

theorem enteredStored_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) :
    EnteredStored wf pcall0 crypto codec := by
  intro st tr qy id node ctx l w p hI hq hn hb he hlt
  obtain ⟨q, trctx, cctx, lC, hbC, hctx, hcc, hchq, hev⟩ :=
    step_link wf pcall0 crypto codec st tr qy hI hq hn hb
  have hlt' := HonestNode.lt (honest_nodes1 (honest_nodes1 hn))
  have hv := hchq.1 node.first.first (honest_nodes1 (honest_nodes1 hn))
  subst hctx
  have hre : (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered = some (w, p) := he
  rw [chain_views_local _ crypto _ _ id _ w hbC hlt']
  have key : ∀ v, AbstractChain.msgViewOf (chainPC pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto tr.base) = some v → w = v + 1 →
      (AbstractChain.nextViewNode (chainPC pcall0 codec) crypto (chainSt st)
        node.first.first.time (InvarCover.chainTr wf crypto codec st tr qy) w
        (node.first.first.views w)).entry.isSome = true := by
    intro v hmv hw
    have hev' := hev v hmv
    rw [← hev', hbC] at hmv
    refine LiveInvarNoGap.nvn_entry_of_interrupt _ crypto _ _ _ w _ hbC ?_ ?_
    · cases lC with
      | interrupt => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hmv
      | timeout t => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hmv
      | message cr src msg ps =>
        have hm : (chainPC pcall0 codec).msgView msg = some v := hmv
        simp only [AbstractChain.SeesInterrupt, hm]
        subst hw
        exact ⟨Nat.succ_ne_self v, Or.inl rfl⟩
    · have hpe : (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pentry = some p := by
        rw [readings_pentry, hre]
      have hpv : (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pview = w := by
        rw [readings_pview, hre]
      have h1 := LiveGap.interruptEntry_pview wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest
        (by rw [hpe]; rfl)
      rw [hpv] at h1
      rw [hcc]
      exact h1
  rcases entered_arms wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      trctx.checkRequest hre with
    ⟨v, c, val, hy, hw⟩ | ⟨v, vp, pl, hy, hw⟩ | hnow
  · exact key v ((hv.1 cctx.toReads).2 v c val (by rw [hcc]; exact hy)).1 hw
  · exact key v ((hv.2.2.2.2.1 cctx.toReads).2 v vp pl (by rw [hcc]; exact hy)).1 hw
  · have hnow' : q.first.first.nowEnterView cctx.toReads = some (w, p) := by
      rw [hcc]; exact hnow
    have hmw := ((hv.2.2.2.1 cctx.toReads).2 w p hnow').1
    have hok := hv.2.2.2.1
    rw [← hev w hmw] at hok
    exact AbstractChain.nowEnter_stores _ crypto _ node.first.first.time _
      node.first.first hbC hok hnow'

theorem ctxInv_next_holds (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : CtxInv st) : CtxInv (nextState wf pcall0 crypto codec st tr qy) :=
  ctxInv_next wf pcall0 crypto codec st tr qy (enteredStored_holds wf pcall0 crypto codec)
    (lockSourceHeld_holds wf pcall0 crypto codec) hI hq h

def VotedEntered (st : State P1 P2) : Prop :=
  ∀ id (node : AbstractChain.Node) v, HonestNode (chainSt st).nodes id node →
    (node.views v).voted = true → ((node.views v).entry).isSome = true

def LockCertified (st : State P1 P2) : Prop :=
  ∀ id (node : AbstractChain.Node) v, HonestNode (chainSt st).nodes id node →
    (((node.views v).locked).isSome = true ∨ ((node.views v).commit).isSome = true) →
    ((chainSt st).extra.certified v).isSome = true

theorem lockSomeEntered_of_cert {st : State P1 P2} (hC : VotedStored.CertVotedLS st)
    (hV : VotedEntered st) (hL : LockCertified st) : LockSomeEntered st := by
  intro id node v hn hl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hL id node v hn hl)
  obtain ⟨id', n', pay, hn', hvt, -, -⟩ := hC v b hb
  exact ⟨id', n', hn', hV id' n' v hn' hvt⟩

theorem liveStepCore_final (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (hp : VPreX wf pcall0 crypto codec st tr qy h src)
    (hent : ∃ w, MeasureV2.EnteredJ st w) (hci : CtxInv st)
    (hC : VotedStored.CertVotedLS st) (hV : VotedEntered st) (hL : LockCertified st)
    (hS : SendCoversLock st) :
    LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  liveStepCore_of_vpreE wf pcall0 crypto codec st tr qy h src hp hent hci.1 hci.2
    (lockSomeEntered_of_cert hC hV hL) hS

theorem liveStepCore_final_q (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hany : AnyEntered st) (h : CtxInv st)
    (hC : VotedStored.CertVotedLS st) (hV : VotedEntered st) (hL : LockCertified st)
    (hS : SendCoversLock st) :
    LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  liveStepCore_holds wf pcall0 crypto codec st tr qy hq h.1 hany h.2
    (lockSomeEntered_of_cert hC hV hL) hS

end LiveCtxLinks

end HotStuffLogServiceRestriction
