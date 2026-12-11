import Lib4H.HotStuffLogService.QcLedgerStep
import Lib4H.HotStuffLogService.SendOriginStep
import Lib4H.HotStuffLogService.FetchDecideFacts2
import Lib4H.HotStuffLogService.IndepFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace QcLedger2

open LiveRef LiveGlue QcLedger QcLedgerStep
open SrcGuardFacts (qcNext)

def PostRunFrontierLeD (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) (cs : AbstractChainState.Node) : Prop :=
  HotStuffLogServiceImplementation.frontier wf cl r.run r.decision ≤ qcNext cs.decidedQC

def DecidedLeCommitN (cs : AbstractChainState.Node) : Prop :=
  AbstractChainState.QCLe cs.decidedQC cs.commitQC

section Edge
variable {M CS P1 P2 Nonce : Type}

def DecidedLeCommit (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node → DecidedLeCommitN node.first.second

theorem decidedLeCommit_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : Invar wf pcall0 crypto codec st) : DecidedLeCommit st := by
  intro src node hn
  have hD := (hinv.2.2.2 src node hn).1.2.decided
  exact qcle_trans hD.2.2.1 hD.2.2.2

def FrontierWitDN (chpc : AbstractChain.PrivateCall P1) (ex : AbstractChain.ExtraState P1)
    (n : AbstractChainState.Node) : Prop :=
  n.frontier = 0 ∨ ∃ cv b, (CertP chpc ex cv ∧ CertPC ex cv) ∧
    HotStuffBlock.blockOfValue cv.2 = some b ∧ n.frontier ≤ b.height + 1 ∧
    AbstractChainState.QCLe (some cv) n.decidedQC

def FrontierLeDecided (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node →
    FrontierWitDN (chainPC pcall0 codec) st.extra.first.first node.first.second

theorem frontierLeDecided_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : FrontierLeDecided pcall0 codec st := by
  intro src node hn
  left
  rw [(node_init hi hn).2.1]
  rfl

theorem frontier_le_decNext {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : Invar wf pcall0 crypto codec st) (hF : FrontierLeDecided pcall0 codec st)
    {src : NodeID} {node : Node} (hn : HonestNode st.nodes src node) :
    node.first.second.frontier ≤ qcNext node.first.second.decidedQC := by
  rcases hF src node hn with h0 | ⟨cv, b, hcv, hb, hle, hq⟩
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨c, hc, hv⟩ := hq cv rfl
    have L := (hinv.2.2.2 src node hn).1.2
    have hm := qcNext_mono hinv.1 hcv (L.decided.2.1 c hc).1 hv
    rw [hc]
    have e : qcNext (some cv) = b.height + 1 := by
      obtain ⟨_, v⟩ := cv
      simp [qcNext, hb]
    omega

theorem post_frontier_le_decNext (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hinv : Invar wf pcall0 crypto codec st)
    (hF : FrontierLeDecided pcall0 codec st) {src : NodeID} {n n' : Node}
    (hn : HonestNode st.nodes src n)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src n') :
    n'.first.second.frontier ≤ qcNext n.first.second.decidedQC := by
  have hpre := frontier_le_decNext hinv hF hn
  have e2 := (JoinFacts.node_join wf pcall0 crypto codec st tr qy hn hn').1
  rcases LogFacts.cs_nextNode_frontier _ crypto _ (JoinStep.csTr wf crypto codec st tr qy) src
    n.first.second with e | ⟨ctx, l, hb, e⟩
  · rw [← e2] at e; rw [e]; exact hpre
  · rw [← e2] at e
    split at e
    · split at e
      · rename_i hs
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
        unfold AbstractChainState.nowDecided at hx
        split at hx
        · cases hx
        · obtain ⟨cv, b, hq, hb, hle⟩ := decidedAt_some hx
          rw [applyCommittedOpt_decidedQC] at hq
          rw [applyCommittedOpt_frontier] at hle
          rw [e, hq]
          have e' : qcNext (some cv) = b.height + 1 := by
            obtain ⟨_, v⟩ := cv
            simp [qcNext, hb]
          omega
      · rw [e]; exact hpre
    · simp at e
      rw [e]; exact hpre

theorem frontierLeDecided_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hinv : Invar wf pcall0 crypto codec st)
    (hF : FrontierLeDecided pcall0 codec st) :
    FrontierLeDecided pcall0 codec (nextState wf pcall0 crypto codec st tr qy) := by
  intro src node' hn'
  obtain ⟨n, hn0, -, -, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have e2 := (JoinFacts.node_join wf pcall0 crypto codec st tr qy hn0 hn').1
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  have hInv := (hinv.2.2.2 src n hn0).1
  have hdl : AbstractChainState.QCLe n.first.second.decidedQC node'.first.second.decidedQC := by
    rw [e2]; exact FetchDecideFacts2.nextNode_decided_le _ crypto _ _ src _ hInv
  have same : node'.first.second.frontier = n.first.second.frontier →
      FrontierWitDN (chainPC pcall0 codec)
        (nextState wf pcall0 crypto codec st tr qy).extra.first.first node'.first.second := by
    intro e
    rcases hF src n hn0 with h0 | ⟨cv, b, hcv, hb, hle, hq⟩
    · left; rw [e, h0]
    · right
      exact ⟨cv, b, certTransport hg hcv, hb, e ▸ hle, qcle_trans hq hdl⟩
  rcases LogFacts.cs_nextNode_frontier _ crypto _ (JoinStep.csTr wf crypto codec st tr qy) src
    n.first.second with e | ⟨ctx, l, hb, e⟩
  · rw [← e2] at e; exact same e
  · rw [← e2] at e
    split at e
    · split at e
      · rename_i hs
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
        unfold AbstractChainState.nowDecided at hx
        split at hx
        · cases hx
        · obtain ⟨cv, b, hq, hb, hle⟩ := decidedAt_some hx
          rw [applyCommittedOpt_decidedQC] at hq
          rw [applyCommittedOpt_frontier] at hle
          have hD := hInv.2.decided
          right
          refine ⟨cv, b, certTransport hg ?_, hb, by omega, ?_⟩
          · have h3 := hD.2.1 cv hq
            exact ⟨h3.1, h3.2.2⟩
          · exact qcle_trans (fun y hy => ⟨y, hq ▸ hy, Nat.le_refl _⟩) hdl
      · exact same e
    · simp at e
      exact same e

theorem postRunFrontierLeD_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (q : Query) {d : NodeID} {trctx : ReplicatedLogServiceAPI.Context}
    {l0 : EnumeratedNetwork.LocalTransition Nonce} (htb : tr.base = .local_ d trctx l0)
    {n : Node} (hn : HonestNode st.nodes d n)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : LogFacts.QV pcall0 crypto codec st tr (some q))
    (hE : ExecLeInv st) (hF : FrontierLeDecided pcall0 codec st)
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second n.second) :
    PostRunFrontierLeD wf q.second
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest)
      n.first.second := by
  obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr (some q) hn
  unfold PostRunFrontierLeD
  rw [← SendOriginStep.leader_exec wf pcall0 crypto codec st tr q hqv htb hn hn' hcl]
  exact le_trans
    (execLeFrontier_next wf pcall0 crypto codec st tr (some q) hinv hqv hE.1 hE.2 d n' hn')
    (post_frontier_le_decNext wf pcall0 crypto codec st tr (some q) hinv hF hn hn')

end Edge

variable {P1 : Type}

theorem pickGood_of' {chpc : AbstractChain.PrivateCall P1} {ex : AbstractChain.ExtraState P1}
    (hs : ChainSafe ex) (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) (cs : AbstractChainState.Node)
    (hdc : DecidedLeCommitN cs) (hpg : PrepGeCommitN cs)
    (hdcert : ∀ d, cs.decidedQC = some d → CertP chpc ex d ∧ CertPC ex d)
    (hbelow : SrcQcBelow r cs)
    (hhcert : ∀ h, r.highQC = some h → CertP chpc ex h)
    (hhigh : ∀ p, cs.prepareQC = some p → p.1.view < r.pview →
      ∃ h, r.highQC = some h ∧ p.1.view ≤ h.1.view)
    (hfr : PostRunFrontierLeD wf cl r cs) :
    LiveClosedLS.PickGood wf cl r := by
  cases hd : cs.decidedQC with
  | some d =>
    obtain ⟨c, hc, hdc'⟩ := hdc d hd
    obtain ⟨p, hp, hcp⟩ := hpg c hc
    obtain ⟨h, hh, hph⟩ := hhigh p hp (hbelow p hp)
    exact pickGood_of hs wf cl r d (hdcert d hd)
      ⟨h, hh, hhcert h hh, Nat.le_trans hdc' (Nat.le_trans hcp hph)⟩
      (by have := hfr; unfold PostRunFrontierLeD at this; rw [hd] at this; exact this)
  | none =>
    have h0 : HotStuffLogServiceImplementation.frontier wf cl r.run r.decision = 0 := by
      have := hfr; unfold PostRunFrontierLeD at this; rw [hd] at this; exact Nat.le_zero.mp this
    intro val proof key _
    cases hq : r.highQC with
    | none =>
      let rq := RClientsImplementation.packRequest proof val
      exact ⟨{ parentView := none, height := 0, request := some rq },
        by simp [HotStuffLogServiceImplementation.blockOn, rq], by rw [h0]⟩
    | some h =>
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (hhcert h hq).2.1
      obtain ⟨c, hval⟩ := h
      simp only [AbstractChain.blockOf] at hb'
      let rq := RClientsImplementation.packRequest proof val
      exact ⟨{ parentView := some c.view, height := b'.height + 1, request := some rq },
        by simp [HotStuffLogServiceImplementation.blockOn, hb', rq],
        by rw [h0]; exact Nat.zero_le _⟩

theorem pickGood_of_top {P2 : Type} {st : State P1 P2} {chpc : AbstractChain.PrivateCall P1}
    (hs : ChainSafe (chainSt st).extra) (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) (cs : AbstractChainState.Node)
    (hdc : DecidedLeCommitN cs) (hpg : PrepGeCommitN cs)
    (hdcert : ∀ d, cs.decidedQC = some d → CertP chpc (chainSt st).extra d ∧
      CertPC (chainSt st).extra d)
    (hcert : ∀ p, cs.prepareQC = some p → CertP chpc (chainSt st).extra p)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (htop : ∀ v, r.pview < v → ¬ AbstractChain.SomeEntered (chainSt st).nodes v)
    (hsent : ((chainSt st).extra.certified r.pview).isSome = true →
      (chainSt st).extra.send r.pview ≠ none)
    (hnone : (chainSt st).extra.send r.pview = none)
    (hhcert : ∀ h, r.highQC = some h → CertP chpc (chainSt st).extra h)
    (hhigh : ∀ p, cs.prepareQC = some p → p.1.view < r.pview →
      ∃ h, r.highQC = some h ∧ p.1.view ≤ h.1.view)
    (hfr : PostRunFrontierLeD wf cl r cs) :
    LiveClosedLS.PickGood wf cl r :=
  pickGood_of' hs wf cl r cs hdc hpg hdcert
    (srcQcBelow_of_top r cs hcert hC hV htop hsent hnone) hhcert hhigh hfr

end QcLedger2

end HotStuffLogServiceRestriction
