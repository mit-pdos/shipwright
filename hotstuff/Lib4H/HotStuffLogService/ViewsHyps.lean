import Lib4H.HotStuffLogService.PhaseViews
import Lib4H.HotStuffLogService.ProposalFresh

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ViewsHyps

open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews

theorem next_length {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) :
    (ProofBuilder.next tickOk ne nn st tr).nodes.length = st.nodes.length := by
  unfold ProofBuilder.next
  split_ifs
  · rfl
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> rfl
    · show (ProofBuilder.nextNodes nn st _).length = _
      simp [ProofBuilder.nextNodes, Dafny.Seq.gen]

variable {M CS P1 P2 Nonce : Type}

theorem nodesLen_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    NodesLen st (nextState wf pcall0 crypto codec st tr qy) :=
  next_length _ _ _ st _

theorem certKept_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    CertKept (Ex st) (Ex (nextState wf pcall0 crypto codec st tr qy)) := by
  intro u b h
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · show (nextState wf pcall0 crypto codec st tr qy).extra.first.first.certified u = _
    rw [e]; exact h
  · show (nextState wf pcall0 crypto codec st tr qy).extra.first.first.certified u = _
    rw [e]
    unfold AbstractChain.nextBase
    split
    · exact h
    · unfold ifHonest
      split
      · exact AbstractChain.nextExtra_certified_keep _ _ (chainSt st) _ u b h
      · exact h

theorem nvn_commit_keep {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State Private) (time : Time)
    (T : AbstractChain.Transition Private Nonce) (w : View)
    (vn : AbstractChain.ViewNode) (h : vn.commit.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).commit = vn.commit := by
  unfold AbstractChain.nextViewNode
  split
  · rfl
  · dsimp only
    split_ifs with hc
    · rw [hc.1] at h; exact absurd h (by simp)
    · rfl

theorem chain_nextNode_commit_keep {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private) (tr : AbstractChain.Transition Private Nonce)
    (id : NodeID) (node : AbstractChain.Node) {w : View}
    (h : ((node.views w).commit).isSome = true) :
    ((AbstractChain.nextNode pcall crypto st tr id node).views w).commit =
      (node.views w).commit := by
  unfold AbstractChain.nextNode
  split
  · split
    · unfold AbstractChain.nextNodeLocal
      split
      · rfl
      · exact nvn_commit_keep _ _ _ _ _ _ _ h
    · rfl
  · rfl

theorem commitHitKept_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    CommitHitKept st (nextState wf pcall0 crypto codec st tr qy) := by
  rintro u ⟨id, n, hn, hc⟩
  obtain ⟨n', hn', he⟩ :=
    LedgerStep.next_honest_fwd _ _ _ st (rTr wf crypto codec tr qy) hn
  refine ⟨id, n', hn', ?_⟩
  rcases he with rfl | rfl
  · exact hc
  · rw [JoinStep.childNode_eq]
    rcases hc with hc | ⟨p, hp, hce⟩
    · left
      rw [chain_nextNode_commit_keep _ _ _ _ _ _ hc]; exact hc
    · right
      refine ⟨p, ?_, hce⟩
      rw [chain_nextNode_entry_keep _ _ _ _ _ _ (by simp [hp])]; exact hp

def HA (node : AbstractRClients.Node) : Prop :=
  ∀ k, k ∈ node.held → k ∈ node.arrivals

theorem ha_releaseKey {node : AbstractRClients.Node} (h : HA node) (key : RClientsAPI.Key) :
    HA (AbstractRClients.releaseKey node key) := by
  unfold AbstractRClients.releaseKey
  split
  · intro k hk
    have hk' : k ∈ node.held.erase key := hk
    simp only [Dafny.Map.mem_erase] at hk'
    have hk := hk'
    show k ∈ RClientsImplementation.remove node.arrivals key
    rw [remove_eq_filter]
    simp [hk.1, h k hk.2]
  · exact h

theorem ha_release (keys : List RClientsAPI.Key) :
    ∀ {node : AbstractRClients.Node}, HA node → HA (AbstractRClients.release node keys) := by
  induction keys with
  | nil => intro node h; exact h
  | cons x xs ih =>
    intro node h
    unfold AbstractRClients.release
    rw [List.foldl_cons]
    exact ih (ha_releaseKey h x)

theorem ha_unflightDecided {node : AbstractRClients.Node} (h : HA node)
    (d : Option (Nat × Option RClientsAPI.Key)) :
    HA (AbstractRClients.unflightDecided node d) := by
  unfold AbstractRClients.unflightDecided
  split <;> exact h

theorem ha_admit {node : AbstractRClients.Node} (h : HA node) (params expected
    wellformed oc) :
    HA (AbstractRClients.admit_ params node expected wellformed oc) := by
  unfold AbstractRClients.admit_
  split
  · split
    · intro k hk
      simp only [Dafny.Map.mem_insert] at hk
      show k ∈ node.arrivals ++ [_]
      rcases hk with rfl | hk
      · simp
      · simp [h k hk]
    · exact h
  · exact h

theorem ha_mark {node : AbstractRClients.Node} (h : HA node) (p) :
    HA (AbstractRClients.mark node p) := by
  unfold AbstractRClients.mark
  split
  · exact h
  · dsimp only
    split
    · split
      · exact h
      · exact h
    · exact h

theorem ha_nextNode {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (h : HA node) :
    HA (AbstractRClients.nextNode pcall crypto st tr id node) := by
  unfold AbstractRClients.nextNode
  split
  · split
    · unfold AbstractRClients.nextNodeLocal
      split
      · split
        · exact h
        · exact ha_mark (ha_admit (ha_unflightDecided (ha_release _ h) _)
            _ _ _ _) _
      · exact h
    · exact h
  · exact h

def HeldSub (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → HA n.second

theorem heldSub_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : HeldSub st := by
  intro id n hn k hk
  rw [(node_init hi hn).2.2] at hk
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem heldSub_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : HeldSub st) :
    HeldSub (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e]
  exact ha_nextNode _ _ _ _ _ _ (h id n hn)

theorem allArrived_of {st : State P1 P2} {k0 : RClientsAPI.Key} (h : HeldSub st)
    (hk : ∀ id n, HonestNode st.nodes id n → k0 ∈ n.second.held) : AllArrived st k0 :=
  fun id n hn => h id n hn k0 (hk id n hn)

def propView {Private Nonce : Type} (T : AbstractChain.Transition Private Nonce) : Nat :=
  match T.base with
  | .local_ _ ctx _ =>
    match ctx.interrupt () with
    | .propose w' _ _ _ => w' + 1
    | _ => 0
  | .global _ => 0

theorem honestSend_nextBase {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State Private) (T : AbstractChain.Transition Private Nonce) (u : View)
    (h : AbstractChain.HonestSend (AbstractChain.nextBase pcall crypto S T) u) :
    AbstractChain.HonestSend S.extra u ∨ u < propView T := by
  obtain ⟨v, pf, hs⟩ := h
  unfold AbstractChain.nextBase at hs
  split at hs
  · exact Or.inl ⟨v, pf, hs⟩
  · unfold ifHonest at hs
    split at hs
    · change AbstractChain.nextSend pcall crypto S T u = _ at hs
      unfold AbstractChain.nextSend at hs
      by_cases h1 : (S.extra.send u).isSome = true
      · rw [if_pos h1] at hs; exact Or.inl ⟨v, pf, hs⟩
      · rw [if_neg h1] at hs
        split at hs
        · rename_i dest ctx l heq
          by_cases hp : AbstractChain.HonestProposal pcall crypto S T u
          · right
            unfold AbstractChain.HonestProposal at hp
            rw [heq] at hp
            have hi := hp.2.2.2
            unfold propView
            rw [heq]
            dsimp only
            revert hi
            cases ctx.interrupt () <;> simp_all
          · rw [if_neg hp] at hs
            by_cases hm : AbstractChain.MaliciousProposal pcall S T u
            · rw [if_pos hm] at hs
              split at hs
              · simp at hs
              · simp at hs
            · rw [if_neg hm] at hs; simp at hs
        · simp at hs
    · exact Or.inl ⟨v, pf, hs⟩

theorem sendsFiniteH_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : SendsFiniteH st := by
  refine ⟨0, fun u _ ⟨v, pf, hs⟩ => ?_⟩
  have := hi.1.2.2.1 u
  change (st.extra.first.first.send u).isNone = true at this
  rw [hs] at this
  simp at this

theorem sendsFiniteH_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : SendsFiniteH st) :
    SendsFiniteH (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B (propView (JoinStep.chainTr wf crypto codec st tr qy)), fun u hu hs => ?_⟩
  have hB' := hB u (le_trans (le_max_left _ _) hu)
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · have hs' : AbstractChain.HonestSend
        (nextState wf pcall0 crypto codec st tr qy).extra.first.first u := hs
    rw [e] at hs'
    exact hB' hs'
  · have hs' : AbstractChain.HonestSend
        (nextState wf pcall0 crypto codec st tr qy).extra.first.first u := hs
    rw [e] at hs'
    rcases honestSend_nextBase _ _ _ _ u hs' with h1 | h1
    · exact hB' h1
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (le_trans (le_max_right _ _) hu))

theorem commitsFinite_of {st : State P1 P2} (h : SendsFiniteH st) : CommitsFinite st :=
  let ⟨B, hB⟩ := h
  ⟨B, fun u hu hc => hB u hu hc.1⟩

theorem fairConcl_hit {Private Nonce : Type} (pcall : AbstractChain.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Private)
    (T : AbstractChain.Transition Private Nonce) (w : View)
    (hF : FairConcl pcall crypto S T w) :
    ∃ dest node u, HonestNode S.nodes dest node ∧ w ≤ u ∧ AbstractChain.HonestSend S.extra u ∧
      (((AbstractChain.nextNode pcall crypto S T dest node).views u).commit.isSome = true ∨
       ∃ p, ((AbstractChain.nextNode pcall crypto S T dest node).views (u + 1)).entry = some p ∧
         AbstractChain.CommitEntry p u) := by
  unfold FairConcl at hF
  cases hb : T.base with
  | global g => simp only [hb] at hF
  | local_ dest ctx l =>
    cases l <;> simp only [hb] at hF
    obtain ⟨node, hnode, u, hwu, hsend, harm⟩ := hF
    refine ⟨dest, node, u, hnode, hwu, hsend, ?_⟩
    have hloc : AbstractChain.nextNode pcall crypto S T dest node =
        AbstractChain.nextNodeLocal pcall crypto S node T := by
      unfold AbstractChain.nextNode; simp only [hb]; simp
      intro hl; exact absurd hl (Nat.not_le.mpr (HonestNode.lt hnode))
    rw [hloc]
    rcases harm with hc | ⟨-, p, hp, hce⟩
    · left
      unfold AbstractChain.nextNodeLocal AbstractChain.nextViewNode
      simp only [hb]
      rw [ite_cond_eq_true _ _ (eq_true hc)]
      obtain ⟨qc, hq, -⟩ := hc.2.2.1
      rw [hq]; rfl
    · exact Or.inr ⟨p, hp, hce⟩

theorem fairReads_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (w : View) :
    FairReads (chainPC pcall0 codec) crypto st (nextState wf pcall0 crypto codec st tr qy)
      (JoinStep.chainTr wf crypto codec st tr qy) w := by
  intro hF
  obtain ⟨dest, m, u, hm, hwu, hsend, hhit⟩ := fairConcl_hit _ _ _ _ _ hF
  obtain ⟨n, hn, rfl⟩ := honest_of_chainSt hm
  obtain ⟨n', hn'⟩ := honest_fwd wf pcall0 crypto codec st tr qy hn
  obtain ⟨n0, hn0, e1, -, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have h0 : n0 = n := by
    unfold HonestNode at hn hn0
    rw [hn] at hn0
    simpa using hn0.symm
  subst h0
  refine ⟨u, hwu, hsend, dest, n', hn', ?_⟩
  rw [e1]; exact hhit

theorem newSend_local (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {u : View} {val : ViewValue} {pf : ViewProof}
    (h0 : st.extra.first.first.send u = none)
    (h1 : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u =
      some (val, some pf)) :
    ∃ d c l N, (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l ∧
      HonestNode st.nodes d N := by
  have h0' : (chainSt st).extra.send u = none := h0
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [e, h0] at h1; cases h1
  · rw [e] at h1
    unfold AbstractChain.nextBase at h1
    split at h1
    · rw [h0'] at h1; cases h1
    · rename_i dest c l hb
      unfold ifHonest at h1
      split at h1
      · rename_i m hm
        obtain ⟨n1, hn1, _⟩ := honest_of_nodes1 (show HonestNode _ dest m from hm)
        obtain ⟨n, hn, _⟩ := honest_of_nodes1 hn1
        exact ⟨dest, c, l, n, hb, hn⟩
      · rw [h0'] at h1; cases h1

theorem newSend_cases_local (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hheld : ∀ d n, HonestNode st.nodes d n → HeldOk wf n)
    (k0 : RClientsAPI.Key) {u : View} {val : ViewValue} {pf : ViewProof}
    (h0 : st.extra.first.first.send u = none)
    (h1 : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u =
      some (val, some pf)) :
    ∃ d n q trctx l0 b k c l, HonestNode st.nodes d n ∧ qy = some q ∧
      tr.base = .local_ d trctx l0 ∧
      (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l ∧
      AbstractChain.blockOf val = some b ∧
      Measure.blockKey reqValue b = some k ∧
      u = (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).pview ∧
      (k = k0 ∨ k ∈ aheadOf n.second k0 ∨
        ProposalFresh.Unproposable n.second u
          (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
            trctx.checkRequest).expected k0) := by
  obtain ⟨d, n, q, trctx, l0, b, k, hn, hq, htb, hb, hk, hu, hc⟩ :=
    ProposalFresh.newSend_cases_of wf pcall0 crypto codec st tr qy hqv hheld
      k0 h0 h1
  obtain ⟨d', c, l, N, hb', hN⟩ := newSend_local wf pcall0 crypto codec st tr qy h0 h1
  obtain ⟨q', trctx', l0', -, htb', -⟩ :=
    JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv hb' hN
  have hdd : d' = d := by
    rw [htb] at htb'
    cases htb'
    rfl
  subst hdd
  exact ⟨d', n, q, trctx, l0, b, k, c, l, hn, hq, htb, hb', hb, hk, hu, hc⟩

def K0Proposable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (k0 : RClientsAPI.Key) : Prop :=
  ∀ u val pf, (Ex st).send u = none →
    (Ex (nextState wf pcall0 crypto codec st tr qy)).send u = some (val, some pf) →
    ∀ d n q trctx l0 c l, HonestNode st.nodes d n → qy = some q →
      tr.base = .local_ d trctx l0 →
      (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l →
      u = (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).pview →
      ¬ ProposalFresh.Unproposable n.second u
        (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q
          trctx.checkRequest).expected k0

end ViewsHyps

end HotStuffLogServiceRestriction
