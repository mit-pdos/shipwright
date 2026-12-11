import Lib4H.HotStuffLogService.NodeCond

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace Checkpoints

open JoinStep NodeCond

variable {M CS P1 P2 Nonce : Type}

theorem rc_casts (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (n : AbstractRClients.Node)
    {d : NodeID} {c : RClientsAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ d c l)
    (hl : ∀ t, l ≠ .timeout t) :
    (AbstractRClients.nextNodeLocal pcall crypto S T n).casts =
      RClientsImplementation.castsAfter S.extra.params n.casts n.ledger
        (AbstractRClients.stepped S.extra.params n c).1 (c.snapshot ()) := by
  unfold AbstractRClients.nextNodeLocal
  rw [hb]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt => rfl
  | message _ _ _ _ => rfl

theorem casts_mono (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID)
    (n : AbstractRClients.Node) :
    n.casts ⊆ (AbstractRClients.nextNode pcall crypto S T id n).casts := by
  unfold AbstractRClients.nextNode
  rcases hb : T.base with g | ⟨d, c, l⟩
  · exact subset_rfl
  · simp only
    split_ifs
    · by_cases hto : ∃ t, l = .timeout t
      · obtain ⟨t, rfl⟩ := hto
        rw [NodeStep.rc_timeout pcall crypto S T n hb]
      · rw [rc_casts pcall crypto S T n hb (fun t e => hto ⟨t, e⟩)]
        unfold RClientsImplementation.castsAfter
        split_ifs
        · exact Set.subset_union_left
        · exact subset_rfl
    · exact subset_rfl

theorem cast_local {Priv : Type} (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Priv) (crypto : Cryptosystem Nonce)
    (st : HSLedgerLogService.State Priv)
    (tr : AbstractReplicatedLogService.Transition Priv Nonce) {d : NodeID}
    {ctx : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) (hl : ∀ t, l ≠ .timeout t) :
    HSLedgerLogService.cast_ wf pcall crypto st tr =
      ifHonest st.nodes d (fun node =>
        if ExecutionLedger.reaches node.ledger
            (HSLedgerLogService.stepped wf pcall crypto st tr node)
            st.extra.params.period = true then
          some ((HSLedgerLogService.stepped wf pcall crypto st tr node).exec,
            ExecutionLedger.counters
              (HSLedgerLogService.stepped wf pcall crypto st tr node)
              st.extra.params.issuers,
            ctx.snapshot ())
        else none) none := by
  unfold HSLedgerLogService.cast_
  rw [hb]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt => simp only [↓reduceIte]
  | message _ _ _ _ => simp only [↓reduceIte]

theorem checkpoints_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0 params) interpretNode st
    let atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
      { base := tr.base,
        abs := interpretTransition wf pcall0 crypto codec st tr qy }
    HSLedgerLogService.nextCheckpoints wf
        ((interpretPrivateCall wf pcall0) codec) crypto ast atr =
      checkpointsOf (nextState wf pcall0 crypto codec st tr qy) := by
  intro ast atr
  set st' := nextState wf pcall0 crypto codec st tr qy with hst'
  have hcp : ast.extra.checkpoints = checkpointsOf st := rfl
  have hback : ∀ id node', HonestNode st'.nodes id node' →
      ∃ m, HonestNode st.nodes id m ∧
        node'.second = AbstractRClients.nextNode (clPC pcall0 codec) crypto
          (clSt st) (clTr wf crypto codec st tr qy) id m.second := by
    intro id node' h
    obtain ⟨m, hm, -, -, e3⟩ :=
      JoinStep.nextState_honest wf pcall0 crypto codec st tr qy h
    exact ⟨m, hm, e3⟩
  have hold : checkpointsOf st ⊆ checkpointsOf st' := by
    rintro x ⟨id, m, hm, hx⟩
    obtain ⟨n', hn', e'⟩ := next_at wf pcall0 crypto codec st tr qy hm
    exact ⟨id, n', hn', by rw [e']; exact casts_mono _ _ _ _ _ _ hx⟩
  have hother : ∀ id m, (∀ d c l, tr.base = .local_ d c l → d ≠ id) →
      AbstractRClients.nextNode (clPC pcall0 codec) crypto (clSt st)
        (clTr wf crypto codec st tr qy) id m = m := by
    intro id m hne
    unfold AbstractRClients.nextNode
    rcases htb : tr.base with g | ⟨d, c, l⟩
    · have : (clTr wf crypto codec st tr qy).base = .global g :=
        (JoinStep.global_components wf crypto codec st tr qy g (by
          rcases tr with ⟨base, abs⟩
          simp only at htb
          subst htb
          rfl)).2.2
      rw [this]
    · obtain ⟨c', l', hT, -⟩ := clTr_dest wf crypto codec st tr qy htb
      rw [hT]
      simp only
      rw [if_neg (fun h => hne d c l htb h.symm)]
  rcases htb : tr.base with g | ⟨d, trctx, l⟩
  ·
    have hatr : atr.base = .global g := htb
    unfold HSLedgerLogService.nextCheckpoints
    rw [hatr]
    simp only
    rw [hcp]
    refine Set.Subset.antisymm hold ?_
    rintro x ⟨id, node', hn', hx⟩
    obtain ⟨m, hm, e⟩ := hback id node' hn'
    rw [e, hother id m.second (fun d c l h => by rw [htb] at h; cases h)] at hx
    exact ⟨id, m, hm, hx⟩
  have hatr : atr.base = .local_ d trctx l := htb
  by_cases hH : ∃ n, HonestNode st.nodes d n
  · obtain ⟨n, hn⟩ := hH
    obtain ⟨n', hn', e'⟩ := next_at wf pcall0 crypto codec st tr qy hn
    have hsub : n.second.casts ⊆ checkpointsOf st :=
      fun x hx => ⟨d, n, hn, hx⟩
    have hst'cp : checkpointsOf st' = checkpointsOf st ∪ n'.second.casts := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro x ⟨id, node', hnd', hx⟩
        by_cases hid : id = d
        · subst hid
          have := LogFacts.honest_unique hnd' hn'
          subst this
          exact Or.inr hx
        · obtain ⟨m, hm, e⟩ := hback id node' hnd'
          rw [e, hother id m.second (fun d' c l' h => by
            rw [htb] at h; cases h; exact Ne.symm hid)] at hx
          exact Or.inl ⟨id, m, hm, hx⟩
      · rintro x (hx | hx)
        · exact hold hx
        · exact ⟨d, n', hn', hx⟩
    rw [hst'cp]
    obtain ⟨q, l', hq, hT, hl, hch, hcs, hcl, hsec⟩ :=
      step_at wf pcall0 crypto codec st tr qy hqv htb hn
    have hT' : (clTr wf crypto codec st tr qy).base =
        .local_ d (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto atr.base) q trctx).second
          l' := hT
    have hrec := rec_eq wf pcall0 crypto codec params st hinv hn q
      (EnumeratedNetwork.transitionEvent crypto atr.base) hch hcs hcl hsec
      ast rfl trctx.checkRequest
    have hloc : n'.second = AbstractRClients.nextNodeLocal (clPC pcall0 codec)
        crypto (clSt st) (clTr wf crypto codec st tr qy) n.second := by
      rw [e']
      unfold AbstractRClients.nextNode
      rw [hT]
      simp only [↓reduceIte]
    have hH' : HonestNode ast.nodes d (interpretNode codec st d n) :=
      honest_semiInterpret_of hn
    unfold HSLedgerLogService.nextCheckpoints
    rw [hatr]
    simp only
    rw [hcp, hloc]
    by_cases hto : ∃ t, l = .timeout t
    · obtain ⟨t, rfl⟩ := hto
      have hl't : l' = .timeout t := by
        rcases hl with h | ⟨_, _, _, _, _, h⟩
        · exact h
        · cases h
      subst hl't
      have hc : HSLedgerLogService.cast_ wf
          ((interpretPrivateCall wf pcall0) codec) crypto ast atr = none := by
        unfold HSLedgerLogService.cast_
        rw [hatr]
        simp
      rw [hc, NodeStep.rc_timeout _ crypto _ _ _ hT]
      exact (Set.union_eq_left.2 hsub).symm
    have hnt : ∀ t, l ≠ .timeout t := fun t h => hto ⟨t, h⟩
    have hnt' : ∀ t, l' ≠ .timeout t := by
      intro t h
      subst h
      rcases hl with h | ⟨h, _⟩
      · exact hnt t h.symm
      · cases h
    have hxl := NodeStep.stepped_eq wf pcall0 crypto codec q (clSt st) ast atr
      hatr n.second rfl hrec
    rw [cast_local wf _ crypto ast atr hatr hnt, ifHonest_of_honestNode hH',
      rc_casts _ crypto _ _ _ hT' hnt', hxl]
    unfold RClientsImplementation.castsAfter
    have hper : ast.extra.params.period = (clSt st).extra.params.period := rfl
    have hiss : ast.extra.params.issuers = (clSt st).extra.params.issuers :=
      rfl
    simp only [interpretNode, hper, hiss]
    split_ifs with hr
    · rw [← Set.union_assoc, Set.union_eq_left.2 hsub]
      rfl
    · exact (Set.union_eq_left.2 hsub).symm
  ·
    have hnone : HSLedgerLogService.cast_ wf
        ((interpretPrivateCall wf pcall0) codec) crypto ast atr = none := by
      unfold HSLedgerLogService.cast_
      rw [hatr]
      simp only
      split_ifs
      · rfl
      · apply ifHonest_of_not
        intro hg
        obtain ⟨m, hm⟩ := honestNode_iff_guard.2 hg
        obtain ⟨n, hn, -⟩ := honest_semiInterpret hm
        exact hH ⟨n, hn⟩
    unfold HSLedgerLogService.nextCheckpoints
    rw [hatr]
    simp only
    rw [hnone]
    simp only
    rw [hcp]
    refine Set.Subset.antisymm hold ?_
    rintro x ⟨id, node', hnd', hx⟩
    obtain ⟨m, hm, e⟩ := hback id node' hnd'
    have hne : id ≠ d := by
      rintro rfl
      exact hH ⟨m, hm⟩
    rw [e, hother id m.second (fun d' c l' h => by
      rw [htb] at h; cases h; exact Ne.symm hne)] at hx
    exact ⟨id, m, hm, hx⟩

end Checkpoints

end HotStuffLogServiceRestriction
