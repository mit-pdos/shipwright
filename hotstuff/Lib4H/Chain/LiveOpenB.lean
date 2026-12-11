import Lib4H.Chain.LiveTask

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenB

variable {M P Nonce : Type}

open LiveRegion LivePending

theorem not_validTick (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (h : tr.base ≠ .global .tick) :
    ¬ ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy) := by
  unfold ValidTick ProofBuilder.Fair
  cases hb : tr.base with
  | global g =>
    rw [Bridge.rTr_base_global crypto codec qy hb]
    cases g <;> simp_all
  | local_ d c l =>
    cases qy with
    | none => rw [Bridge.rTr_base_local_none crypto codec hb]; simp
    | some q => rw [Bridge.rTr_base_local crypto codec q hb]; simp

theorem sync_le_timer (d : Nat) : d + 1 ≤ AbstractHotStuffView.committingTimer d := by
  simp only [AbstractHotStuffView.committingTimer, AbstractHotStuffView.delayLowerBound,
    AbstractHotStuffView.synchronizationTolerance]
  omega

theorem nextNodeLocal_start (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).eproof.isSome = true →
    ((AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).start = sp.node.start ∧
        sp.node.eproof.isSome = true) ∨
      (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).start = sp.node.time := by
  have key : ∀ e : Option ViewProof, e.isSome = true →
      ((if sp.node.eproof.isNone = true ∧ e.isSome = true then sp.node.time
          else sp.node.start) = sp.node.start ∧ sp.node.eproof.isSome = true) ∨
      (if sp.node.eproof.isNone = true ∧ e.isSome = true then sp.node.time
          else sp.node.start) = sp.node.time := by
    intro e he
    by_cases h : sp.node.eproof.isNone = true
    · exact .inr (by simp [h, he])
    · refine .inl ⟨by simp [h], ?_⟩
      cases hq : sp.node.eproof <;> simp_all
  unfold AbstractHotStuffView.nextNodeLocal
  dsimp only
  repeat' (first | exact fun h => .inl ⟨rfl, h⟩ | exact key _ | split)

theorem timersKeptLocal_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) (hok : StepOk pcall0 crypto codec st tr qy) :
    tr.base ≠ .global .tick →
    ∀ id node, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id node →
      (viewNode node (frontier st)).eproof.isSome = true →
      (nextState pcall0 crypto codec st tr qy).time ≤ (viewNode node (frontier st)).start +
        AbstractHotStuffView.committingTimer (nextState pcall0 crypto codec st tr qy).delay := by
  intro htick id n' hn' he
  obtain ⟨hs, hy, hF, hR⟩ := htier
  have hclk : ClocksAgree st := hok.1.2.2.2.2.clocks
  obtain ⟨hd, -⟩ := nextState_shape pcall0 crypto codec st tr qy
  have ht := (time_nextState pcall0 crypto codec st tr qy).2
    (not_validTick crypto codec st tr qy htick)
  rw [hd, ht]
  have hTS := hR.2.2
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact hTS id n' hn' he
  | local_ d c l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    cases hx' : joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n (frontier st) with
    | none => simp [viewNode, hx', AbstractHotStuffView.initNode] at he
    | some x' =>
      rw [InvarCtx.viewNode_of_some hx'] at he ⊢
      obtain ⟨x, e, hx, -, hc⟩ :=
        joinNode_cases pcall0 crypto codec st _ id n (frontier st) x' hx'
      have hTx := hTS id n hn
      have hcl := hclk id n hn (frontier st)
      have hsy := hy hs id n hn
      rw [InvarCtx.viewNode_of_some hx] at hTx hcl
      rcases hc with rfl | ⟨sp, trk, hsp, -, rfl⟩
      · exact hTx he
      · rcases nextNodeLocal_start _ crypto _ sp trk he with ⟨h, h2⟩ | h
        · rw [h, hsp]; rw [hsp] at h2; exact hTx h2
        · rw [h, hsp, hcl]
          have h3 := sync_le_timer st.delay
          refine le_trans hsy ?_
          show (viewNode n 0).time + st.delay + 1 ≤ (viewNode n 0).time + _
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left h3 _

theorem timersKeptLocal_holds (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : TimersKeptLocal pcall0 crypto codec :=
  fun st tr qy _ hNF => timersKeptLocal_of pcall0 crypto codec st tr qy hNF.1 hNF.2.1

open LiveInvar LiveStepInvar in
theorem newEntry_justified (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (u : View) (hu : ¬ SomeEnteredAt st u) (id : NodeID) (n' : Node) (p : ViewProof)
    (hn' : HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n')
    (hp : (viewNode n' u).eproof = some p) :
    AbstractChain.EntryJustified (istate codec st) u p := by
  have hI := hP.1
  have he : (viewNode n' u).eproof.isSome = true := by simp [hp]
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact absurd ⟨id, n', hn', he⟩ hu
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    cases qy with
    | none =>
      obtain ⟨-, hQ, -⟩ := hP
      have habs : ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
        intro h
        have := hQ.1
        rw [hb] at this
        simpa using this.mp h
      have hnd : ∀ n, st.nodes[d]? ≠ some (some n) := by
        intro n hn
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hn
        exact habs ⟨hlt, by rw [getElem!_pos st.nodes d hlt, heq]; rfl⟩
      have hb' := Bridge.rTr_base_local_none (M := M) (P := P) crypto codec hb
      have hjn := KeptExtra.joinNodes_absent pcall0 crypto codec st
        (rTr crypto codec tr none) hI.2.2.2.1 hb' hnd
      rw [hjn] at hn'
      exact absurd ⟨id, n', hn', he⟩ hu
    | some q =>
      obtain ⟨-, hQ, hA⟩ := hP
      have hqv : ChildQueryValid pcall0 crypto codec st d
          (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
        have := hQ.2 q rfl
        rw [hb] at this ⊢
        exact this
      have hg : InvarCtx.StepCtxGood pcall0 codec st (rTr crypto codec tr (some q)) := by
        refine InvarCtx.stepCtxGood_of pcall0 crypto codec st _ hqv
          (viewChangeLocalized_of hqv hI.2.2.2.2.params) ?_
        intro dest jctx l' hb'
        rw [Bridge.rTr_base_local crypto codec q hb] at hb'
        cases hb'
        have hpres : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := by
          have := hQ.1
          rw [hb] at this
          simpa using this
        obtain ⟨hd, hsome⟩ := hpres
        rw [getElem!_pos st.nodes d hd] at hsome
        obtain ⟨dn, hdn⟩ := Option.isSome_iff_exists.mp hsome
        have hhon : HonestNode st.nodes d dn := by simp [HonestNode, hd, hdn]
        simp only [aCond, ProofBuilder.ContextStepAt,
          AbstractChain.contextStep, AbstractChain.ContextStep, hb] at hA
        have hN : (ProofBuilder.semiInterpretStateExtra codec
            (refinement pcall0 params crypto).refst
            (refinement pcall0 params crypto).refn st).nodes =
            st.nodes.map (Option.map interpretNode) :=
          istate_nodes codec st
        rw [hN] at hA
        obtain ⟨-, -, -, hS4, hS5, -, -⟩ :=
          hA (interpretNode dn) (KeptCtx.honest_interpret hhon)
        exact ⟨ctx, fun w => ProofStep.context_kctx codec _ q ctx w, hS4, hS5⟩
      have hc := newEntriesChecked_st1 pcall0 crypto codec st _ hg
        hI.2.2.2.2.entry id n' u p hn' hp
      have hlive := hI.2.2.2.1
      exact (checkEntrySecure hqv hlive (viewChecksVoted hqv hlive)).1 u p
        (by simpa [interpretPrivateCall, interpretExtra] using hc)

theorem quiet_not_majorityLeft (codec : Codec.Bytes (View × M)) (st : State P) (W : View)
    (h : Quiet st W) : ¬ AbstractChain.MajorityLeft (istate codec st).nodes W := by
  intro hm
  apply h
  unfold AbstractChain.MajorityLeft Quorum.majority at hm
  rw [istate_nodes] at hm
  simp only [decide_eq_true_eq] at hm
  have hk : 0 < Partition.count (Dafny.Seq.gen (st.nodes.map (Option.map interpretNode)).length
      (fun i => (st.nodes.map (Option.map interpretNode))[i].isSome &&
        ((st.nodes.map (Option.map interpretNode))[i].get!.views W).left)) := by omega
  simp [Partition.count, Dafny.Seq.gen, List.count_pos_iff, List.mem_ofFn] at hk
  unfold AbstractHotStuffView.ExistsSent AbstractHotStuffView.nodesSent
  simp [Partition.count, Dafny.Seq.gen, List.count_pos_iff, List.mem_ofFn, viewNodes]
  obtain ⟨i, h1, h2⟩ := hk
  refine ⟨⟨i.1, by simpa using i.2⟩, h1, ?_⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h1
  simp only [hn, Option.map_some, Option.get!_some] at h2 ⊢
  simp [interpretNode, interpretViewNode, viewNode] at h2 ⊢
  exact h2

def NoNewCommitEntry (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    ∀ id n' p, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' →
      (viewNode n' (frontier st + 1)).eproof = some p →
      ¬ SomeEnteredAt st (frontier st + 1) → ¬ AbstractChain.CommitEntry p (frontier st)

theorem frontierStays_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hv : ∀ st : State P, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st)
    (st : State P) (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) (hok : StepOk pcall0 crypto codec st tr qy)
    (hCE : ∀ id n' p, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' →
      (viewNode n' (frontier st + 1)).eproof = some p →
      ¬ SomeEnteredAt st (frontier st + 1) → ¬ AbstractChain.CommitEntry p (frontier st)) :
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st := by
  obtain ⟨hs, hy, hF, hR⟩ := htier
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hok
  have hI' := StaticLawsThms.invarKept_of_view pcall0 params crypto codec st tr qy hP
  obtain ⟨hF', hle, hle1⟩ := LiveStepInvar.frontier_step pcall0 params crypto codec st tr qy hP
    (hv st hP.1) hF hI'.2.2.2.2.entriesBounded
  by_contra hne
  have heq : frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 :=
    Nat.le_antisymm hle1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hne)))
  obtain ⟨id, n', hn', he⟩ := frontier_spec _ hF'
  rw [heq] at he
  have hu : ¬ SomeEnteredAt st (frontier st + 1) := fun h => by
    exact Nat.not_succ_le_self _ (frontier_greatest st hF _ h)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp he
  have hj := newEntry_justified pcall0 params crypto codec st tr qy hP _ hu id n' p hn' hp
  unfold AbstractChain.EntryJustified at hj
  split at hj
  · exact Nat.succ_ne_zero _ hj
  · rename_i c hdec
    exact hCE id n' p hn' hp hu ⟨c, hdec, by rw [hj.2.1]; exact Nat.add_sub_cancel _ _⟩
  · exact quiet_not_majorityLeft codec st _ hR.2.1 (by simpa using hj.2)
  · exact hj

theorem frontierStays_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hv : ∀ st : State P, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st)
    (hCE : NoNewCommitEntry pcall0 crypto codec) :
    FrontierStays pcall0 crypto codec := fun st tr qy w hNF =>
  frontierStays_of pcall0 params crypto codec hv st tr qy hNF.1 hNF.2.1 (hCE st tr qy w hNF)

def PendingUncommitted (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st → Pending st (frontier st) →
    (istate codec st).extra.committed (frontier st) = false

theorem pendingFrontierKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hv : ∀ st : State P, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st)
    (hPU : PendingUncommitted pcall0 codec) :
    PendingFrontierKept pcall0 params crypto codec := by
  intro st tr qy hP hs hy hF hPd
  have hI' := StaticLawsThms.invarKept_of_view pcall0 params crypto codec st tr qy hP
  obtain ⟨hF', hle, hle1⟩ := LiveStepInvar.frontier_step pcall0 params crypto codec st tr qy hP
    (hv st hP.1) hF hI'.2.2.2.2.entriesBounded
  refine ⟨hF', ?_⟩
  by_contra hne
  have heq : frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 :=
    Nat.le_antisymm hle1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hne)))
  obtain ⟨id, n', hn', he⟩ := frontier_spec _ hF'
  rw [heq] at he
  have hu : ¬ SomeEnteredAt st (frontier st + 1) := fun h => by
    exact Nat.not_succ_le_self _ (frontier_greatest st hF _ h)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp he
  have hj := newEntry_justified pcall0 params crypto codec st tr qy hP _ hu id n' p hn' hp
  unfold AbstractChain.EntryJustified at hj
  split at hj
  · exact Nat.succ_ne_zero _ hj
  · have h3 := hj.2.2
    rw [Nat.add_sub_cancel] at h3
    rw [hPU st hP.1 hPd] at h3
    exact Bool.false_ne_true h3
  · exact quiet_not_majorityLeft codec st _ hPd.2.2.2.2.2 (by simpa using hj.2)
  · exact hj

def PendingRUncommitted (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st → PendingR st (frontier st) →
    (istate codec st).extra.committed (frontier st) = false

theorem pendingRFrontierKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hv : ∀ st : State P, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st)
    (hPU : PendingRUncommitted pcall0 codec) :
    PendingRFrontierKept pcall0 params crypto codec := by
  intro st tr qy hP hs hy hF hPd
  have hI' := StaticLawsThms.invarKept_of_view pcall0 params crypto codec st tr qy hP
  obtain ⟨hF', hle, hle1⟩ := LiveStepInvar.frontier_step pcall0 params crypto codec st tr qy hP
    (hv st hP.1) hF hI'.2.2.2.2.entriesBounded
  refine ⟨hF', ?_⟩
  by_contra hne
  have heq : frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 :=
    Nat.le_antisymm hle1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hne)))
  obtain ⟨id, n', hn', he⟩ := frontier_spec _ hF'
  rw [heq] at he
  have hu : ¬ SomeEnteredAt st (frontier st + 1) := fun h => by
    exact Nat.not_succ_le_self _ (frontier_greatest st hF _ h)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp he
  have hj := newEntry_justified pcall0 params crypto codec st tr qy hP _ hu id n' p hn' hp
  unfold AbstractChain.EntryJustified at hj
  split at hj
  · exact Nat.succ_ne_zero _ hj
  · have h3 := hj.2.2
    rw [Nat.add_sub_cancel] at h3
    rw [hPU st hP.1 hPd] at h3
    exact Bool.false_ne_true h3
  · exact quiet_not_majorityLeft codec st _ hPd.2 (by simpa using hj.2)
  · exact hj

end LiveOpenB

end ChainRestriction
