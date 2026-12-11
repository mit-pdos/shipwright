import Lib4H.Chain.LiveInvar
import Lib4H.Chain.LiveLink
import Lib4H.Chain.KeptCtx

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveStepInvar

open LiveInvar

variable {P : Type}

def EntryBackedStep (st st' : State P) : Prop :=
  ∀ id n' u, HonestNode st'.nodes id n' → (viewNode n' u).eproof.isSome = true →
    SomeEnteredAt st u ∨ u = 0 ∨ SomeEnteredAt st (u - 1)

theorem frontier_step_of (st st' : State P) (hF : FrontierBounded st)
    (hF' : FrontierBounded st') (hb : EntryBackedStep st st') :
    frontier st' ≤ frontier st + 1 := by
  obtain ⟨id, n, hn, he⟩ := frontier_spec st' hF'
  rcases hb id n _ hn he with h | h | h
  · exact Nat.le_succ_of_le (frontier_greatest st hF _ h)
  · rw [h]; exact Nat.zero_le _
  · exact Nat.sub_le_iff_le_add.mp (frontier_greatest st hF _ h)

section Join

variable {M Nonce : Type}

theorem honest_pre (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (id : NodeID) (n' : Node)
    (h : HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n') :
    ∃ n, HonestNode st.nodes id n := by
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at h
    exact ⟨n', h⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at h
    obtain ⟨n, hn, -⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' h
    exact ⟨n, hn⟩

theorem nodes_length (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    (nextState pcall0 crypto codec st tr qy).nodes.length = st.nodes.length := by
  cases hb : tr.base with
  | global g => rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb, joinNodes_length]

theorem lack_mono (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hF : FrontierBounded st)
    (hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st)) :
    lack (nextState pcall0 crypto codec st tr qy) (frontier st) ≤
      lack st (frontier st) := by
  unfold lack
  rw [nodes_length pcall0 crypto codec st tr qy]
  apply List.countP_mono_left
  intro id _ h
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨n', hn', -⟩ := h
  obtain ⟨n, hn⟩ := honest_pre pcall0 crypto codec st tr qy id n' hn'
  exact lacks_frontier st hF hgap id n hn

open InvarCtx in
theorem newEntriesChecked_st1 (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hg : StepCtxGood pcall0 codec st tr)
    (h : RefContext.EntryChecked pcall0 codec st)
    (id : NodeID) (n' : Node) (w : View) (q : ViewProof)
    (hn' : HonestNode (joinNodes pcall0 crypto codec st tr) id n')
    (hq : (viewNode n' w).eproof = some q) :
    privateCheckEntry pcall0 codec (interpretPrivate st) w q = true := by
  obtain ⟨n, hn, rfl⟩ :=
    joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  cases hx' : joinNode pcall0 crypto codec st tr id n w with
  | none => simp [viewNode, hx', AbstractHotStuffView.initNode] at hq
  | some x' =>
    rw [viewNode_of_some hx'] at hq
    obtain ⟨x, hx, hc⟩ := joinNode_good pcall0 crypto codec st tr hg id n hn w x' hx'
    have hold : ∀ q, x.eproof = some q →
        privateCheckEntry pcall0 codec (interpretPrivate st) w q = true := by
      intro q hq
      have := h id n w hn (by simp [viewNode_of_some hx, hq])
      rwa [viewNode_of_some hx, hq, Option.get!_some] at this
    rcases hc with rfl | ⟨sp, trk, hsp, rfl, hgood⟩
    · exact hold q hq
    · rcases nextNodeLocal_eproof_new _ crypto _ sp trk q hq with
        h1 | ⟨d, c, l, hb, hcase⟩
      · exact hold q (hsp ▸ h1)
      · have hcg := hgood d c l hb
        rcases hcase with h2 | ⟨v, pay, oc, hi, hpe⟩ | ⟨p, hu, hpe⟩ | h2
        · exact hcg.wake q h2
        · obtain ⟨-, rq, -, hok, -⟩ := hcg.propose v pay oc hi
          exact entry_of_proposalOk hok hpe
        · obtain ⟨rq, hok⟩ := hcg.unsealOk p hu
          exact entry_of_proposalOk hok hpe
        · exact hcg.entry q h2

def VotesEntered (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ u, (AbstractChain.MajorityLeft (istate codec st).nodes u ∨
      (istate codec st).extra.committed u = true) → SomeEnteredAt st u

theorem backed_of_justified (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesEntered codec st) (u : View) (p : ViewProof)
    (hj : AbstractChain.EntryJustified (istate codec st) u p) :
    u = 0 ∨ SomeEnteredAt st (u - 1) := by
  unfold AbstractChain.EntryJustified at hj
  split at hj
  · exact Or.inl hj
  · exact Or.inr (hv _ (Or.inr hj.2.2))
  · exact Or.inr (hv _ (Or.inl hj.2))
  · exact hj.elim

theorem entryBacked_nextState (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hv : VotesEntered codec st) :
    EntryBackedStep st (nextState pcall0 crypto codec st tr qy) := by
  intro id n' u hn' he
  have hI := hP.1
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact Or.inl ⟨id, n', hn', he⟩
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
      exact Or.inl ⟨id, n', hn', he⟩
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
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp he
      have hc := newEntriesChecked_st1 pcall0 crypto codec st _ hg
        hI.2.2.2.2.entry id n' u p hn' hp
      have hlive := hI.2.2.2.1
      have hsec := (checkEntrySecure hqv hlive (viewChecksVoted hqv hlive)).1 u p
        (by simpa [interpretPrivateCall, interpretExtra] using hc)
      exact Or.inr (backed_of_justified codec st hv u p hsec)

theorem frontier_step (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hv : VotesEntered codec st) (hF : FrontierBounded st)
    (hb' : EntriesBounded (nextState pcall0 crypto codec st tr qy)) :
    FrontierBounded (nextState pcall0 crypto codec st tr qy) ∧
      frontier st ≤ frontier (nextState pcall0 crypto codec st tr qy) ∧
      frontier (nextState pcall0 crypto codec st tr qy) ≤ frontier st + 1 := by
  obtain ⟨hF', hle⟩ :=
    frontier_mono_nextState pcall0 crypto codec st tr qy hP.1.2.2.2.1 hF hb'
  exact ⟨hF', hle, frontier_step_of st _ hF hF'
    (entryBacked_nextState pcall0 params crypto codec st tr qy hP hv)⟩

def FreshPrimed (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q, RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    st.stable = true → ∀ w, ¬ SomeEnteredAt st w →
    SomeEnteredAt (nextState pcall0 crypto codec st tr q) w →
    (∃ ex, (nextState pcall0 crypto codec st tr q).extra w = some ex ∧
      ex.vstable = true ∧ ex.cstable = true) ∧
    ¬ AbstractHotStuffView.MajoritySent
      (viewNodes (nextState pcall0 crypto codec st tr q).nodes w) ∧
    Quiet (nextState pcall0 crypto codec st tr q) w

def PrimedKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q, RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    st.stable = true → SyncOk st → FrontierBounded st →
    AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr q) →
    frontier (nextState pcall0 crypto codec st tr q) = frontier st →
    Primed st (frontier st) →
    Primed (nextState pcall0 crypto codec st tr q) (frontier st)

end Join

end LiveStepInvar

end ChainRestriction
