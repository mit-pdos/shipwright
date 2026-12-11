import Lib4H.HSViewChangeVote.RelayNext

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

theorem entryCount_mono
    (a b : List (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (hl : b.length = a.length)
    (hm : ∀ i, i < a.length →
      (a[i]!.isSome = true ∧ a[i]!.get!.vproof.isSome = true) →
      (b[i]!.isSome = true ∧ b[i]!.get!.vproof.isSome = true)) :
    entryCount b ≤ entryCount a ∧
    (∀ j, j < a.length → ¬ (a[j]!.isSome = true ∧ a[j]!.get!.vproof.isSome = true) →
      (b[j]!.isSome = true ∧ b[j]!.get!.vproof.isSome = true) →
      entryCount b < entryCount a) := by
  have hsub : (Finset.range b.length).filter (fun i =>
        ¬ (b[i]!.isSome = true ∧ b[i]!.get!.vproof.isSome = true)) ⊆
      (Finset.range a.length).filter (fun i =>
        ¬ (a[i]!.isSome = true ∧ a[i]!.get!.vproof.isSome = true)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    rw [hl] at hi
    exact ⟨hi.1, fun h => hi.2 (hm i hi.1 h)⟩
  refine ⟨Finset.card_le_card hsub, fun j hj hna hb => Finset.card_lt_card ?_⟩
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨j, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, hna⟩
  · simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro _ h
    exact h hb.1 hb.2

theorem relay_deliver_fair {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (h1 : Codec.Invertible codec) (st : HSViewChangeNetwork.State)
    (hI : Invar crypto codec cparams st) (tdest : NodeID)
    (dest : NodeID) (ctx : HSViewChangeVoteAPI.Context) (created src : Nat)
    (msg : EnumeratedNetwork.Message) (presigs : List (EnumeratedNetwork.Message × Nonce))
    (e2 : EnumeratedNetwork.MessageEvent) (he2 : e2 ∈ pendingEntries codec st tdest)
    (hd : dest = e2.dest) (hs : src = e2.src) (hm : msg = e2.msg)
    (hcs : AbstractHSViewChangeVote.ContextStep
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      ({ base := NetworkAbstraction.filterTransition st
            (.local_ dest ctx (.message created src msg presigs)),
         abs := interpretTransition crypto addr codec cparams st
            (.local_ dest ctx (.message created src msg presigs)) } :
        AbstractHSViewChangeVote.Transition Private Nonce)) :
    AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto codec (.relayF tdest)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      { base := NetworkAbstraction.filterTransition st
            (.local_ dest ctx (.message created src msg presigs)),
        abs := interpretTransition crypto addr codec cparams st
            (.local_ dest ctx (.message created src msg presigs)) } := by
  subst hd hs hm
  have hf : NetworkAbstraction.filterTransition st
      (.local_ e2.dest ctx (.message created e2.src e2.msg presigs) :
        HSViewChangeNetwork.Transition Nonce) =
      .local_ e2.dest ctx (.message created e2.src e2.msg presigs) := by
    simp [NetworkAbstraction.filterTransition]
  have hctx := (AbstractHSViewChangeVote.contextStep_old _ _).1 hcs
  simp only [hf] at hctx
  obtain ⟨hin, hdst, hsl, hsp, p, hp⟩ := Finset.mem_filter.1 he2
  simp only [AbstractHSViewChangeVote.Fair, AbstractHSViewChangeVote.FairHelper,
    AbstractHSViewChangeVote.RelayFair, hf, EnumeratedNetwork.transitionEvent]
  rintro ⟨⟨n, hn, hnv⟩, -, -, -⟩
  refine ⟨hdst, fun node hnode => ?_⟩
  have hnode' : (ProofBuilder.interpretNodes interpretNode codec cparams st)[e2.dest]? =
      some (some node) := hnode
  have hn' : (ProofBuilder.interpretNodes interpretNode codec cparams st)[tdest]? =
      some (some n) := hn
  rw [← hdst] at hn'
  obtain ⟨c, hc, hcv⟩ := interp_vproof codec cparams st _ node hnode'
  obtain ⟨c', hc', hcv'⟩ := interp_vproof codec cparams st _ n hn'
  rw [hc] at hc'
  simp only [Option.some.injEq] at hc'
  subst hc'
  have hnv' : node.vproof.isNone := by
    rw [hcv, ← hcv']; simpa using hnv
  have hlen : e2.dest < (ProofBuilder.interpretNodes interpretNode codec cparams st).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hnode'
    simp at hnode'
  have hsm : (ProofBuilder.interpretNodes interpretNode codec cparams st)[e2.dest]! =
      some node := by
    rw [getElem!_pos (ProofBuilder.interpretNodes interpretNode codec cparams st) e2.dest hlen]
    rw [List.getElem?_eq_getElem hlen] at hnode'
    exact Option.some.inj hnode'
  have hvc := hctx ⟨hlen, by
    show (ProofBuilder.interpretNodes interpretNode codec cparams st)[e2.dest]!.isSome = true
    rw [hsm]; rfl⟩
  obtain ⟨s, hsrc⟩ := (honest_interp codec cparams st e2.src).2 ⟨hsl, hsp⟩
  obtain ⟨c2, hc2, hcv2⟩ := interp_vproof codec cparams st _ s hsrc
  have hsv : s.vproof = st.nodes[e2.src]!.get!.vproof := by
    rw [hcv2, getElem!_pos st.nodes _ hsl]
    rw [List.getElem?_eq_getElem hsl] at hc2
    simp only [Option.some.injEq] at hc2
    rw [hc2]; rfl
  exact acceptEntry_of_pending crypto h1 (hI.2.2.1 e2) hin ⟨hsl, hsp⟩ hp hvc hsrc hsv
    hnv' _

theorem relay_task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters)) (tdest : NodeID)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (hI : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (hcs : AbstractHSViewChangeVote.ContextStep
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      ({ base := NetworkAbstraction.filterTransition st tr,
         abs := interpretTransition crypto addr codec cparams st tr } :
        AbstractHSViewChangeVote.Transition Private Nonce)) :
    AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto codec (.relayF tdest)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr } ∨
    (((relayMeasure codec (EnumeratedNetwork.nextState crypto addr
          (HSViewChangeVoteImplementation.program.handle codec) st tr) tdest).1.1 <
        (relayMeasure codec st tdest).1.1 ∨
      ((relayMeasure codec (EnumeratedNetwork.nextState crypto addr
          (HSViewChangeVoteImplementation.program.handle codec) st tr) tdest).1.1 =
        (relayMeasure codec st tdest).1.1 ∧
       (relayMeasure codec (EnumeratedNetwork.nextState crypto addr
          (HSViewChangeVoteImplementation.program.handle codec) st tr) tdest).1.2 <
        (relayMeasure codec st tdest).1.2)) ∨
     (¬ SimpleNetwork.Fair (relayMeasure codec st tdest).2 st tr ∧
      (relayMeasure codec st tdest).1 = (relayMeasure codec (EnumeratedNetwork.nextState
          crypto addr (HSViewChangeVoteImplementation.program.handle codec) st tr)
          tdest).1 ∧
      (relayMeasure codec st tdest).2 = (relayMeasure codec (EnumeratedNetwork.nextState
          crypto addr (HSViewChangeVoteImplementation.program.handle codec) st tr)
          tdest).2)) := by
  by_cases hF : AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto codec
      (.relayF tdest)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hF
  right
  have hF' := hF
  simp only [AbstractHSViewChangeVote.Fair, AbstractHSViewChangeVote.FairHelper,
    AbstractHSViewChangeVote.RelayFair] at hF'
  obtain ⟨⟨⟨n, hn, hnv⟩, hent, -, -⟩, -⟩ := Classical.not_imp.1 hF'
  have hn' : (ProofBuilder.interpretNodes interpretNode codec cparams st)[tdest]? =
      some (some n) := hn
  have hd := (honest_interp codec cparams st tdest).1 ⟨n, hn'⟩
  obtain ⟨c, hc, hcv⟩ := interp_vproof codec cparams st _ n hn'
  have hcvn : st.nodes[tdest]!.get!.vproof.isNone = true := by
    rw [getElem!_pos st.nodes _ hd.1]
    rw [List.getElem?_eq_getElem hd.1] at hc
    simp only [Option.some.injEq] at hc
    rw [hc, Option.get!_some, ← hcv]; simpa using hnv
  have hne : (pendingEntries codec st tdest).Nonempty :=
    (interpretEntryreach_isSome hd).1 hent
  have hfs : (firstPendingEntry codec st tdest).isSome = true := by
    simp [firstPendingEntry, hne]
  have hemem : (firstPendingEntry codec st tdest).get! ∈ pendingEntries codec st tdest := by
    simp only [firstPendingEntry, dif_pos hne, Option.get!_some]
    exact hne.choose_spec
  have hm : relayMeasure codec st tdest = ((1, entryCount st.nodes),
      EnumeratedNetwork.Task.messageF (firstPendingEntry codec st tdest).get!) := by
    rw [relayMeasure, if_pos ⟨hd.1, hd.2, hcvn, hfs⟩]
  have key : ∀ e2 ∈ pendingEntries codec st tdest,
      e2 ∈ (EnumeratedNetwork.schedHandle st.sched tr).pendingm := by
    intro e2 he2
    by_contra hout
    obtain ⟨ctx, presigs, htr, -⟩ :=
      schedHandle_removes st.sched tr e2 (Finset.mem_filter.1 he2).1 hout
    subst htr
    exact hF (relay_deliver_fair crypto codec cparams h1 st hI tdest _ ctx _ _ _ presigs
      e2 he2 rfl rfl rfl hcs)
  have hnf : ¬ SimpleNetwork.Fair (relayMeasure codec st tdest).2 st tr := by
    rw [hm]
    intro hf
    simp only [SimpleNetwork.Fair] at hf
    have hf' := hf (Finset.mem_filter.1 hemem).1
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact hf'
    rcases l with _ | _ | ⟨created, lsrc, lmsg, presigs⟩
    · exact hf'
    · exact hf'
    obtain ⟨e1, -, e3, e4, -⟩ := hf'
    exact hF (relay_deliver_fair crypto codec cparams h1 st hI tdest _ ctx _ _ _ presigs
      _ hemem e1 e3 e4 hcs)
  have hlen : (EnumeratedNetwork.nextState crypto addr
      (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes.length =
      st.nodes.length :=
    (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1
  have hmono := entryCount_mono st.nodes (EnumeratedNetwork.nextState crypto addr
      (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes hlen
    (fun i hi h => by
      have := nextNode_monotone crypto (addr := addr) codec st tr i hi h.1
      exact ⟨this.2.1, this.2.2.2.2.1 h.2⟩)
  have hPP : entryCount (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
        entryCount st.nodes →
      pendingEntries codec (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr) tdest =
      pendingEntries codec st tdest := by
    intro hk
    rcases tr with g | ⟨dest, ctx, l⟩
    · have hglob : (EnumeratedNetwork.nextState crypto addr
            (HSViewChangeVoteImplementation.program.handle codec) st (.global g)).nodes =
            st.nodes ∧
          (EnumeratedNetwork.nextState crypto addr
            (HSViewChangeVoteImplementation.program.handle codec) st
              (.global g)).sched.pendingm = st.sched.pendingm := by
        by_cases hok : EnumeratedNetwork.TransitionOk st
            (EnumeratedNetwork.Transition.global g :
              HSViewChangeNetwork.Transition Nonce) <;>
          cases g <;>
          simp [EnumeratedNetwork.nextState, hok]
      simp only [pendingEntries, hglob.1, hglob.2]
    by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
    · have hn0 : HonestNode st.nodes dest (st.nodes[dest]!.get hok.2.1) := by
        show st.nodes[dest]? = _
        rw [List.getElem?_eq_getElem hok.1]
        simp [getElem!_pos st.nodes dest hok.1]
      refine Eq.trans (pendingEntries_local crypto addr codec h1 st dest ctx l hok
        (hD dest _ hn0).1.symm tdest) ?_
      rw [if_neg ?_]
      · ext e2
        simp only [Finset.union_empty, Finset.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, key e2 h⟩⟩
      rintro ⟨-, hnone, hsome, -⟩
      have hns := nextState_local_eq crypto (addr := addr)
        (HSViewChangeVoteImplementation.program.handle codec) st dest ctx l hok
      have hg : ∀ (o : Option (HSViewChangeVoteImplementation.Node LazySignature))
          (hs : o.isSome = true), o.get hs = o.get! := by
        intro o hs
        cases o
        · simp at hs
        · rfl
      have hlt := hmono.2 dest hok.1 (by
        rintro ⟨-, hv⟩
        rw [hg, Option.isNone_iff_eq_none] at hnone
        rw [hnone] at hv
        exact absurd hv (by simp)) (by
        rw [hns]
        dsimp only
        rw [List.getElem!_set_self _ _ _ hok.1]
        exact ⟨rfl, hsome⟩)
      omega
    · have hst : EnumeratedNetwork.nextState crypto addr
          (HSViewChangeVoteImplementation.program.handle codec) st (.local_ dest ctx l) =
          { st with sched := (EnumeratedNetwork.schedHandle st.sched
            (.local_ dest ctx l)) } := by
        rcases l with _ | t | ⟨c, src, m, ps⟩ <;>
          simp [EnumeratedNetwork.nextState, hok, EnumeratedNetwork.schedHandle]
      rw [hst]
      ext e2
      simp only [pendingEntries, Finset.mem_filter]
      constructor
      · rintro ⟨h, rest⟩
        exact ⟨schedHandle_sub _ _ h, rest⟩
      · rintro ⟨h, rest⟩
        exact ⟨key e2 (Finset.mem_filter.2 ⟨h, rest⟩), rest⟩
  rw [hm]
  by_cases hc : tdest < (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes.length ∧
      (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes[tdest]!.isSome =
        true ∧
      (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[tdest]!.get!.vproof.isNone = true ∧
      (firstPendingEntry codec (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr) tdest).isSome = true
  · rw [relayMeasure, if_pos hc]
    rcases Nat.lt_or_ge (entryCount (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes)
        (entryCount st.nodes) with hlt | hge
    · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
    · have hk := le_antisymm hmono.1 hge
      have hfe : firstPendingEntry codec (EnumeratedNetwork.nextState crypto addr
          (HSViewChangeVoteImplementation.program.handle codec) st tr) tdest =
          firstPendingEntry codec st tdest := by
        simp only [firstPendingEntry, hPP hk]
      rw [hm] at hnf
      exact Or.inr ⟨hnf, by rw [hk], by rw [hfe]⟩
  · rw [relayMeasure, if_neg hc]
    exact Or.inl (Or.inl (by simp))

end HSViewChangeRemoveNetwork
