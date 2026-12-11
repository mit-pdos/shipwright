import Lib4H.Chain.ChecksVotedStep
import Lib4H.Chain.RefExtraFull
import Lib4H.Chain.RefProof

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
namespace ChainRestriction
namespace SendStable

theorem seqMatch_honest {T : Type} (ns : List (Option T))
    (sends : List (Option ViewValue)) (hl : sends.length = ns.length)
    (hf : ∀ i (hi : i < sends.length), (sends[i]).isSome = true →
      ∃ n, ns[i]? = some (some n))
    (x : Option ViewValue) (hx : x.isSome = true) :
    ∀ k (hk : k < (SpecLibrary.seqMatch sends x).length),
      (SpecLibrary.seqMatch sends x)[k] = true →
      (EnumeratedNetwork.honestNodes ns)[k]'(by
        simp [SpecLibrary.seqMatch, Dafny.Seq.gen, EnumeratedNetwork.honestNodes] at hk ⊢
        omega) = true := by
  intro k hk h
  have hk' : k < sends.length := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hk
  have hsk : sends[k] = x := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using h
  obtain ⟨n, hn⟩ := hf k hk' (by rw [hsk]; exact hx)
  have hkn : k < ns.length := by omega
  rw [List.getElem?_eq_getElem hkn] at hn
  simp [EnumeratedNetwork.honestNodes, Option.some.inj hn]

theorem majority_value_stable {T T' : Type} (ns : List (Option T))
    (ns' : List (Option T')) (sends sends' : List (Option ViewValue))
    (f : T → Option ViewValue) (f' : T' → Option ViewValue)
    (hl : sends.length = ns.length) (hl' : sends'.length = sends.length)
    (hl2 : sends'.length = ns'.length)
    (hhon : Partition.count (EnumeratedNetwork.honestNodes ns') =
      Partition.count (EnumeratedNetwork.honestNodes ns))
    (hkeep : ∀ i (hi : i < sends.length) (hi' : i < sends'.length),
      (sends[i]).isSome = true → sends'[i] = sends[i])
    (hf : ∀ i (hi : i < sends.length) n, ns[i]? = some (some n) →
      (sends[i]).isSome = true → f n = sends[i])
    (hf' : ∀ i (hi : i < sends'.length), (sends'[i]).isSome = true →
      ∃ n, ns'[i]? = some (some n) ∧ f' n = sends'[i])
    (val : ViewValue)
    (h : ifHonest ns (SeqUtil.find (SpecLibrary.honestMajorities
      (Partition.count (EnumeratedNetwork.honestNodes ns)) sends)) f
        none = some val) :
    ifHonest ns' (SeqUtil.find (SpecLibrary.honestMajorities
      (Partition.count (EnumeratedNetwork.honestNodes ns')) sends')) f'
        none = some val := by
  obtain ⟨i, hi, hs, hmaj, n, hn, hfn⟩ := honestMajority_found ns sends hl f val h
  have hsv : sends[i] = some val := by rw [← hf i hi n hn hs]; exact hfn
  have hi' : i < sends'.length := by omega
  have hsi := hkeep i hi hi' hs
  have hm' : Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes ns'))
      (Partition.count (SpecLibrary.seqMatch sends' sends'[i])) = true := by
    rw [hhon, hsi]
    apply Quorum.majority_monotonic _ _ _ _ hmaj
    apply Partition.less_eq
    rw [Partition.sub_iff]
    refine ⟨by simp [SpecLibrary.seqMatch, Dafny.Seq.gen, hl'], ?_⟩
    intro j h1 h2 hj
    have hj1 : j < sends.length := by
      simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using h1
    have hj2 : j < sends'.length := by omega
    have hjv : sends[j] = sends[i] := by
      simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hj
    have hjs : (sends[j]).isSome = true := by rw [hjv]; exact hs
    have := hkeep j hj1 hj2 hjs
    simp [SpecLibrary.seqMatch, Dafny.Seq.gen, this, hjv]
  have hsome := RefExtraFull.majority_isSome_stable ns ns' sends sends' f f' hl hl'
    hhon hkeep
    (fun i hi hs => by
      obtain ⟨n, hn, hfn⟩ := hf' i hi hs
      exact ⟨n, hn, by rw [hfn]; exact hs⟩)
    (by rw [h]; rfl)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨j, hj, hsj, hmajj, n', hn', hfn'⟩ :=
    honestMajority_found ns' sends' hl2 f' b hb
  obtain ⟨m, hm, hfm⟩ := hf' j hj hsj
  rw [hm] at hn'
  have hmn : m = n' := by simpa using hn'
  subst hmn
  have hsjb : sends'[j] = some b := by rw [← hfm]; exact hfn'
  have hf'' : ∀ i (hi : i < sends'.length), (sends'[i]).isSome = true →
      ∃ n, ns'[i]? = some (some n) := fun i hi hs => by
    obtain ⟨n, hn, -⟩ := hf' i hi hs; exact ⟨n, hn⟩
  have hsi' : (sends'[i]).isSome = true := by rw [hsi]; exact hs
  obtain ⟨k, hka, hkb, hk1, hk2⟩ := exists_both_of_count
    (h := EnumeratedNetwork.honestNodes ns')
    (a := SpecLibrary.seqMatch sends' sends'[i])
    (b := SpecLibrary.seqMatch sends' sends'[j])
    (by simp [SpecLibrary.seqMatch, Dafny.Seq.gen, EnumeratedNetwork.honestNodes, hl2])
    (by simp [SpecLibrary.seqMatch, Dafny.Seq.gen, EnumeratedNetwork.honestNodes, hl2])
    (seqMatch_honest ns' sends' hl2 hf'' _ hsi')
    (seqMatch_honest ns' sends' hl2 hf'' _ hsj)
    (majority_add hm' hmajj)
  have hk : k < sends'.length := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hka
  have e1 : sends'[k] = sends'[i] := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hk1
  have e2 : sends'[k] = sends'[j] := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hk2
  have hbv : b = val := by
    have := e2.symm.trans e1
    rw [hsjb, hsi, hsv] at this
    simpa using this
  rw [hb, hbv]

open RefExtraFull in
theorem precommit_value_stable (nodes nodes' : List (Option Node)) (u : View)
    (hlen : nodes'.length = nodes.length)
    (hhon : EnumeratedNetwork.honestNodes nodes' =
      EnumeratedNetwork.honestNodes nodes)
    (hkeep : ∀ i (hi : i < nodes.length) (n : Node), nodes[i] = some n →
      (viewNode n u).pcert.isSome = true →
      ∃ n', nodes'[i]'(by omega) = some n' ∧
        (viewNode n' u).pcert = (viewNode n u).pcert ∧
        (viewNode n' u).pcommit = (viewNode n u).pcommit)
    (v : ViewValue)
    (h : AbstractHotStuffView.computePrecommitSend (viewNodes nodes u) = some v) :
    AbstractHotStuffView.computePrecommitSend (viewNodes nodes' u) = some v := by
  unfold AbstractHotStuffView.computePrecommitSend at h ⊢
  have hl1 : (AbstractHotStuffView.nodesPrecommitSends (viewNodes nodes u)).length
      = nodes.length := by
    simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes]
  have hl2 : (AbstractHotStuffView.nodesPrecommitSends (viewNodes nodes' u)).length
      = nodes'.length := by
    simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes]
  refine majority_value_stable (viewNodes nodes u) (viewNodes nodes' u) _ _ _ _
    (by rw [hl1]; simp [viewNodes]) (by rw [hl1, hl2, hlen])
    (by rw [hl2]; simp [viewNodes])
    (by rw [honestNodes_viewNodes, honestNodes_viewNodes, hhon]) ?_ ?_ ?_ v h
  · intro i hi hi' hs
    have hin : i < nodes.length := by omega
    rw [precommitSends_getElem] at hs ⊢
    rw [precommitSends_getElem]
    split at hs
    · rename_i n hn
      have hc : (viewNode n u).pcert.isSome = true ∧
          (viewNode n u).pcommit = true := by
        by_contra hc; rw [if_neg hc] at hs; cases hs
      obtain ⟨n', hn', hp, hc'⟩ := hkeep i hin n hn hc.1
      split
      · rename_i m hm
        rw [hm] at hn'
        cases hn'
        rw [if_pos hc, if_pos (by rw [hp, hc']; exact hc), hp]
      · rename_i hm
        rw [hm] at hn'; cases hn'
    · cases hs
  · intro i hi n hn hs
    have hin : i < nodes.length := by rw [hl1] at hi; exact hi
    rw [precommitSends_getElem] at hs ⊢
    split at hs
    · rename_i m hm
      have hc : (viewNode m u).pcert.isSome = true ∧
          (viewNode m u).pcommit = true := by
        by_contra hc; rw [if_neg hc] at hs; cases hs
      have hnm : n = viewNode m u := by
        simp [viewNodes, List.getElem?_eq_getElem hin, hm, viewNode] at hn
        rw [← hn]; rfl
      subst hnm
      rw [if_pos hc]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc.1
      simp [hc.2, hx]
    · cases hs
  · intro i hi hs
    rw [precommitSends_getElem] at hs ⊢
    split at hs
    · rename_i m hm
      have hc : (viewNode m u).pcert.isSome = true ∧
          (viewNode m u).pcommit = true := by
        by_contra hc; rw [if_neg hc] at hs; cases hs
      refine ⟨viewNode m u, ?_, ?_⟩
      · have hi2 : i < nodes'.length := by
          simpa [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen,
            viewNodes] using hi
        simp [viewNodes, List.getElem?_eq_getElem hi2, hm, viewNode]
      · rw [if_pos hc]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc.1
        simp [hc.2, hx]
    · cases hs

open RefExtraFull in
theorem commit_value_stable (nodes nodes' : List (Option Node)) (u : View)
    (hlen : nodes'.length = nodes.length)
    (hhon : EnumeratedNetwork.honestNodes nodes' =
      EnumeratedNetwork.honestNodes nodes)
    (hkeep : ∀ i (hi : i < nodes.length) (n : Node), nodes[i] = some n →
      (viewNode n u).lock.isSome = true →
      ∃ n', nodes'[i]'(by omega) = some n' ∧
        (viewNode n' u).lock = (viewNode n u).lock ∧
        (viewNode n' u).cvote = (viewNode n u).cvote)
    (v : ViewValue)
    (h : AbstractHotStuffView.computeCommitSend (viewNodes nodes u) = some v) :
    AbstractHotStuffView.computeCommitSend (viewNodes nodes' u) = some v := by
  unfold AbstractHotStuffView.computeCommitSend at h ⊢
  have hl1 : (AbstractHotStuffView.nodesCommitSends (viewNodes nodes u)).length
      = nodes.length := by
    simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes]
  have hl2 : (AbstractHotStuffView.nodesCommitSends (viewNodes nodes' u)).length
      = nodes'.length := by
    simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes]
  refine majority_value_stable (viewNodes nodes u) (viewNodes nodes' u) _ _ _ _
    (by rw [hl1]; simp [viewNodes]) (by rw [hl1, hl2, hlen])
    (by rw [hl2]; simp [viewNodes])
    (by rw [honestNodes_viewNodes, honestNodes_viewNodes, hhon]) ?_ ?_ ?_ v h
  · intro i hi hi' hs
    have hin : i < nodes.length := by omega
    rw [commitSends_getElem] at hs ⊢
    rw [commitSends_getElem]
    split at hs
    · rename_i n hn
      have hc : (viewNode n u).lock.isSome = true ∧
          (viewNode n u).cvote = true := by
        by_contra hc; rw [if_neg hc] at hs; cases hs
      obtain ⟨n', hn', hp, hc'⟩ := hkeep i hin n hn hc.1
      split
      · rename_i m hm
        rw [hm] at hn'
        cases hn'
        rw [if_pos hc, if_pos (by rw [hp, hc']; exact hc), hp]
      · rename_i hm
        rw [hm] at hn'; cases hn'
    · cases hs
  · intro i hi n hn hs
    have hin : i < nodes.length := by rw [hl1] at hi; exact hi
    rw [commitSends_getElem] at hs ⊢
    split at hs
    · rename_i m hm
      have hc : (viewNode m u).lock.isSome = true ∧
          (viewNode m u).cvote = true := by
        by_contra hc; rw [if_neg hc] at hs; cases hs
      have hnm : n = viewNode m u := by
        simp [viewNodes, List.getElem?_eq_getElem hin, hm, viewNode] at hn
        rw [← hn]; rfl
      subst hnm
      rw [if_pos hc]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc.1
      simp [hc.2, hx]
    · cases hs
  · intro i hi hs
    rw [commitSends_getElem] at hs ⊢
    split at hs
    · rename_i m hm
      have hc : (viewNode m u).lock.isSome = true ∧
          (viewNode m u).cvote = true := by
        by_contra hc; rw [if_neg hc] at hs; cases hs
      refine ⟨viewNode m u, ?_, ?_⟩
      · have hi2 : i < nodes'.length := by
          simpa [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen,
            viewNodes] using hi
        simp [viewNodes, List.getElem?_eq_getElem hi2, hm, viewNode]
      · rw [if_pos hc]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc.1
        simp [hc.2, hx]
    · cases hs

section Step

open RefExtraFull

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

theorem precommitSendStable (hlive : LiveViews st) :
    ChecksVotedStep.PrecommitSendStable pcall0 crypto codec st tr := by
  intro w v h
  refine precommit_value_stable st.nodes (joinNodes pcall0 crypto codec st tr) w
    (joinNodes_length pcall0 crypto codec st tr)
    (joinNodes_honest pcall0 crypto codec st tr) ?_ v h
  intro i hi n hn hp
  refine ⟨_, joinNodes_getElem_some pcall0 crypto codec st tr i hi n hn, ?_⟩
  rcases rec_cases pcall0 crypto codec st tr hlive i hi n hn w with
    hc | ⟨sp, hsp, hc⟩
  · rw [hc]; exact ⟨rfl, rfl⟩
  · rw [hc]
    rcases ViewStep.nextNodeLocal_pcert_cases _ crypto _ sp _ with h1 | h1
    · rw [h1.1, h1.2, hsp]; exact ⟨rfl, rfl⟩
    · rw [hsp] at h1; rw [h1.1] at hp; cases hp

theorem commitSendStable (hlive : LiveViews st) :
    ChecksVotedStep.CommitSendStable pcall0 crypto codec st tr := by
  intro w v h
  refine commit_value_stable st.nodes (joinNodes pcall0 crypto codec st tr) w
    (joinNodes_length pcall0 crypto codec st tr)
    (joinNodes_honest pcall0 crypto codec st tr) ?_ v h
  intro i hi n hn hp
  refine ⟨_, joinNodes_getElem_some pcall0 crypto codec st tr i hi n hn, ?_⟩
  rcases rec_cases pcall0 crypto codec st tr hlive i hi n hn w with
    hc | ⟨sp, hsp, hc⟩
  · rw [hc]; exact ⟨rfl, rfl⟩
  · rw [hc]
    rcases ViewStep.nextNodeLocal_lock_cases _ crypto _ sp _ with h1 | h1
    · rw [h1.1, h1.2, hsp]; exact ⟨rfl, rfl⟩
    · rw [hsp] at h1; rw [h1.1] at hp; cases hp

end Step

theorem viewChecksVoted_of_qyp {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (d : NodeID) (evt : Event) (q : Query)
    (hq : (cVx M P Nonce).Qyp crypto codec pcall0 st d evt q)
    (hlive : LiveViews st) : ViewChecksVoted pcall0 codec st :=
  viewChecksVoted (crypto := crypto) (id := d) (evt := evt) (qy := q) hq hlive

theorem viewChecksVoted_of_query {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Query) (d : NodeID)
    (hq : (cVx M P Nonce).Qyp crypto codec pcall0 st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) q)
    (hlive : LiveViews st) : ViewChecksVoted pcall0 codec st :=
  viewChecksVoted_of_qyp pcall0 crypto codec st d _ q hq hlive

theorem viewChecksVoted_of_queryValidity {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base (some q))
    (hlive : LiveViews st) : ViewChecksVoted pcall0 codec st := by
  obtain ⟨-, h2⟩ := hqv
  have h := h2 q rfl
  cases hb : tr.base with
  | global g => rw [hb] at h; exact h.elim
  | local_ d c l =>
    rw [hb] at h
    exact viewChecksVoted_of_qyp pcall0 crypto codec st d _ q h hlive

end SendStable
end ChainRestriction
