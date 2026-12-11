import Lib4H.Chain.RefExtra
import Lib4H.Chain.JoinCerts
import Lib4H.Chain.Stability
import Lib4H.Chain.ProofStep

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefExtraFull

theorem majority_isSome_stable {T T' : Type} (ns : List (Option T))
    (ns' : List (Option T')) (sends sends' : List (Option ViewValue))
    (f : T → Option ViewValue) (f' : T' → Option ViewValue)
    (hl : sends.length = ns.length) (hl' : sends'.length = sends.length)
    (hhon : Partition.count (EnumeratedNetwork.honestNodes ns') =
      Partition.count (EnumeratedNetwork.honestNodes ns))
    (hkeep : ∀ i (hi : i < sends.length) (hi' : i < sends'.length),
      (sends[i]).isSome = true → sends'[i] = sends[i])
    (hf' : ∀ i (hi : i < sends'.length), (sends'[i]).isSome = true →
      ∃ n, ns'[i]? = some (some n) ∧ (f' n).isSome = true)
    (h : (ifHonest ns (SeqUtil.find (SpecLibrary.honestMajorities
      (Partition.count (EnumeratedNetwork.honestNodes ns)) sends)) f
        none).isSome = true) :
    (ifHonest ns' (SeqUtil.find (SpecLibrary.honestMajorities
      (Partition.count (EnumeratedNetwork.honestNodes ns')) sends')) f'
        none).isSome = true := by
  obtain ⟨val, hv⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨i, hi, hs, hmaj, -⟩ := honestMajority_found ns sends hl f val hv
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
  have hhm : (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends')[i]'(by
      simp [SpecLibrary.honestMajorities, Dafny.Seq.gen]; omega) = true := by
    simp only [SpecLibrary.honestMajorities, Dafny.Seq.gen, List.getElem_ofFn,
      Bool.and_eq_true, Fin.getElem_fin]
    refine ⟨?_, hm'⟩
    rw [hsi]; exact hs
  have hfl : SeqUtil.find (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends') <
      (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends').length := by
    have h1 := (SeqUtil.find_spec (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends')).1
    by_contra hc
    have hlt : i < SeqUtil.find (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends') := by
      simp [SpecLibrary.honestMajorities, Dafny.Seq.gen] at hc ⊢; omega
    have := SeqUtil.find_at _ i hlt
    rw [hhm] at this; cases this
  have hid := (SeqUtil.find_spec (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends')).2 hfl
  generalize hidd : SeqUtil.find (SpecLibrary.honestMajorities (Partition.count (EnumeratedNetwork.honestNodes ns')) sends') = id
    at hfl hid
  have hidl : id < sends'.length := by
    simpa [SpecLibrary.honestMajorities, Dafny.Seq.gen] using hfl
  have hsid : (sends'[id]).isSome = true := by
    simp only [SpecLibrary.honestMajorities, Dafny.Seq.gen, List.getElem_ofFn,
      Bool.and_eq_true] at hid
    exact hid.1
  obtain ⟨n, hn, hfn⟩ := hf' id hidl hsid
  unfold ifHonest
  rw [hn]
  exact hfn

theorem precommitSends_getElem (nodes : List (Option Node)) (u : View) (i : Nat)
    (hi : i < (AbstractHotStuffView.nodesPrecommitSends
      (viewNodes nodes u)).length) :
    (AbstractHotStuffView.nodesPrecommitSends (viewNodes nodes u))[i] =
      match nodes[i]'(by
        simpa [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen,
          viewNodes] using hi) with
      | some n => if (viewNode n u).pcert.isSome = true ∧
          (viewNode n u).pcommit = true then
          some (viewNode n u).pcert.get!.2 else none
      | none => none := by
  split
  · rename_i n hn
    by_cases hc : ((viewNode n u).pcert.isSome = true ∧ (viewNode n u).pcommit = true)
    · rw [if_pos hc]
      simp only [viewNode] at hc
      simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes, hn, viewNode, hc]
    · rw [if_neg hc]
      simp only [viewNode] at hc
      simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes, hn]
      intro h1; simpa using fun h2 => hc ⟨h1, h2⟩
  · rename_i hn
    simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes, hn]

theorem commitSends_getElem (nodes : List (Option Node)) (u : View) (i : Nat)
    (hi : i < (AbstractHotStuffView.nodesCommitSends
      (viewNodes nodes u)).length) :
    (AbstractHotStuffView.nodesCommitSends (viewNodes nodes u))[i] =
      match nodes[i]'(by
        simpa [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen,
          viewNodes] using hi) with
      | some n => if (viewNode n u).lock.isSome = true ∧
          (viewNode n u).cvote = true then
          some (viewNode n u).lock.get!.2 else none
      | none => none := by
  split
  · rename_i n hn
    by_cases hc : ((viewNode n u).lock.isSome = true ∧ (viewNode n u).cvote = true)
    · rw [if_pos hc]
      simp only [viewNode] at hc
      simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes, hn, viewNode, hc]
    · rw [if_neg hc]
      simp only [viewNode] at hc
      simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes, hn]
      intro h1; simpa using fun h2 => hc ⟨h1, h2⟩
  · rename_i hn
    simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes, hn]

theorem precommit_isSome_stable (nodes nodes' : List (Option Node)) (u : View)
    (hlen : nodes'.length = nodes.length)
    (hhon : EnumeratedNetwork.honestNodes nodes' =
      EnumeratedNetwork.honestNodes nodes)
    (hkeep : ∀ i (hi : i < nodes.length) (n : Node), nodes[i] = some n →
      (viewNode n u).pcert.isSome = true →
      ∃ n', nodes'[i]'(by omega) = some n' ∧
        (viewNode n' u).pcert = (viewNode n u).pcert ∧
        (viewNode n' u).pcommit = (viewNode n u).pcommit)
    (h : (AbstractHotStuffView.computePrecommitSend (viewNodes nodes u)).isSome
      = true) :
    (AbstractHotStuffView.computePrecommitSend (viewNodes nodes' u)).isSome
      = true := by
  unfold AbstractHotStuffView.computePrecommitSend at h ⊢
  have hl1 : (AbstractHotStuffView.nodesPrecommitSends (viewNodes nodes u)).length
      = nodes.length := by
    simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes]
  have hl2 : (AbstractHotStuffView.nodesPrecommitSends (viewNodes nodes' u)).length
      = nodes'.length := by
    simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, viewNodes]
  refine majority_isSome_stable (viewNodes nodes u) (viewNodes nodes' u) _ _ _ _
    (by rw [hl1]; simp [viewNodes]) (by rw [hl1, hl2, hlen])
    (by rw [honestNodes_viewNodes, honestNodes_viewNodes, hhon]) ?_ ?_ h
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
  · intro i hi hs
    rw [precommitSends_getElem] at hs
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
      · simp [hc.2, hc.1]
    · cases hs

theorem commit_isSome_stable (nodes nodes' : List (Option Node)) (u : View)
    (hlen : nodes'.length = nodes.length)
    (hhon : EnumeratedNetwork.honestNodes nodes' =
      EnumeratedNetwork.honestNodes nodes)
    (hkeep : ∀ i (hi : i < nodes.length) (n : Node), nodes[i] = some n →
      (viewNode n u).lock.isSome = true →
      ∃ n', nodes'[i]'(by omega) = some n' ∧
        (viewNode n' u).lock = (viewNode n u).lock ∧
        (viewNode n' u).cvote = (viewNode n u).cvote)
    (h : (AbstractHotStuffView.computeCommitSend (viewNodes nodes u)).isSome
      = true) :
    (AbstractHotStuffView.computeCommitSend (viewNodes nodes' u)).isSome
      = true := by
  unfold AbstractHotStuffView.computeCommitSend at h ⊢
  have hl1 : (AbstractHotStuffView.nodesCommitSends (viewNodes nodes u)).length
      = nodes.length := by
    simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes]
  have hl2 : (AbstractHotStuffView.nodesCommitSends (viewNodes nodes' u)).length
      = nodes'.length := by
    simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, viewNodes]
  refine majority_isSome_stable (viewNodes nodes u) (viewNodes nodes' u) _ _ _ _
    (by rw [hl1]; simp [viewNodes]) (by rw [hl1, hl2, hlen])
    (by rw [honestNodes_viewNodes, honestNodes_viewNodes, hhon]) ?_ ?_ h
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
  · intro i hi hs
    rw [commitSends_getElem] at hs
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
      · simp [hc.2, hc.1]
    · cases hs

section Join

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : RefStep.ChildTr M P Nonce)

noncomputable abbrev post : State P :=
  { st with extra := ChainRestriction.joinExtra pcall0 crypto codec st ctr,
            nodes := joinNodes pcall0 crypto codec st ctr }

theorem rec_cases (hlive : LiveViews st) (i : Nat) (hi : i < st.nodes.length)
    (n : Node) (hn : st.nodes[i] = some n) (u : View) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st ctr i n
    viewNode n' u = viewNode n u ∨
      ∃ sp : AbstractHotStuffView.StateProxy P, sp.node = viewNode n u ∧
        viewNode n' u = AbstractHotStuffView.nextNodeLocal
          (pcallAt pcall0 codec u) crypto (JoinProgram.codecAt codec u) sp
          (JoinNetwork.transitionAt codec ctr u) := by
  intro n'
  obtain ⟨hxl, hvn⟩ := hlive u
  have hnu := hvn i hi n hn
  have hl := joinNode_live pcall0 crypto codec st ctr i n u hxl hnu
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hl
  have hh : HonestNode st.nodes i n := by
    show st.nodes[i]? = some (some n)
    rw [List.getElem?_eq_getElem hi, hn]
  obtain ⟨x, e, hx, -, hc⟩ :=
    ProofStep.joinNode_cases_at pcall0 crypto codec st ctr i n hh u x' hx'
  have h1 : viewNode n' u = x' := by simp [viewNode, n', hx']
  have h2 : viewNode n u = x := by simp [viewNode, hx]
  rw [h1, h2]
  rcases hc with hc | ⟨sp, hsp, -, hc⟩
  · left; exact hc
  · right; exact ⟨sp, hsp, hc⟩

theorem joinNodes_getElem_some (i : Nat) (hi : i < st.nodes.length) (n : Node)
    (hn : st.nodes[i] = some n) :
    (joinNodes pcall0 crypto codec st ctr)[i]'(by
        rw [joinNodes_length]; exact hi) =
      some (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st ctr i n) := by
  rw [joinNodes_getElem pcall0 crypto codec st ctr i hi, hn]; rfl

theorem certStable (hlive : LiveViews st) (u : View) (b : AbstractChain.Block)
    (h : interpretCertified st u = some b) :
    interpretCertified (post pcall0 crypto codec st ctr) u = some b := by
  unfold interpretCertified at h ⊢
  cases hv : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes u) with
  | none => rw [hv] at h; cases h
  | some val =>
    rw [hv] at h
    have := computePrepareSend_stable st.nodes
      (joinNodes pcall0 crypto codec st ctr) u val
      (joinNodes_honest pcall0 crypto codec st ctr)
      (joinNodes_length pcall0 crypto codec st ctr)
      (fun i hi hi' hp => joinNodes_prepareVoters pcall0 crypto codec st ctr u
        (hlive u).1 val i hi hi' hp) hv
    show (AbstractHotStuffView.computePrepareSend
      (viewNodes (joinNodes pcall0 crypto codec st ctr) u)).bind _ = _
    rw [this]; exact h

theorem precStable (hlive : LiveViews st) (u : View)
    (h : interpretPrecommitted st u = true) :
    interpretPrecommitted (post pcall0 crypto codec st ctr) u = true := by
  unfold interpretPrecommitted at h ⊢
  refine precommit_isSome_stable st.nodes (joinNodes pcall0 crypto codec st ctr)
    u (joinNodes_length pcall0 crypto codec st ctr)
    (joinNodes_honest pcall0 crypto codec st ctr) ?_ h
  intro i hi n hn hp
  refine ⟨_, joinNodes_getElem_some pcall0 crypto codec st ctr i hi n hn, ?_⟩
  rcases rec_cases pcall0 crypto codec st ctr hlive i hi n hn u with
    hc | ⟨sp, hsp, hc⟩
  · rw [hc]; exact ⟨rfl, rfl⟩
  · rw [hc]
    rcases ViewStep.nextNodeLocal_pcert_cases _ crypto _ sp _ with h1 | h1
    · rw [h1.1, h1.2, hsp]; exact ⟨rfl, rfl⟩
    · rw [hsp] at h1; rw [h1.1] at hp; cases hp

theorem commStable (hlive : LiveViews st) (u : View)
    (h : interpretCommitted st u = true) :
    interpretCommitted (post pcall0 crypto codec st ctr) u = true := by
  unfold interpretCommitted at h ⊢
  refine commit_isSome_stable st.nodes (joinNodes pcall0 crypto codec st ctr)
    u (joinNodes_length pcall0 crypto codec st ctr)
    (joinNodes_honest pcall0 crypto codec st ctr) ?_ h
  intro i hi n hn hp
  refine ⟨_, joinNodes_getElem_some pcall0 crypto codec st ctr i hi n hn, ?_⟩
  rcases rec_cases pcall0 crypto codec st ctr hlive i hi n hn u with
    hc | ⟨sp, hsp, hc⟩
  · rw [hc]; exact ⟨rfl, rfl⟩
  · rw [hc]
    rcases ViewStep.nextNodeLocal_lock_cases _ crypto _ sp _ with h1 | h1
    · rw [h1.1, h1.2, hsp]; exact ⟨rfl, rfl⟩
    · rw [hsp] at h1; rw [h1.1] at hp; cases hp

theorem transitionAt_not_message (u : View)
    (hm : ∀ d c cr src msg ps kmsg, ctr.base = .local_ d c (.message cr src msg ps) →
      codec.dec msg = some kmsg → kmsg.1 ≠ u) :
    ∀ d c cr src msg ps, (JoinNetwork.transitionAt codec ctr u).base ≠
      .local_ d c (.message cr src msg ps) := by
  intro d c cr src msg ps heq
  simp only [JoinNetwork.transitionAt] at heq
  cases hb : ctr.base with
  | global g =>
    rw [hb] at heq; simp [JoinNetwork.baseTransitionAt] at heq
  | local_ d0 c0 l0 =>
    rw [hb] at heq
    rcases ProofStep.baseTransitionAt_local_cases codec d0 c0 l0 u with
      h1 | ⟨t, _, h1⟩ | ⟨cr', src', msg', ps', kmsg, hl, hd, hk, h1⟩ | h1
    · rw [h1] at heq; cases heq
    · rw [h1] at heq; cases heq
    · subst hl
      exact hm d0 c0 cr' src' msg' ps' kmsg hb hd hk
    · rw [h1] at heq; cases heq

theorem votes_local (hlive : LiveViews st) (u : View)
    (hnm : ∀ d c cr src msg ps, (JoinNetwork.transitionAt codec ctr u).base ≠
      .local_ d c (.message cr src msg ps)) :
    interpretPrecommitted (post pcall0 crypto codec st ctr) u =
      interpretPrecommitted st u ∧
    interpretCommitted (post pcall0 crypto codec st ctr) u =
      interpretCommitted st u := by
  have hrec : ∀ i (hi : i < st.nodes.length) (n : Node), st.nodes[i] = some n →
      let n' := ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st ctr i n
      (viewNode n' u).pcert = (viewNode n u).pcert ∧
      (viewNode n' u).pcommit = (viewNode n u).pcommit ∧
      (viewNode n' u).lock = (viewNode n u).lock ∧
      (viewNode n' u).cvote = (viewNode n u).cvote := by
    intro i hi n hn n'
    rcases rec_cases pcall0 crypto codec st ctr hlive i hi n hn u with
      hc | ⟨sp, hsp, hc⟩
    · simp only [n']; rw [hc]; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [n']; rw [hc, ← hsp]
      exact RefExtra.nextNodeLocal_votes_keep_of_not_message _ crypto _ sp _ hnm
  have hlen := joinNodes_length pcall0 crypto codec st ctr
  have hhon := joinNodes_honest pcall0 crypto codec st ctr
  have hback : ∀ i (hi : i < (joinNodes pcall0 crypto codec st ctr).length)
      (n' : Node), (joinNodes pcall0 crypto codec st ctr)[i] = some n' →
      ∃ n, st.nodes[i]'(by omega) = some n ∧
        (viewNode n u).pcert = (viewNode n' u).pcert ∧
        (viewNode n u).pcommit = (viewNode n' u).pcommit ∧
        (viewNode n u).lock = (viewNode n' u).lock ∧
        (viewNode n u).cvote = (viewNode n' u).cvote := by
    intro i hi n' hn'
    have hi0 : i < st.nodes.length := by omega
    cases hn : st.nodes[i] with
    | none =>
      have := joinNodes_getElem pcall0 crypto codec st ctr i hi0
      rw [hn] at this
      rw [this] at hn'; cases hn'
    | some n =>
      have := joinNodes_getElem_some pcall0 crypto codec st ctr i hi0 n hn
      rw [this] at hn'
      cases hn'
      obtain ⟨a, b, c, d⟩ := hrec i hi0 n hn
      exact ⟨n, rfl, a.symm, b.symm, c.symm, d.symm⟩
  have hfwd : ∀ i (hi : i < st.nodes.length) (n : Node), st.nodes[i] = some n →
      ∃ n', (joinNodes pcall0 crypto codec st ctr)[i]'(by omega) = some n' ∧
        (viewNode n' u).pcert = (viewNode n u).pcert ∧
        (viewNode n' u).pcommit = (viewNode n u).pcommit ∧
        (viewNode n' u).lock = (viewNode n u).lock ∧
        (viewNode n' u).cvote = (viewNode n u).cvote :=
    fun i hi n hn => ⟨_, joinNodes_getElem_some pcall0 crypto codec st ctr i hi n
      hn, hrec i hi n hn⟩
  refine ⟨?_, ?_⟩
  · unfold interpretPrecommitted
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact precommit_isSome_stable _ st.nodes u hlen.symm hhon.symm
        (fun i hi n' hn' _ => by
          obtain ⟨n, hn, a, b, -⟩ := hback i hi n' hn'
          exact ⟨n, hn, a, b⟩) h
    · intro h
      exact precommit_isSome_stable st.nodes _ u hlen hhon
        (fun i hi n hn _ => by
          obtain ⟨n', hn', a, b, -⟩ := hfwd i hi n hn
          exact ⟨n', hn', a, b⟩) h
  · unfold interpretCommitted
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact commit_isSome_stable _ st.nodes u hlen.symm hhon.symm
        (fun i hi n' hn' _ => by
          obtain ⟨n, hn, -, -, c, d⟩ := hback i hi n' hn'
          exact ⟨n, hn, c, d⟩) h
    · intro h
      exact commit_isSome_stable st.nodes _ u hlen hhon
        (fun i hi n hn _ => by
          obtain ⟨n', hn', -, -, c, d⟩ := hfwd i hi n hn
          exact ⟨n', hn', c, d⟩) h

end Join

section Checks

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : RefStep.ChildTr M P Nonce)

theorem phase_stable
    (phase : AbstractHotStuffView.PrivateCall P → P → ValueCertificate →
      Option ViewValue)
    (hph : ∀ pc priv priv', AbstractHotStuffView.NextCheckCertificateValid pc
      priv priv' → ∀ c, (phase pc priv c).isSome = true →
        phase pc priv' c = phase pc priv c)
    (c : ValueCertificate)
    (h : (privateCheckPhase pcall0 codec phase (interpretPrivate st) c).isSome
      = true) :
    privateCheckPhase pcall0 codec phase
        (interpretPrivate (post pcall0 crypto codec st ctr)) c =
      privateCheckPhase pcall0 codec phase (interpretPrivate st) c := by
  simp only [privateCheckPhase, checkAt, interpretPrivate, post] at h ⊢
  cases he : st.extra c.view with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
      (joinExtra_live pcall0 crypto codec st ctr c.view (by simp [he]))
    have he'' : ChainRestriction.joinExtra pcall0 crypto codec st ctr c.view =
      some e' := he'
    rw [he'']
    dsimp only at h ⊢
    rcases joinExtra_priv pcall0 crypto codec st ctr c.view e e' he he' with
      hp | hp
    · rw [hp]
    · exact hph _ _ _ hp c h

def VcertxRefl : Prop :=
  ∀ w priv, AbstractHotStuffView.CheckViewChangeCertificateMonotonic
    (pcallAt pcall0 codec w).vcertx priv priv

def VcertxPayloadChecked (st : State P) : Prop :=
  ∀ w e, st.extra w = some e → ∀ p c,
    (pcallAt pcall0 codec w).vcertx e.priv
        (routedAt pcall0 codec (interpretPrivate st)) p = some (some c) →
      (privateCheckAny pcall0 codec (interpretPrivate st) c).isSome = true

theorem highQC_stable (hrefl : VcertxRefl pcall0 codec)
    (hpay : VcertxPayloadChecked pcall0 codec st)
    (hany : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec
        (interpretPrivate (post pcall0 crypto codec st ctr)) c = some v)
    (w : View) (p : ViewProof)
    (h : (privateHighQCOf pcall0 codec (interpretPrivate st) w p).isSome =
      true) :
    privateHighQCOf pcall0 codec
        (interpretPrivate (post pcall0 crypto codec st ctr)) w p =
      privateHighQCOf pcall0 codec (interpretPrivate st) w p := by
  have hmono : AbstractHotStuffView.CheckEarlierPrepareCertificateMonotonic
      (routedAt pcall0 codec (interpretPrivate st))
      (routedAt pcall0 codec
        (interpretPrivate (post pcall0 crypto codec st ctr))) := by
    intro c hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    simp only [routedAt] at hv ⊢
    rw [hv]; exact hany c v hv
  unfold privateHighQCOf at h ⊢
  have hx : (interpretPrivate st).extra w = st.extra w := rfl
  have hx' : (interpretPrivate (post pcall0 crypto codec st ctr)).extra w =
      ChainRestriction.joinExtra pcall0 crypto codec st ctr w := rfl
  rw [hx] at h ⊢
  rw [hx']
  cases he : st.extra w with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
      (joinExtra_live pcall0 crypto codec st ctr w (by simp [he]))
    have he'' : ChainRestriction.joinExtra pcall0 crypto codec st ctr w =
      some e' := he'
    rw [he'']
    dsimp only at h ⊢
    rw [Option.isSome_map] at h
    have hv : (pcallAt pcall0 codec w).vcertx e'.priv
        (routedAt pcall0 codec
          (interpretPrivate (post pcall0 crypto codec st ctr))) p =
        (pcallAt pcall0 codec w).vcertx e.priv
          (routedAt pcall0 codec (interpretPrivate st)) p := by
      rcases joinExtra_priv pcall0 crypto codec st ctr w e e' he he' with
        hp | hp
      · rw [hp]
        exact (hrefl w e.priv _ _ p ⟨hmono, h⟩).symm
      · obtain ⟨-, -, -, h4⟩ := hp
        exact (h4 _ _ p ⟨hmono, h⟩).symm
    rw [hv]
    cases hq : (pcallAt pcall0 codec w).vcertx e.priv
        (routedAt pcall0 codec (interpretPrivate st)) p with
    | none => rfl
    | some oc =>
      cases oc with
      | none => rfl
      | some c =>
        have hc := hpay w e he p c hq
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
        simp only [Option.map_some, Option.bind_some, hv, hany c v hv]

theorem checkMonotonic_join (hrefl : VcertxRefl pcall0 codec)
    (hpay : VcertxPayloadChecked pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec (post pcall0 crypto codec st ctr))
    (hnc' : NodeCertsChecked pcall0 codec (post pcall0 crypto codec st ctr)) :
    AbstractChain.CheckMonotonic (interpretPrivateCall pcall0 codec)
      (interpretPrivate st)
      (interpretPrivate (post pcall0 crypto codec st ctr)) := by
  have hany : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec
        (interpretPrivate (post pcall0 crypto codec st ctr)) c = some v :=
    fun c v h => checkAny_stable pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) ctr rfl (Or.inr rfl) hvc hnc hvc' hnc'
      c v h
  have hpc := phase_stable pcall0 crypto codec st ctr (·.pcertx)
    (fun _ _ _ hp c hc => (hp.1 c hc).symm)
  have hpcc := phase_stable pcall0 crypto codec st ctr (·.pccertx)
    (fun _ _ _ hp c hc => (hp.2.1 c hc).symm)
  have hcc := phase_stable pcall0 crypto codec st ctr (·.ccertx)
    (fun _ _ _ hp c hc => (hp.2.2.1 c hc).symm)
  have hhq := highQC_stable pcall0 crypto codec st ctr hrefl hpay hany
  refine ⟨?_, hpc, hpcc, hcc, ?_, hhq⟩
  · intro c hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    have hv' : privateCheckAny pcall0 codec (interpretPrivate st) c = some v := hv
    show privateCheckAny pcall0 codec _ c = privateCheckAny pcall0 codec _ c
    rw [hv']; exact hany c v hv'
  · intro w p h
    show privateCheckEntry pcall0 codec _ w p = true
    have h' : privateCheckEntry pcall0 codec (interpretPrivate st) w p = true := h
    unfold privateCheckEntry at h' ⊢
    split at h'
    · cases h'
    · exact h'
    · rename_i vc _
      simp only [Bool.and_eq_true] at h' ⊢
      exact ⟨h'.1, by rw [hhq _ _ h'.2]; exact h'.2⟩
    · rename_i c _
      simp only [Bool.and_eq_true] at h' ⊢
      exact ⟨h'.1, by rw [hcc c h'.2]; exact h'.2⟩

end Checks

section Assemble

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (tr : RefStep.ParentTr P Nonce)

theorem joinExtra_params' (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : ChainRestriction.joinExtra pcall0 crypto codec st ctr w = some e') :
    e'.params = e.params := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [ChainRestriction.joinExtra, ProofBuilder.treeOverNatVertexExtra, hm,
    dite_true, Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge]
  split
  · rfl
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build]
    unfold AbstractHotStuffView.nextBase
    split
    · rfl
    · unfold ifHonest
      split
      · unfold AbstractHotStuffView.nextExtra
        split <;> rfl
      · rfl

theorem params_join (hlive : LiveViews st) :
    (interpretExtra (post pcall0 crypto codec st ctr)).params =
      (interpretExtra st).params := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hlive 0).1
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
    (joinExtra_live pcall0 crypto codec st ctr 0 (by simp [he]))
  have he'' : ChainRestriction.joinExtra pcall0 crypto codec st ctr 0 =
    some e' := he'
  have hp := joinExtra_params' pcall0 crypto codec st ctr 0 e e' he he''
  simp only [interpretExtra, post, he, he'', hp]

def PrepareMajoritySent (st : State P) : Prop :=
  ∀ w val, AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w) =
      some val →
    ∃ s, ((st.extra w).bind (·.send)) = some s ∧ s.1 = val

theorem wm_message (st' : State P) {d : NodeID} {ctx : ChainAPI.Context}
    {cr src ps} {msg : Runtime.Message}
    (hb : tr.base = .local_ d ctx (.message cr src msg ps)) :
    RefExtra.wm pcall0 crypto codec st st' tr = (codec.dec msg).map (·.1) := by
  simp only [RefExtra.wm, RefExtra.wmOf, RefExtra.absTr, hb,
    EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf,
    interpretPrivateCall]

theorem extraStepOk_join
    {d : NodeID} {ctx : ChainAPI.Context} {cctx : ChainRestriction.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) (hcb : ctr.base = .local_ d cctx l)
    {nd : AbstractChain.Node} (hh : HonestNode (RefStep.ast st).nodes d nd)
    (hlive : LiveViews st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec (post pcall0 crypto codec st ctr))
    (hnc' : NodeCertsChecked pcall0 codec (post pcall0 crypto codec st ctr))
    (hinv' : EdgeInvar pcall0 codec (post pcall0 crypto codec st ctr))
    (hrefl : VcertxRefl pcall0 codec)
    (hpay : VcertxPayloadChecked pcall0 codec st)
    (hreq : ∀ w b rq, interpretCertified st w = none →
      interpretCertified (post pcall0 crypto codec st ctr) w = some b →
      b.request = some rq → (ctx.toReads.checkRequest rq ()).isSome = true)
    (hvoted : AbstractChain.CertifyVotedOk (interpretPrivateCall pcall0 codec) crypto
      (RefStep.ast st)
      (RefExtra.absTr pcall0 crypto codec st (post pcall0 crypto codec st ctr) tr)
      (interpretCertified (post pcall0 crypto codec st ctr)))
    (hsendEq : ∀ w, (interpretExtra (post pcall0 crypto codec st ctr)).send w =
      AbstractChain.nextSend (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st
          (post pcall0 crypto codec st ctr) tr) w)
    (hps' : ∀ u, interpretPrecommitted (post pcall0 crypto codec st ctr) u = true →
      AbstractChain.SendCertified (interpretExtra (post pcall0 crypto codec st ctr)).send
        (interpretCertified (post pcall0 crypto codec st ctr)) u)
    (hkp' : ∀ u, interpretCommitted (post pcall0 crypto codec st ctr) u = true →
      interpretPrecommitted (post pcall0 crypto codec st ctr) u = true)
    (hpv' : ∀ u, RefExtra.wm pcall0 crypto codec st
        (post pcall0 crypto codec st ctr) tr = some u →
      interpretPrecommitted (post pcall0 crypto codec st ctr) u = true →
      AbstractChain.PrecommitVotersOk (ProofBuilder.nextNodes
        (AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto)
        (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (post pcall0 crypto codec st ctr) tr)) u) :
    RefStep.ExtraStepOk pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) tr := by
  have hloc : ∀ u, RefExtra.wm pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) tr ≠ some u →
      interpretPrecommitted (post pcall0 crypto codec st ctr) u =
        interpretPrecommitted st u ∧
      interpretCommitted (post pcall0 crypto codec st ctr) u =
        interpretCommitted st u := by
    intro u hu
    apply votes_local pcall0 crypto codec st ctr hlive u
    apply transitionAt_not_message codec ctr u
    intro d' c' cr src msg ps kmsg hc hd hk
    rw [hcb] at hc
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hc
    obtain ⟨-, -, rfl⟩ := hc
    apply hu
    rw [wm_message pcall0 crypto codec st tr _ hb, hd, ← hk]
    rfl
  have hmaps : RefExtra.MapsStep pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) tr :=
    { certStable := certStable pcall0 crypto codec st ctr hlive
      precStable := precStable pcall0 crypto codec st ctr hlive
      precLocal := fun u hu => (hloc u hu).1
      commStable := commStable pcall0 crypto codec st ctr hlive
      commLocal := fun u hu => (hloc u hu).2 }
  refine RefExtra.extraStepOk_of pcall0 crypto codec st _ tr hb hh hmaps hinv'.1
    hreq hvoted (checkMonotonic_join pcall0 crypto codec st ctr hrefl hpay hvc hnc hvc'
      hnc') (params_join pcall0 crypto codec st ctr hlive) hsendEq hps' hkp' hpv'

end Assemble

section Idle

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (tr : RefStep.ParentTr P Nonce)

def Idle : Prop :=
  (∃ g, ctr.base = .global g) ∨
  (∃ d c l, ctr.base = .local_ d c l ∧ ∀ n, st.nodes[d]? ≠ some (some n))

theorem joinExtra_idle (hi : Idle st ctr) :
    ChainRestriction.joinExtra pcall0 crypto codec st ctr = st.extra := by
  funext w
  simp only [ChainRestriction.joinExtra, ProofBuilder.treeOverNatVertexExtra]
  split
  · rename_i hm
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
    have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
    rw [he, hge]
    congr 1
    unfold ProofBuilder.treeOverNatVertexExtraKey
    simp only
    split
    · rfl
    · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build]
      unfold AbstractHotStuffView.nextBase
      split
      · rfl
      · rename_i dest c l hb
        unfold ifHonest
        split
        · rename_i node hnode
          exfalso
          simp only [JoinNetwork.transitionAt] at hb
          obtain ⟨c0, l0, h1⟩ := ProofStep.baseTransitionAt_dest codec _ w dest c l hb
          obtain ⟨c1, l1, h2⟩ := ProofStep.wrap_dest crypto codec _ st ctr.base dest
            c0 l0 h1
          rcases hi with ⟨g, hg⟩ | ⟨d, c', l', hd, hn⟩
          · rw [hg] at h2; cases h2
          · rw [hd] at h2
            simp only [EnumeratedNetwork.Transition.local_.injEq] at h2
            obtain ⟨rfl, -, -⟩ := h2
            have hdl : d < st.nodes.length := by
              have := (List.getElem?_eq_some_iff.mp hnode).1
              simpa [ProofBuilder.nodesOverNat, Dafny.Seq.gen] using this
            have hnode' := hnode
            simp only [ProofBuilder.nodesOverNat, Dafny.Seq.gen,
              List.getElem?_ofFn] at hnode'
            cases hsd : st.nodes[d] with
            | none =>
              simp [hdl, hsd] at hnode'
            | some m =>
              exact hn m (by rw [List.getElem?_eq_getElem hdl, hsd])
        · rfl
  · rename_i hm
    cases he : st.extra w with
    | none => rfl
    | some e => exact absurd (by simp [Dafny.IMap.Mem, he]) hm

end Idle

end RefExtraFull

end ChainRestriction
