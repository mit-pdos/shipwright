import Lib4H.Chain.EdgeInvar

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

theorem exists_true_of_count_pos (l : List Bool) (h : 0 < Partition.count l) :
    ∃ i, ∃ hi : i < l.length, l[i] = true := by
  induction l with
  | nil => simp [Partition.count_nil] at h
  | cons x l ih =>
    cases x
    · simp only [Partition.count_cons] at h
      have h' : 0 < Partition.count l := by simpa using h
      obtain ⟨i, hi, hv⟩ := ih h'
      exact ⟨i + 1, by simp; omega, by simpa using hv⟩
    · exact ⟨0, by simp, rfl⟩

theorem seqMatch_prepareSends (nodes : List (Option Node)) (u : View)
    (b : ViewValue) :
    SpecLibrary.seqMatch
        (AbstractHotStuffView.nodesPrepareSends (viewNodes nodes u)) (some b) =
      prepareVoters nodes u b := by
  apply List.ext_getElem
  · simp [SpecLibrary.seqMatch, prepareVoters, Dafny.Seq.gen,
      AbstractHotStuffView.nodesPrepareSends, viewNodes]
  · intro j h1 h2
    have key : ∀ o : Option Node,
        (o.isSome && (o.map fun (n : Node) => (n u).getD
              AbstractHotStuffView.initNode).get!.pvote.isSome &&
          decide ((o.map fun (n : Node) => (n u).getD
              AbstractHotStuffView.initNode).get!.pvote.get!.1 = b)) =
        (o.isSome && decide (∃ x, (viewNode o.get! u).pvote =
          some (b, x))) := by
      intro o
      cases o with
      | none => simp
      | some m =>
        simp only [Option.map_some, Option.get!_some, Option.isSome_some,
          Bool.true_and, viewNode]
        have kx : ∀ x : Option (ViewValue × ViewProof),
            (x.isSome && decide (x.get!.1 = b)) =
              decide (∃ y, x = some (b, y)) := by
          intro x
          cases x with
          | none => simp
          | some x =>
            obtain ⟨x1, x2⟩ := x
            by_cases hx : x1 = b <;> simp [hx]
        exact kx _
    simp [SpecLibrary.seqMatch, prepareVoters, Dafny.Seq.gen,
      AbstractHotStuffView.nodesPrepareSends, viewNodes]
    exact key _

theorem prepare_majority_unique (nodes : List (Option Node)) (u : View)
    (a b : ViewValue)
    (ha : AbstractHotStuffView.computePrepareSend (viewNodes nodes u) = some a)
    (hb : Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes nodes))
      (Partition.count (prepareVoters nodes u b)) = true) :
    a = b := by
  have hma := prepareVoters_majority nodes u a ha
  have hlh : (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  have hal : (prepareVoters nodes u a).length = nodes.length := gen_length _ _
  have hbl : (prepareVoters nodes u b).length = nodes.length := gen_length _ _
  have hsub : ∀ i (hi : i < nodes.length), nodes[i].isSome = true →
      (EnumeratedNetwork.honestNodes nodes)[i]'(by omega) = true := by
    intro i hi hs
    simp [EnumeratedNetwork.honestNodes, hs]
  obtain ⟨i, hia, hib, h1, h2⟩ := exists_both_of_count
    (h := EnumeratedNetwork.honestNodes nodes) (by omega) (by omega)
    (fun i hi hv => by
      simp only [prepareVoters, gen_getElem, Bool.and_eq_true] at hv
      exact hsub i (by omega) hv.1)
    (fun i hi hv => by
      simp only [prepareVoters, gen_getElem, Bool.and_eq_true] at hv
      exact hsub i (by omega) hv.1)
    (majority_add hma hb)
  simp only [prepareVoters, gen_getElem, Bool.and_eq_true,
    decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  simp only [Option.some.injEq] at h2
  exact h2.2

theorem computePrepareSend_of_majority (nodes : List (Option Node)) (u : View)
    (b : ViewValue)
    (hb : Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes nodes))
      (Partition.count (prepareVoters nodes u b)) = true) :
    AbstractHotStuffView.computePrepareSend (viewNodes nodes u) = some b := by
  let ns := viewNodes nodes u
  let sends := AbstractHotStuffView.nodesPrepareSends ns
  let H := Partition.count (EnumeratedNetwork.honestNodes ns)
  have hH : H = Partition.count (EnumeratedNetwork.honestNodes nodes) := by
    simp only [H, ns, honestNodes_viewNodes]
  have hsl : sends.length = nodes.length := by
    simp [sends, ns, AbstractHotStuffView.nodesPrepareSends, Dafny.Seq.gen,
      viewNodes]
  have hpos : 0 < Partition.count (prepareVoters nodes u b) := by
    simp only [Quorum.majority, decide_eq_true_eq] at hb; omega
  obtain ⟨i, hi, hv⟩ := exists_true_of_count_pos _ hpos
  have hil : i < nodes.length := by
    simp only [prepareVoters, gen_length] at hi; exact hi
  have hsi : sends[i]'(by omega) = some b := by
    have heq := seqMatch_prepareSends nodes u b
    have hl2 : i < (SpecLibrary.seqMatch sends (some b)).length := by
      simp [SpecLibrary.seqMatch, Dafny.Seq.gen]; omega
    have : (SpecLibrary.seqMatch sends (some b))[i] = true := by
      simp only [sends, ns, heq]; exact hv
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using this
  have hmaj : (SpecLibrary.honestMajorities H sends)[i]'(by
      simp [SpecLibrary.honestMajorities, Dafny.Seq.gen]; omega) = true := by
    simp only [SpecLibrary.honestMajorities, Dafny.Seq.gen, List.getElem_ofFn,
      Bool.and_eq_true]
    simp only [Fin.getElem_fin, hsi, Option.isSome_some]
    exact ⟨trivial, by rw [seqMatch_prepareSends, hH]; exact hb⟩
  have hfl : SeqUtil.find (SpecLibrary.honestMajorities H sends) <
      (SpecLibrary.honestMajorities H sends).length := by
    have h1 := (SeqUtil.find_spec (SpecLibrary.honestMajorities H sends)).1
    by_contra hc
    have hlt : i < SeqUtil.find (SpecLibrary.honestMajorities H sends) := by
      simp [SpecLibrary.honestMajorities, Dafny.Seq.gen] at hc ⊢; omega
    have := SeqUtil.find_at _ i hlt
    rw [hmaj] at this; cases this
  have hid := (SeqUtil.find_spec (SpecLibrary.honestMajorities H sends)).2 hfl
  generalize hidd : SeqUtil.find (SpecLibrary.honestMajorities H sends) = id
    at hfl hid
  have hidl : id < ns.length := by
    simp [SpecLibrary.honestMajorities, Dafny.Seq.gen, ns, viewNodes] at hfl ⊢
    omega
  have hidl' : id < sends.length := by
    simp [sends, AbstractHotStuffView.nodesPrepareSends, Dafny.Seq.gen]; omega
  have hsid : (sends[id]'hidl').isSome = true := by
    simp only [SpecLibrary.honestMajorities, Dafny.Seq.gen, List.getElem_ofFn,
      Bool.and_eq_true] at hid
    exact hid.1
  have hfound : ∃ a, AbstractHotStuffView.computePrepareSend ns = some a := by
    simp only [sends, AbstractHotStuffView.nodesPrepareSends, Dafny.Seq.gen,
      List.getElem_ofFn] at hsid
    split at hsid
    · rename_i hc
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc.1
      obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp hc.2
      refine ⟨pv.1, ?_⟩
      unfold AbstractHotStuffView.computePrepareSend
      change ifHonest ns (SeqUtil.find (SpecLibrary.honestMajorities H
        sends)) _ none = _
      rw [hidd]
      unfold ifHonest
      rw [List.getElem?_eq_getElem hidl]
      have hx' : ns[id] = some x := by simpa using hx
      rw [hx']
      have hpv' : x.pvote = some pv := by simpa [hx'] using hpv
      simp [hpv']
    · cases hsid
  obtain ⟨a, ha⟩ := hfound
  rw [prepare_majority_unique nodes u a b ha hb] at ha
  exact ha

end ChainRestriction

namespace ChainRestriction

theorem computePrepareSend_stable (nodes nodes' : List (Option Node)) (u : View)
    (val : ViewValue)
    (hhon : EnumeratedNetwork.honestNodes nodes' =
      EnumeratedNetwork.honestNodes nodes)
    (hlen : nodes'.length = nodes.length)
    (hkeep : ∀ i (hi : i < nodes.length) (hi' : i < nodes'.length),
      (prepareVoters nodes u val)[i]'(by simp [prepareVoters]; omega)
        = true →
      (prepareVoters nodes' u val)[i]'(by
        simp [prepareVoters]; omega) = true)
    (h : AbstractHotStuffView.computePrepareSend (viewNodes nodes u) =
      some val) :
    AbstractHotStuffView.computePrepareSend (viewNodes nodes' u) =
      some val := by
  apply computePrepareSend_of_majority
  have hm := prepareVoters_majority nodes u val h
  rw [hhon]
  apply Quorum.majority_monotonic _ _ _ _ hm
  apply Partition.less_eq
  rw [Partition.sub_iff]
  refine ⟨by simp [prepareVoters, hlen], fun i h1 h2 hv => ?_⟩
  have hi : i < nodes.length := by simpa [prepareVoters, gen_length] using h1
  have hi' : i < nodes'.length := by simpa [prepareVoters, gen_length] using h2
  exact hkeep i hi hi' hv

end ChainRestriction
