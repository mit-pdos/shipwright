import Lib4H.Chain.Defs
import Lib4H.Chain.Invar

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

theorem exists_both_of_count {a b h : List Bool}
    (ha : a.length = h.length) (hb : b.length = h.length)
    (hah : ∀ i (hi : i < a.length), a[i] = true → h[i]'(ha ▸ hi) = true)
    (hbh : ∀ i (hi : i < b.length), b[i] = true → h[i]'(hb ▸ hi) = true)
    (hc : Partition.count a + Partition.count b > Partition.count h) :
    ∃ i, ∃ (hia : i < a.length) (hib : i < b.length),
      a[i] = true ∧ b[i] = true := by
  induction h generalizing a b with
  | nil =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [Partition.count_nil] at hc
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | cons z h ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        by_cases hxy : x = true ∧ y = true
        · exact ⟨0, by simp, by simp, hxy.1, hxy.2⟩
        · have hah' : ∀ i (hi : i < a.length), a[i] = true →
              h[i]'(ha ▸ hi) = true := fun i hi hv =>
            hah (i+1) (by simp; omega) hv
          have hbh' : ∀ i (hi : i < b.length), b[i] = true →
              h[i]'(hb ▸ hi) = true := fun i hi hv =>
            hbh (i+1) (by simp; omega) hv
          have hx := hah 0 (by simp)
          have hy := hbh 0 (by simp)
          simp only [List.getElem_cons_zero] at hx hy
          simp only [Partition.count_cons] at hc
          have hc' : Partition.count a + Partition.count b >
              Partition.count h := by
            cases x <;> cases y <;> cases z <;> simp_all <;> omega
          obtain ⟨i, hia, hib, h1, h2⟩ := ih ha hb hah' hbh' hc'
          exact ⟨i+1, by simp; omega, by simp; omega, by simpa using h1,
            by simpa using h2⟩

theorem majority_add {n a b : Nat} (ha : Quorum.majority n a = true)
    (hb : Quorum.majority n b = true) : a + b > n := by
  simp only [Quorum.majority, decide_eq_true_eq] at ha hb
  omega

noncomputable def prepareVoters (nodes : List (Option Node)) (u : View)
    (val : ViewValue) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome &&
      decide ((viewNode nodes[i].get! u).pvote.map (·.1) = some val))

noncomputable def commitVoters (nodes : List (Option Node)) (v : View) :
    Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && (viewNode nodes[i].get! v).cvote)

theorem honestNodes_viewNodes (nodes : List (Option Node)) (u : View) :
    EnumeratedNetwork.honestNodes (viewNodes nodes u) =
      EnumeratedNetwork.honestNodes nodes := by
  simp [EnumeratedNetwork.honestNodes, viewNodes, List.map_map,
    Function.comp_def]

theorem honestMajority_found {T : Type} (ns : List (Option T))
    (sends : List (Option ViewValue)) (hl : sends.length = ns.length)
    (f : T → Option ViewValue) (val : ViewValue)
    (h : ifHonest ns (SeqUtil.find (SpecLibrary.honestMajorities
      (Partition.count (EnumeratedNetwork.honestNodes ns)) sends)) f none =
        some val) :
    ∃ (i : Nat) (hi : i < sends.length), (sends[i]).isSome = true ∧
      Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes ns))
        (Partition.count (SpecLibrary.seqMatch sends sends[i])) = true ∧
      ∃ n, ns[i]? = some (some n) ∧ f n = some val := by
  generalize hid : SeqUtil.find (SpecLibrary.honestMajorities
      (Partition.count (EnumeratedNetwork.honestNodes ns)) sends) = id at h
  unfold ifHonest at h
  cases hg : ns[id]? with
  | none => rw [hg] at h; cases h
  | some o =>
    cases o with
    | none => rw [hg] at h; cases h
    | some n =>
      rw [hg] at h
      have hidl : id < ns.length := by
        have := List.getElem?_eq_some_iff.mp hg; exact this.1
      have hhm : id < (SpecLibrary.honestMajorities
          (Partition.count (EnumeratedNetwork.honestNodes ns)) sends).length
          := by
        simp [SpecLibrary.honestMajorities, Dafny.Seq.gen]; omega
      have ht := (SeqUtil.find_spec _).2 (hid ▸ hhm)
      simp only [hid] at ht
      simp only [SpecLibrary.honestMajorities, Dafny.Seq.gen,
        List.getElem_ofFn, Bool.and_eq_true] at ht
      exact ⟨id, by omega, ht.1, ht.2, n, hg, h⟩

theorem prepareVoters_majority (nodes : List (Option Node)) (u : View)
    (val : ViewValue)
    (h : AbstractHotStuffView.computePrepareSend (viewNodes nodes u) =
      some val) :
    Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes nodes))
      (Partition.count (prepareVoters nodes u val)) = true := by
  let ns := viewNodes nodes u
  let sends := AbstractHotStuffView.nodesPrepareSends ns
  have hsl : sends.length = ns.length := by
    simp [sends, AbstractHotStuffView.nodesPrepareSends, Dafny.Seq.gen]
  have hnl : ns.length = nodes.length := by simp [ns, viewNodes]
  obtain ⟨i, hi, _, hmaj, n, hn, hf⟩ :=
    honestMajority_found ns sends hsl
      (fun (n : AbstractHotStuffView.Node) => n.pvote.map (fun x => x.1)) val
      (by unfold AbstractHotStuffView.computePrepareSend at h; exact h)
  have hin : i < ns.length := by omega
  have hnsi : ns[i] = some n := by
    rw [List.getElem?_eq_getElem hin] at hn; simpa using hn
  have hsi : sends[i] = some val := by
    simp only [sends, AbstractHotStuffView.nodesPrepareSends, Dafny.Seq.gen,
      List.getElem_ofFn]
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨⟨v1, p1⟩, hp, hv⟩ := hf
    simp [hnsi, hp, ← hv]
  rw [hsi, honestNodes_viewNodes] at hmaj
  have heq : SpecLibrary.seqMatch sends (some val) =
      prepareVoters nodes u val := by
    apply List.ext_getElem
    · simp [SpecLibrary.seqMatch, prepareVoters, Dafny.Seq.gen, hsl, hnl]
    · intro j h1 h2
      have key : ∀ o : Option Node,
          (o.isSome && (o.map fun (n : Node) => (n u).getD
                AbstractHotStuffView.initNode).get!.pvote.isSome &&
            decide ((o.map fun (n : Node) => (n u).getD
                AbstractHotStuffView.initNode).get!.pvote.get!.1 = val)) =
          (o.isSome && decide (∃ x, (viewNode o.get! u).pvote =
            some (val, x))) := by
        intro o
        cases o with
        | none => simp
        | some m =>
          simp only [Option.map_some, Option.get!_some, Option.isSome_some,
            Bool.true_and, viewNode]
          have kx : ∀ x : Option (ViewValue × ViewProof),
              (x.isSome && decide (x.get!.1 = val)) =
                decide (∃ y, x = some (val, y)) := by
            intro x
            cases x with
            | none => simp
            | some x =>
              obtain ⟨x1, x2⟩ := x
              by_cases hx : x1 = val <;> simp [hx]
          exact kx _
      simp [SpecLibrary.seqMatch, prepareVoters, Dafny.Seq.gen, sends,
        AbstractHotStuffView.nodesPrepareSends, ns, viewNodes]
      exact key _
  rw [heq] at hmaj
  exact hmaj

theorem commitVoters_majority (nodes : List (Option Node)) (v : View)
    (h : (AbstractHotStuffView.computeCommitSend (viewNodes nodes v)).isSome) :
    Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes nodes))
      (Partition.count (commitVoters nodes v)) = true := by
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp h
  let ns := viewNodes nodes v
  let sends := AbstractHotStuffView.nodesCommitSends ns
  have hsl : sends.length = ns.length := by
    simp [sends, AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen]
  have hnl : ns.length = nodes.length := by simp [ns, viewNodes]
  obtain ⟨i, hi, hsome, hmaj, n, hn, hf⟩ :=
    honestMajority_found ns sends hsl
      (fun (n : AbstractHotStuffView.Node) =>
        if n.cvote = true then n.lock.map (·.2) else none) val
      (by unfold AbstractHotStuffView.computeCommitSend at hval; exact hval)
  rw [honestNodes_viewNodes] at hmaj
  apply Quorum.majority_monotonic _ _ _ _ hmaj
  apply Partition.less_eq
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, commitVoters, Dafny.Seq.gen, hsl,
    hnl], ?_⟩
  intro j h1 h2 hj
  have hjl : j < sends.length := by
    simp [SpecLibrary.seqMatch, Dafny.Seq.gen] at h1; exact h1
  have hj2 : sends[j] = sends[i] := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hj
  have hjs : (sends[j]).isSome = true := by rw [hj2]; exact hsome
  have key : ∀ (o : Option Node),
      (o.isSome = true ∧
          ((o.map fun (n : Node) => (n v).getD
            AbstractHotStuffView.initNode).get!).lock.isSome = true ∧
          ((o.map fun (n : Node) => (n v).getD
            AbstractHotStuffView.initNode).get!).cvote = true) →
        (o.isSome && (viewNode o.get! v).cvote) = true := by
    intro o hd
    cases o with
    | none => simp at hd
    | some m =>
      simp only [Option.map_some, Option.get!_some] at hd
      simp [viewNode, hd.2.2]
  simp [sends, AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen, ns,
    viewNodes] at hjs
  simp only [commitVoters, Dafny.Seq.gen, List.getElem_ofFn]
  exact key _ hjs

theorem gen_length (n : Nat) (f : Fin n → Bool) :
    (Dafny.Seq.gen n f).length = n := by
  simp [Dafny.Seq.gen]

theorem gen_getElem (n : Nat) (f : Fin n → Bool) (i : Nat)
    (hi : i < (Dafny.Seq.gen n f).length) :
    (Dafny.Seq.gen n f)[i] = f ⟨i, by simpa [gen_length] using hi⟩ := by
  simp [Dafny.Seq.gen]

theorem prepare_commit_intersect (nodes : List (Option Node)) (u v : View)
    (val : ViewValue)
    (hp : AbstractHotStuffView.computePrepareSend (viewNodes nodes u) =
      some val)
    (hc : (AbstractHotStuffView.computeCommitSend
      (viewNodes nodes v)).isSome) :
    ∃ id n, HonestNode nodes id n ∧
      (viewNode n u).pvote.map (·.1) = some val ∧
      (viewNode n v).cvote = true := by
  have hmp := prepareVoters_majority nodes u val hp
  have hmc := commitVoters_majority nodes v hc
  have hlh : (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  have hpl : (prepareVoters nodes u val).length = nodes.length :=
    gen_length _ _
  have hcl : (commitVoters nodes v).length = nodes.length := gen_length _ _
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
      simp only [commitVoters, gen_getElem, Bool.and_eq_true] at hv
      exact hsub i (by omega) hv.1)
    (majority_add hmp hmc)
  simp only [prepareVoters, commitVoters, gen_getElem, Bool.and_eq_true,
    decide_eq_true_eq] at h1 h2
  have hil : i < nodes.length := by omega
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h1.1
  refine ⟨i, n, ?_, ?_, ?_⟩
  · simp only [HonestNode, List.getElem?_eq_getElem hil]
    simpa using hn
  · have := h1.2; simp only [hn, Option.get!_some] at this; exact this
  · have := h2.2; simp only [hn, Option.get!_some] at this; exact this

noncomputable def CheckedCertified {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ c val, privateCheckAny pcall0 codec (interpretPrivate st) c = some val →
    interpretCertified st c.view = AbstractChain.blockOf val

def VotesInvar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n, HonestNode st.nodes id n →
    (∀ u, VoteSoundAt pcall0 codec st u (viewNode n u)) ∧ VotedAboveAt n

theorem witness_of_votes {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hcc : CheckedCertified pcall0 codec st) :
    ∀ v u b, interpretCommitted st v = true → v < u →
      interpretCertified st u = some b →
      ∃ h pb, b.parentView = some h ∧ v ≤ h ∧ h < u ∧
        interpretCertified st h = some pb := by
  intro v u b hcom hlt hb
  unfold interpretCertified at hb
  cases hps : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes u)
    with
  | none => rw [hps] at hb; cases hb
  | some val =>
    rw [hps] at hb
    obtain ⟨id, n, hn, hpv, hcv⟩ :=
      prepare_commit_intersect st.nodes u v val hps hcom
    obtain ⟨hsound, habove⟩ := hv id n hn
    cases hpay : (viewNode n u).pvote with
    | none => rw [hpay] at hpv; cases hpv
    | some vp =>
      obtain ⟨val', pay⟩ := vp
      rw [hpay] at hpv
      simp only [Option.map_some, Option.some.injEq] at hpv
      subst hpv
      obtain ⟨prop, hdec, hval, hext, hpar⟩ := hsound u val' pay hpay
      obtain ⟨prop', c, hdec', hqc, hvc⟩ := habove v u val' pay hlt hcv hpay
      rw [hdec] at hdec'
      cases hdec'
      have hbb : b = prop.block := by
        rw [hval] at hb
        simp [AbstractChain.blockOf, HotStuffBlock.blockOfValue,
          HotStuffBlock.decodeBlock_encodeBlock] at hb
        exact hb.symm
      subst hbb
      rw [hqc] at hext hpar
      simp only [AbstractChain.extendsHighQC, Bool.and_eq_true,
        decide_eq_true_eq] at hext
      obtain ⟨hcu, hpv⟩ := hext
      simp only [AbstractChain.parentOkAt] at hpar
      cases hck : (interpretPrivateCall pcall0 codec).checkAny
          (interpretPrivate st) c with
      | none => simp [hck] at hpar
      | some cv =>
        simp only [hck] at hpar
        cases hbo : AbstractChain.blockOf cv with
        | none => simp [hbo] at hpar
        | some parent =>
          refine ⟨c.view, parent, ?_, hvc, hcu, ?_⟩
          · simpa using hpv
          · have := hcc c cv hck
            rw [this, hbo]

theorem commitsExtended_of_votes {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hcc : CheckedCertified pcall0 codec st) :
    AbstractChain.CommitsExtended (interpretCertified st)
      (interpretCommitted st) :=
  AbstractChain.commitsExtended_of_witness _ _
    (witness_of_votes pcall0 codec st hv hcc)

def ViewsInNodes (nodes : List (Option Node)) (w : View) : Prop :=
  ∀ (i : Nat) (hi : i < nodes.length) (m : Node), nodes[i] = some m →
    (m w).isSome = true

theorem viewNodes_eq_nodesOverNat (nodes : List (Option Node)) (w : View)
    (h : ViewsInNodes nodes w) :
    viewNodes nodes w = ProofBuilder.nodesOverNat nodes w := by
  apply List.ext_getElem
  · simp [viewNodes, ProofBuilder.nodesOverNat, Dafny.Seq.gen]
  · intro i h1 h2
    have hi : i < nodes.length := by simpa [viewNodes] using h1
    simp only [viewNodes, List.getElem_map, ProofBuilder.nodesOverNat,
      Dafny.Seq.gen, List.getElem_ofFn]
    cases hm : nodes[i] with
    | none => simp
    | some m =>
      have hw := h i hi m hm
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hw
      simp [Dafny.IMap.Mem, Dafny.IMap.get, hx]

theorem prepare_voter_exists (nodes : List (Option Node)) (u : View)
    (val : ViewValue)
    (h : AbstractHotStuffView.computePrepareSend (viewNodes nodes u) =
      some val) :
    ∃ id n, HonestNode nodes id n ∧
      (viewNode n u).pvote.map (·.1) = some val := by
  let ns := viewNodes nodes u
  let sends := AbstractHotStuffView.nodesPrepareSends ns
  have hsl : sends.length = ns.length := by
    simp [sends, AbstractHotStuffView.nodesPrepareSends, Dafny.Seq.gen]
  obtain ⟨i, _, _, _, n, hn, hf⟩ :=
    honestMajority_found ns sends hsl
      (fun (n : AbstractHotStuffView.Node) => n.pvote.map (fun x => x.1)) val
      (by unfold AbstractHotStuffView.computePrepareSend at h; exact h)
  simp only [ns, viewNodes, List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨o, ho, hon⟩ := hn
  cases o with
  | none => simp at hon
  | some m =>
    obtain ⟨a, hma, ha⟩ := hon
    cases hma
    refine ⟨i, m, ho, ?_⟩
    simp only [viewNode]; rw [ha]; exact hf

theorem chainWellFormed_of_votes {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hcc : CheckedCertified pcall0 codec st) :
    AbstractChain.ChainWellFormed (interpretCertified st) := by
  intro u b hb
  unfold interpretCertified at hb
  cases hps : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes u)
    with
  | none => rw [hps] at hb; cases hb
  | some val =>
    rw [hps] at hb
    obtain ⟨id, n, hn, hpv⟩ := prepare_voter_exists st.nodes u val hps
    obtain ⟨hsound, _⟩ := hv id n hn
    cases hpay : (viewNode n u).pvote with
    | none => rw [hpay] at hpv; cases hpv
    | some vp =>
      obtain ⟨val', pay⟩ := vp
      rw [hpay] at hpv
      simp only [Option.map_some, Option.some.injEq] at hpv
      subst hpv
      obtain ⟨prop, _, hval, hext, hpar⟩ := hsound u val' pay hpay
      have hbb : b = prop.block := by
        rw [hval] at hb
        simp [AbstractChain.blockOf, HotStuffBlock.blockOfValue,
          HotStuffBlock.decodeBlock_encodeBlock] at hb
        exact hb.symm
      subst hbb
      unfold AbstractChain.ParentOk
      cases hq : prop.highQC with
      | none =>
        rw [hq] at hext
        simp only [AbstractChain.extendsHighQC, Bool.and_eq_true,
          decide_eq_true_eq, Option.isNone_iff_eq_none] at hext
        rw [hext.1]; exact hext.2
      | some c =>
        rw [hq] at hext hpar
        simp only [AbstractChain.extendsHighQC, Bool.and_eq_true,
          decide_eq_true_eq] at hext
        obtain ⟨hcu, hpv⟩ := hext
        have hpv' : prop.block.parentView = some c.view := by simpa using hpv
        rw [hpv']
        simp only [AbstractChain.parentOkAt] at hpar
        cases hck : (interpretPrivateCall pcall0 codec).checkAny
            (interpretPrivate st) c with
        | none => simp [hck] at hpar
        | some cv =>
          simp only [hck] at hpar
          cases hbo : AbstractChain.blockOf cv with
          | none => simp [hbo] at hpar
          | some parent =>
            simp only [hbo, decide_eq_true_eq] at hpar
            refine ⟨hcu, parent, ?_, hpar⟩
            have := hcc c cv hck
            rw [this, hbo]

noncomputable def ViewChecksVoted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ w e, st.extra w = some e →
    let pc := pcallAt pcall0 codec w
    let ns := viewNodes st.nodes w
    (∀ c, (pc.pcertx e.priv c).isSome = true →
      AbstractHotStuffView.computePrepareSend ns = pc.pcertx e.priv c) ∧
    (∀ c, (pc.pccertx e.priv c).isSome = true →
      AbstractHotStuffView.computePrecommitSend ns = pc.pccertx e.priv c) ∧
    (∀ c, (pc.ccertx e.priv c).isSome = true →
      AbstractHotStuffView.computeCommitSend ns = pc.ccertx e.priv c)

def NodeCertsChecked {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n →
    ((viewNode n w).pcommit = true → ∃ e c, st.extra w = some e ∧
      (viewNode n w).pcert = some c ∧
      (pcallAt pcall0 codec w).pcertx e.priv c.1 = some c.2) ∧
    ((viewNode n w).cvote = true → ∃ e c, st.extra w = some e ∧
      (viewNode n w).lock = some c ∧
      (pcallAt pcall0 codec w).pccertx e.priv c.1 = some c.2)

theorem found_node (nodes : List (Option Node)) (w : View)
    (sends : List (Option ViewValue))
    (hsl : sends.length = (viewNodes nodes w).length)
    (f : AbstractHotStuffView.Node → Option ViewValue) (val : ViewValue)
    (h : ifHonest (viewNodes nodes w) (SeqUtil.find
      (SpecLibrary.honestMajorities (Partition.count
        (EnumeratedNetwork.honestNodes (viewNodes nodes w))) sends)) f none =
        some val) :
    ∃ id n, HonestNode nodes id n ∧ f (viewNode n w) = some val := by
  obtain ⟨i, _, _, _, n, hn, hf⟩ :=
    honestMajority_found (viewNodes nodes w) sends hsl f val h
  simp only [viewNodes, List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨o, ho, hon⟩ := hn
  cases o with
  | none => simp at hon
  | some m =>
    obtain ⟨a, hma, ha⟩ := hon
    cases hma
    refine ⟨i, m, ho, ?_⟩
    simp only [viewNode]; rw [ha]; exact hf

theorem prepare_of_precommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) (w : View) (val : ViewValue)
    (h : AbstractHotStuffView.computePrecommitSend (viewNodes st.nodes w) =
      some val) :
    AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w) =
      some val := by
  obtain ⟨id, n, hn, hf⟩ := found_node st.nodes w
    (AbstractHotStuffView.nodesPrecommitSends (viewNodes st.nodes w))
    (by simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen])
    (fun n => if n.pcommit = true then n.pcert.map (·.2) else none) val
    (by unfold AbstractHotStuffView.computePrecommitSend at h; exact h)
  by_cases hpc : (viewNode n w).pcommit = true
  · simp only [hpc, ite_true] at hf
    obtain ⟨e, c, he, hpcert, hck⟩ := (hnc id n w hn).1 hpc
    rw [hpcert] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    have := (hvc w e he).1 c.1 (by rw [hck]; rfl)
    rw [this, hck, hf]
  · simp [hpc] at hf

theorem precommit_of_commit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) (w : View) (val : ViewValue)
    (h : AbstractHotStuffView.computeCommitSend (viewNodes st.nodes w) =
      some val) :
    AbstractHotStuffView.computePrecommitSend (viewNodes st.nodes w) =
      some val := by
  obtain ⟨id, n, hn, hf⟩ := found_node st.nodes w
    (AbstractHotStuffView.nodesCommitSends (viewNodes st.nodes w))
    (by simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen])
    (fun n => if n.cvote = true then n.lock.map (·.2) else none) val
    (by unfold AbstractHotStuffView.computeCommitSend at h; exact h)
  by_cases hcv : (viewNode n w).cvote = true
  · simp only [hcv, ite_true] at hf
    obtain ⟨e, c, he, hlock, hck⟩ := (hnc id n w hn).2 hcv
    rw [hlock] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    have := (hvc w e he).2.1 c.1 (by rw [hck]; rfl)
    rw [this, hck, hf]
  · simp [hcv] at hf

theorem checkedCertified_of_views {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) :
    CheckedCertified pcall0 codec st := by
  intro c val hck
  simp only [privateCheckAny, interpretPrivate, checkAt] at hck
  cases he : st.extra c.view with
  | none => rw [he] at hck; cases hck
  | some e =>
    rw [he] at hck
    have hv := hvc c.view e he
    simp only at hv
    obtain ⟨hp, hpc, hc⟩ := hv
    have hprep : AbstractHotStuffView.computePrepareSend
        (viewNodes st.nodes c.view) = some val := by
      simp only [AbstractHotStuffView.anyCertx, AbstractHotStuffView.firstSome]
        at hck
      cases h1 : (pcallAt pcall0 codec c.view).pcertx e.priv c with
      | some v1 =>
        simp only [h1, Option.some.injEq] at hck
        subst hck
        rw [hp c (by rw [h1]; rfl), h1]
      | none =>
        cases h2 : (pcallAt pcall0 codec c.view).pccertx e.priv c with
        | some v2 =>
          simp only [h1, h2, Option.some.injEq] at hck
          subst hck
          exact prepare_of_precommit pcall0 codec st hvc hnc c.view v2
            (by rw [hpc c (by rw [h2]; rfl), h2])
        | none =>
          simp only [h1, h2] at hck
          exact prepare_of_precommit pcall0 codec st hvc hnc c.view val
            (precommit_of_commit pcall0 codec st hvc hnc c.view val
              (by rw [hc c (by rw [hck]; rfl), hck]))
    simp [interpretCertified, hprep]

theorem majoritiesCertified_of_views {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (hv : VotesInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) :
    AbstractChain.MajoritiesCertified (interpretCertified st)
      (interpretPrecommitted st) (interpretCommitted st) := by
  intro w hw
  have hpre : ∃ val, AbstractHotStuffView.computePrepareSend
      (viewNodes st.nodes w) = some val := by
    rcases hw with hp | hc
    · simp only [interpretPrecommitted] at hp
      obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hp
      exact ⟨val, prepare_of_precommit pcall0 codec st hvc hnc w val hval⟩
    · simp only [interpretCommitted] at hc
      obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨val, prepare_of_precommit pcall0 codec st hvc hnc w val
        (precommit_of_commit pcall0 codec st hvc hnc w val hval)⟩
  obtain ⟨val, hps⟩ := hpre
  obtain ⟨id, n, hn, hpv⟩ := prepare_voter_exists st.nodes w val hps
  obtain ⟨hsound, _⟩ := hv id n hn
  cases hpay : (viewNode n w).pvote with
  | none => rw [hpay] at hpv; cases hpv
  | some vp =>
    obtain ⟨val', pay⟩ := vp
    rw [hpay] at hpv
    simp only [Option.map_some, Option.some.injEq] at hpv
    subst hpv
    obtain ⟨prop, _, hval, _, _⟩ := hsound w val' pay hpay
    simp [interpretCertified, hps, hval, AbstractChain.blockOf,
      HotStuffBlock.blockOfValue, HotStuffBlock.decodeBlock_encodeBlock]

theorem chainInvar_of_views {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) : ChainInvar st :=
  have hcc := checkedCertified_of_views pcall0 codec st hvc hnc
  ⟨chainWellFormed_of_votes pcall0 codec st hv hcc,
    commitsExtended_of_votes pcall0 codec st hv hcc,
    majoritiesCertified_of_views pcall0 codec st hv hvc hnc⟩

end ChainRestriction
