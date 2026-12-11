import Lib4H.Chain.ContextLink
import Lib4H.Chain.VotedAbove
import Lib4H.HotStuff.BlockCodec
import Lib4H.Chain.EdgeInit
import Lib4H.HotStuffView.CommitCert

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem msgView_decodes {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) :
    ∀ msg w, (interpretPrivateCall pcall0 codec).msgView msg = some w →
      ∃ m, codec.dec msg = some m := by
  intro msg w h
  simp only [interpretPrivateCall, Option.map_eq_some_iff] at h
  obtain ⟨m, hm, -⟩ := h
  exact ⟨m, hm⟩

def stAt {P : Type} (st : State P) (w : View)
    (e : AbstractHotStuffView.ExtraState P) : AbstractHotStuffView.State P :=
  ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes w⟩

noncomputable def istate {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) : AbstractChain.State (Private P) :=
  ProofBuilder.semiInterpretStateExtra codec (fun _ => interpretExtra)
    (fun _ _ _ => interpretNode) st

abbrev ChildQueryValid {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) : Prop :=
  ProofBuilder.TreeOverNatQueryValid
    (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
    crypto codec pcall0 st id evt qy

theorem viewQV {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy) (w : View) :
    ∃ e, st.extra w = some e ∧
      AbstractHotStuffView.QueryValidHelper (pcallAt pcall0 codec w)
        (JoinProgram.codecAt codec w) (stAt st w e) id
        (JoinProgram.eventFor w codec.dec evt) (qy.fn w) := by
  obtain ⟨hm, hq⟩ := h w
  exact ⟨Dafny.IMap.get st.extra w hm, Dafny.IMap.get_eq _ _ hm, hq.1⟩

theorem viewLQ {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy) (w : View) :
    ∃ e, st.extra w = some e ∧
      AbstractHotStuffView.LeaderQuiet (pcallAt pcall0 codec w)
        (stAt st w e) := by
  obtain ⟨hm, hq⟩ := h w
  exact ⟨Dafny.IMap.get st.extra w hm, Dafny.IMap.get_eq _ _ hm, hq.2⟩

theorem checkAny_agrees {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (cert : ValueCertificate) :
    (ChainImplementation.checkAny qy cert).get () =
      privateCheckAny pcall0 codec (interpretPrivate st) cert := by
  obtain ⟨e, he, hq⟩ := viewQV h cert.view
  obtain ⟨-, -, hcs, -⟩ := hq
  simp only [ChainImplementation.checkAny, privateCheckAny, checkAt,
    interpretPrivate, he]
  exact (hcs cert).1

theorem checkCommit_agrees {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (cert : ValueCertificate) :
    ((qy.fn cert.view).checkCommitCertificate cert).get () =
      privateCheckPhase pcall0 codec (·.ccertx) (interpretPrivate st) cert := by
  obtain ⟨e, he, hq⟩ := viewQV h cert.view
  obtain ⟨-, -, -, hccs, -⟩ := hq
  simp only [privateCheckPhase, checkAt, interpretPrivate, he]
  exact (hccs cert).1

def ViewChangeLocalized {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (qy : Query) : Prop :=
  ∀ w e p, st.extra w = some e →
    AbstractHotStuffView.CheckViewProofLocalizesAt
      (routedAt pcall0 codec (interpretPrivate st))
      (routedAt pcall0 codec (interpretPrivate st))
      (fun c => RuntimeLibrary.FutureOption.of fun () =>
        routedAt pcall0 codec (interpretPrivate st) c)
      ((qy.fn w).checkViewChangeCertificate (ChainImplementation.certReads qy w)
        p ())
      ((pcallAt pcall0 codec w).vcertx e.priv
        (routedAt pcall0 codec (interpretPrivate st)) p)

theorem viewChange_localized {M P : Type} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P} {qy : Query}
    (hl : ViewChangeLocalized pcall0 codec st qy) (w : View)
    (e : AbstractHotStuffView.ExtraState P) (p : ViewProof)
    (he : st.extra w = some e) :
    let res := (qy.fn w).checkViewChangeCertificate
      (ChainImplementation.certReads qy w) p ()
    let pcx := (pcallAt pcall0 codec w).vcertx e.priv
      (routedAt pcall0 codec (interpretPrivate st)) p
    res = privateHighQCOf pcall0 codec (interpretPrivate st) w p ∧
    (res.isSome = true → pcx.isSome = true ∧ pcx.get! = res.get!.map (·.1)) ∧
    (∀ c v, res = some (some (c, v)) →
      routedAt pcall0 codec (interpretPrivate st) c = some v) := by
  intro res pcx
  have h := hl w e p he (fun _ => rfl)
  change (pcx.isSome = true ↔ res.isSome = true) ∧ (pcx.isSome = true →
    (pcx.get!.isNone = true → res.get!.isNone = true) ∧
    (pcx.get!.isSome = true → res.get!.isSome = true ∧
      res.get!.get!.1 = pcx.get!.get! ∧
      some res.get!.get!.2 =
        routedAt pcall0 codec (interpretPrivate st) pcx.get!.get!)) at h
  have hph : privateHighQCOf pcall0 codec (interpretPrivate st) w p =
      pcx.map fun oc => oc.bind fun c =>
        (routedAt pcall0 codec (interpretPrivate st) c).map fun v => (c, v) := by
    simp only [privateHighQCOf, interpretPrivate, he, pcx, routedAt]
  rw [hph]
  obtain ⟨h1, h2⟩ := h
  revert h1 h2
  generalize res = r
  generalize pcx = q
  intro h1 h2
  rcases q with _ | (_ | c) <;> rcases r with _ | (_ | ⟨c', v⟩) <;>
    simp_all

theorem checkEntry_agrees {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hl : ViewChangeLocalized pcall0 codec st qy) (w : View) (p : ViewProof) :
    (ChainImplementation.checkEntry qy w p).force () =
      privateCheckEntry pcall0 codec (interpretPrivate st) w p := by
  unfold ChainImplementation.checkEntry privateCheckEntry
  cases hd : HotStuffBlock.decodeEntry p with
  | none => rfl
  | some ep =>
    cases ep with
    | genesis => rfl
    | viewChange vc =>
      by_cases hw : w = 0
      · simp [hw, RuntimeLibrary.futureFalse]
      · obtain ⟨e, he, -⟩ := viewQV h (w-1)
        have := (viewChange_localized hl (w-1) e vc he).1
        simp only [hw, if_false, RuntimeLibrary.futureOptionBool, ne_eq,
          not_false_eq_true, decide_true, Bool.true_and]
        rw [← this]
    | commit c =>
      have hc := checkCommit_agrees h c
      by_cases hw : w = 0
      · simp [hw, RuntimeLibrary.futureFalse]
      · by_cases hv : c.view = w - 1
        · simp only [hw, hv, decide_false, ne_eq, not_true_eq_false,
            Bool.or_self, Bool.false_eq_true, if_false,
            ChainImplementation.checkEntryCommit,
            RuntimeLibrary.futureOptionBool, not_false_eq_true, decide_true,
            Bool.true_and]
          rw [← hv, ← hc]
        · simp [hw, hv, RuntimeLibrary.futureFalse]

theorem parentOk_agrees {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (b : AbstractChain.Block) (hc : Option ValueCertificate) :
    ChainImplementation.parentOk qy b hc =
      AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) b hc := by
  cases hc with
  | none => rfl
  | some c =>
    have := checkAny_agrees h c
    simp only [ChainImplementation.parentOk, AbstractChain.parentOkAt,
      interpretPrivateCall, AbstractChain.blockOf]
    change (match (ChainImplementation.checkAny qy c).get () with
      | none => false
      | some v => match HotStuffBlock.blockOfValue v with
        | none => false
        | some parent => decide (b.height = parent.height + 1)) = _
    rw [this]
    rfl

theorem extendsHighQC_eq :
    AbstractChain.extendsHighQC = ChainImplementation.extendsHighQC := by
  funext w b hc; cases hc <;> rfl

theorem unseal_eq {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hl : ViewChangeLocalized pcall0 codec st qy) (r : ChainAPI.Reads)
    (w : View) :
    AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r w = ChainImplementation.unsealProposal r qy w := by
  funext pay
  simp only [AbstractChain.unsealAt, ChainImplementation.unsealProposal,
    extendsHighQC_eq]
  cases HotStuffBlock.decodeProposal pay with
  | none => rfl
  | some p =>
    simp only
    split_ifs
    · rfl
    · cases p.block.request with
      | none => rfl
      | some rq =>
        simp only
        apply RuntimeLibrary.FutureOption.ext
        funext u
        cases u
        simp only [parentOk_agrees h, checkEntry_agrees h hl]
        rfl

theorem earlier_eq {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy) (w : View) :
    earlierAt pcall0 codec (interpretPrivate st) w =
      ChainImplementation.checkEarlier qy w := by
  funext c
  apply RuntimeLibrary.FutureOption.ext
  funext u
  simp only [earlierAt, ChainImplementation.checkEarlier,
    RuntimeLibrary.FutureOption.get_of]
  split_ifs
  · rfl
  · exact (checkAny_agrees h c).symm

theorem entryFuture_eq {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hl : ViewChangeLocalized pcall0 codec st qy) (w : View) :
    (fun p => Runtime.Future.of fun () =>
      privateCheckEntry pcall0 codec (interpretPrivate st) w p) =
      ChainImplementation.checkEntry qy w := by
  funext p
  apply Runtime.Future.ext
  funext u
  cases u
  exact (checkEntry_agrees h hl w p).symm

theorem nodesOverNat_eq {P : Type} {st : State P} (hlive : LiveViews st)
    (w : View) :
    ProofBuilder.nodesOverNat st.nodes w = viewNodes st.nodes w :=
  (viewNodes_eq_nodesOverNat st.nodes w (hlive w).2).symm

theorem viewChecksVoted {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) : ViewChecksVoted pcall0 codec st := by
  intro w e he
  obtain ⟨e', he', hq⟩ := viewQV h w
  rw [he] at he'; cases he'
  obtain ⟨-, -, -, hccs, ⟨hp, hpc⟩, -⟩ := hq
  have hn := nodesOverNat_eq hlive w
  simp only [stAt, hn] at hp hpc hccs
  refine ⟨hp, hpc, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := hccs c
  rw [h1] at h2
  exact (h2 hc).2.2

theorem prepareSend_of_checkAny {M P : Type} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P}
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) (c : ValueCertificate)
    (val : ViewValue)
    (hck : privateCheckAny pcall0 codec (interpretPrivate st) c = some val) :
    AbstractHotStuffView.computePrepareSend (viewNodes st.nodes c.view) =
      some val := by
  simp only [privateCheckAny, interpretPrivate, checkAt] at hck
  cases he : st.extra c.view with
  | none => rw [he] at hck; cases hck
  | some e =>
    rw [he] at hck
    obtain ⟨hp, hpc, hc⟩ := hvc c.view e he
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

theorem prepareSend_block {M P : Type} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P}
    (hv : VotesInvar pcall0 codec st) (w : View) (val : ViewValue)
    (hps : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w) =
      some val) :
    (AbstractChain.blockOf val).isSome = true := by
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
    simp [hval, AbstractChain.blockOf, HotStuffBlock.blockOfValue,
      HotStuffBlock.decodeBlock_encodeBlock]

theorem certified_of_checkAny {M P : Type} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P}
    (hv : VotesInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) (c : ValueCertificate)
    (val : ViewValue)
    (hck : privateCheckAny pcall0 codec (interpretPrivate st) c = some val) :
    (AbstractChain.blockOf val).isSome = true ∧
      interpretCertified st c.view = AbstractChain.blockOf val := by
  have hps := prepareSend_of_checkAny hvc hnc c val hck
  exact ⟨prepareSend_block hv c.view val hps, by
    simp [interpretCertified, hps]⟩

@[simp] theorem istate_extra {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) : (istate codec st).extra = interpretExtra st := rfl

theorem istate_nodes {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) :
    (istate codec st).nodes = st.nodes.map (Option.map interpretNode) := by
  apply List.ext_getElem
  · simp [istate, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.gen]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa using h2
    simp only [istate, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.gen, List.getElem_ofFn,
      List.getElem_map]
    cases st.nodes[i]'hi <;> rfl

theorem checkAnySecure {M P : Type} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P}
    (hv : VotesInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) :
    AbstractChain.CheckAnySecure (interpretPrivateCall pcall0 codec)
      (istate codec st) := by
  have phase : ∀ c val e, st.extra c.view = some e →
      (AbstractHotStuffView.computePrepareSend (viewNodes st.nodes c.view) =
        some val) →
      ((pcallAt pcall0 codec c.view).pcertx e.priv c = none ∨
        (pcallAt pcall0 codec c.view).pcertx e.priv c = some val) ∧
      ((pcallAt pcall0 codec c.view).pccertx e.priv c = none ∨
        (pcallAt pcall0 codec c.view).pccertx e.priv c = some val) := by
    intro c val e he hps
    obtain ⟨hp, hpc, -⟩ := hvc c.view e he
    refine ⟨?_, ?_⟩
    · cases h1 : (pcallAt pcall0 codec c.view).pcertx e.priv c with
      | none => exact Or.inl rfl
      | some v =>
        have := hp c (by rw [h1]; rfl)
        rw [h1, hps] at this
        exact Or.inr this.symm
    · cases h1 : (pcallAt pcall0 codec c.view).pccertx e.priv c with
      | none => exact Or.inl rfl
      | some v =>
        have h2 := hpc c (by rw [h1]; rfl)
        rw [h1] at h2
        have := prepare_of_precommit pcall0 codec st hvc hnc c.view v h2
        rw [hps] at this
        exact Or.inr this.symm
  refine ⟨fun c val hck => ?_, fun c val hck => ?_, fun c val hck => ?_,
    fun c val hck => ?_⟩
  · exact certified_of_checkAny hv hvc hnc c val hck
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckPhase, privateCheckAny, checkAt, interpretPrivate] at hck ⊢
    cases he : st.extra c.view with
    | none => rw [he] at hck; cases hck
    | some e =>
      rw [he] at hck
      simp only at hck
      simp [AbstractHotStuffView.anyCertx, AbstractHotStuffView.firstSome, hck]
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckPhase, privateCheckAny, checkAt, interpretPrivate] at hck ⊢
    cases he : st.extra c.view with
    | none => rw [he] at hck; cases hck
    | some e =>
      rw [he] at hck
      simp only at hck
      obtain ⟨-, hpc, -⟩ := hvc c.view e he
      have hpcs := hpc c (by rw [hck]; rfl)
      rw [hck] at hpcs
      have hps := prepare_of_precommit pcall0 codec st hvc hnc c.view val hpcs
      obtain ⟨h1, -⟩ := phase c val e he hps
      refine ⟨?_, by simp [interpretPrecommitted, hpcs]⟩
      rcases h1 with h1 | h1 <;>
        simp [AbstractHotStuffView.anyCertx, AbstractHotStuffView.firstSome,
          h1, hck]
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckPhase, privateCheckAny, checkAt, interpretPrivate] at hck ⊢
    cases he : st.extra c.view with
    | none => rw [he] at hck; cases hck
    | some e =>
      rw [he] at hck
      simp only at hck
      obtain ⟨-, -, hc⟩ := hvc c.view e he
      have hcs := hc c (by rw [hck]; rfl)
      rw [hck] at hcs
      have hpcs := precommit_of_commit pcall0 codec st hvc hnc c.view val hcs
      have hps := prepare_of_precommit pcall0 codec st hvc hnc c.view val hpcs
      obtain ⟨h1, h2⟩ := phase c val e he hps
      refine ⟨?_, by simp [interpretCommitted, hcs]⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp [AbstractHotStuffView.anyCertx, AbstractHotStuffView.firstSome,
          h1, h2, hck]

theorem sendFresh_iff (x : Option AbstractChain.QC)
    (pc : Option ValueCertificate) :
    AbstractHotStuffView.SendFresh x pc ↔
      (match x, pc with
        | none, _ => True
        | some _, none => False
        | some x, some c => x.1.view ≤ c.view) := by
  rcases x with _ | x <;> rcases pc with _ | c <;>
    simp [AbstractHotStuffView.SendFresh]

theorem honest_map_interpret {P : Type} (st : State P) :
    EnumeratedNetwork.honestNodes (st.nodes.map (Option.map interpretNode)) =
      EnumeratedNetwork.honestNodes st.nodes := by
  simp [EnumeratedNetwork.honestNodes, List.map_map, Function.comp_def]

theorem freshPayload_iff {P : Type} (st : State P) (w : View)
    (pc : Option ValueCertificate) :
    AbstractChain.FreshPayload (st.nodes.map (Option.map interpretNode)) w pc ↔
      AbstractHotStuffView.NodesSendsFresh (viewNodes st.nodes w) pc := by
  unfold AbstractChain.FreshPayload AbstractHotStuffView.NodesSendsFresh
    AbstractHotStuffView.sendFreshPartition
  simp only [AbstractChain.seqHonest, AbstractHotStuffView.seqHonest,
    honest_map_interpret, honestNodes_viewNodes]
  apply Iff.of_eq
  congr 3
  apply List.ext_getElem
  · simp [Dafny.Seq.gen, viewNodes]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa [Dafny.Seq.gen] using h1
    simp only [Dafny.Seq.gen, List.getElem_ofFn, Fin.getElem_fin,
      List.getElem_map, viewNodes]
    cases st.nodes[i]'hi with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Option.isSome_some, Option.get!_some,
        Bool.true_and, interpretNode, interpretViewNode, viewNode]
      congr 1
      exact decide_eq_decide.mpr (sendFresh_iff _ _).symm

theorem majorityLeft_of_fresh {P : Type} (st : State P) (w : View)
    (pc : Option ValueCertificate)
    (h : AbstractHotStuffView.NodesSendsFresh (viewNodes st.nodes w) pc) :
    AbstractChain.MajorityLeft (st.nodes.map (Option.map interpretNode)) w := by
  have hf := (freshPayload_iff st w pc).mpr h
  unfold AbstractChain.FreshPayload at hf
  unfold AbstractChain.MajorityLeft
  refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) hf
  rw [Partition.sub_iff]
  refine ⟨by simp [Dafny.Seq.gen], fun i h1 h2 hi => ?_⟩
  simp only [Dafny.Seq.gen, List.getElem_ofFn, Bool.and_eq_true] at hi ⊢
  exact hi.1

theorem fresh_of_vcertx {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (w : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e) (pcertx : ValueCertificate → Option ViewValue)
    (p : ViewProof)
    (hs : ((pcallAt pcall0 codec w).vcertx e.priv pcertx p).isSome = true) :
    AbstractHotStuffView.NodesSendsFresh (viewNodes st.nodes w)
      ((pcallAt pcall0 codec w).vcertx e.priv pcertx p).get! := by
  obtain ⟨e', he', hq⟩ := viewQV h w
  rw [he] at he'; cases he'
  obtain ⟨-, ⟨-, hsec⟩, -⟩ := hq
  have := hsec p pcertx hs
  simpa [stAt, nodesOverNat_eq hlive w] using this

theorem checkEntrySecure {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hvc : ViewChecksVoted pcall0 codec st) :
    AbstractChain.CheckEntrySecure (interpretPrivateCall pcall0 codec)
      (istate codec st) := by
  refine ⟨fun w p hp => ?_, ?_, fun c hc => ?_, fun w p c hp hd => ?_⟩
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckEntry] at hp
    unfold AbstractChain.EntryJustified
    cases hd : HotStuffBlock.decodeEntry p with
    | none => rw [hd] at hp; cases hp
    | some ep =>
      rw [hd] at hp
      cases ep with
      | genesis => simpa using hp
      | viewChange vc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨hw, hs⟩ := hp
        refine ⟨Nat.one_le_iff_ne_zero.mpr (by simpa using hw), ?_⟩
        simp only [privateHighQCOf, interpretPrivate] at hs
        cases he : st.extra (w-1) with
        | none => rw [he] at hs; cases hs
        | some e =>
          rw [he] at hs
          simp only [Option.isSome_map] at hs
          rw [istate_nodes]
          exact majorityLeft_of_fresh st (w-1) _
            (fresh_of_vcertx h hlive (w-1) e he _ vc hs)
      | commit c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨hw, hv⟩, hs⟩ := hp
        refine ⟨Nat.one_le_iff_ne_zero.mpr (by simpa using hw), hv, ?_⟩
        simp only [istate_extra, interpretExtra, interpretCommitted]
        simp only [privateCheckPhase, checkAt, interpretPrivate] at hs
        rw [← hv]
        cases he : st.extra c.view with
        | none => rw [he] at hs; cases hs
        | some e =>
          rw [he] at hs
          simp only at hs
          rw [(hvc c.view e he).2.2 c hs]
          exact hs
  · simp [interpretPrivateCall, privateCheckEntry,
      HotStuffBlock.decodeEntry_entryGenesis]
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckEntry, HotStuffBlock.decodeEntry_entryCommit]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, decide_true, Nat.add_sub_cancel, Bool.true_and]
    exact hc
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckEntry, hd, Bool.and_eq_true] at hp ⊢
    exact hp.2

theorem highQCOfOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy) :
    AbstractChain.HighQCOfOk (interpretPrivateCall pcall0 codec)
      (istate codec st) (ChainImplementation.highQCOf qy) := by
  have heqA : ∀ w p, ChainImplementation.highQCOf qy w p () =
      (interpretPrivateCall pcall0 codec).highQCOf (istate codec st).extra.priv w p :=
    fun w p => by
      obtain ⟨e, he, -⟩ := viewQV h w
      exact (viewChange_localized hl w e p he).1
  refine ⟨?_, fun w p vc hc hd => ?_⟩
  swap
  · rw [heqA]
    simp only [interpretPrivateCall, privateCheckEntry, hd, Bool.and_eq_true] at hc ⊢
    exact hc.2
  intro w p
  obtain ⟨e, he, -⟩ := viewQV h w
  obtain ⟨heq, hsome, hpay⟩ := viewChange_localized hl w e p he
  refine ⟨heq, fun hs => ⟨?_, ?_, fun c val hcv => ?_⟩⟩
  · simp only [interpretPrivateCall, istate_extra, interpretExtra,
      privateCheckEntry, HotStuffBlock.decodeEntry_entryViewChange,
      Nat.add_sub_cancel]
    simp only [ChainImplementation.highQCOf] at hs
    rw [heq] at hs
    simp [hs]
  · obtain ⟨hpx, hget⟩ := hsome hs
    rw [istate_nodes, freshPayload_iff]
    simp only [ChainImplementation.highQCOf]
    rw [← hget]
    exact fresh_of_vcertx h hlive w e he _ p hpx
  · exact hpay c val hcv

def ViewParams {P : Type} (st : State P) : Prop :=
  ∀ w e, st.extra w = some e → e.params.view = w

theorem viewNode_honest {P : Type} {st : State P} (hlive : LiveViews st)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) (w : View) :
    HonestNode (ProofBuilder.nodesOverNat st.nodes w) id (viewNode n w) := by
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : st.nodes[id] = some n := by
    have hn' : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at hn'; simpa using hn'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hlive w).2 id hid n hget)
  have : viewNode n w = x := by simp [viewNode, hx]
  rw [this]
  exact honestNode_nodesOverNat st.nodes id n w x hn hx

theorem viewNodeQV {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) {n : Node} (hn : HonestNode st.nodes id n)
    (w : View) :
    ∃ e, st.extra w = some e ∧
      AbstractHotStuffView.QueryValidHelper (pcallAt pcall0 codec w)
        (JoinProgram.codecAt codec w) (stAt st w e) id
        (JoinProgram.eventFor w codec.dec evt) (qy.fn w) ∧
      let pc := pcallAt pcall0 codec w
      let cw := JoinProgram.codecAt codec w
      let sw := stAt st w e
      let ew := JoinProgram.eventFor w codec.dec evt
      let q := qy.fn w
      let nv := viewNode n w
      AbstractHotStuffView.NowCommitOk pc cw sw id ew nv q.nowCommit ∧
      AbstractHotStuffView.NowPhaseOk sw (pc.pcertx e.priv)
        (AbstractHotStuffView.computePrepareSend sw.nodes) q.nowPrepare ∧
      AbstractHotStuffView.NowPhaseOk sw (pc.pccertx e.priv)
        (AbstractHotStuffView.computePrecommitSend sw.nodes) q.nowPrecommit ∧
      (q.timedOut () = nv.vcsent) ∧
      AbstractHotStuffView.NowEnterViewOk ew q.nowEnterView ∧
      AbstractHotStuffView.NowProposalOk ew q.nowProposal ∧
      AbstractHotStuffView.NowProposalExact pc sw.extra.priv id ew q.nowProposal ∧
      AbstractHotStuffView.NowViewChangeCertificateOk pc cw sw id ew nv
        q.nowViewChangeCertificate ∧
      AbstractHotStuffView.NowPhaseComplete (fun r =>
        AbstractHotStuffView.PrecommitReceiveTransitionOk cw pc
          (AbstractHotStuffView.proxy sw nv) id ew r.unseal_) q.nowPrecommit ∧
      AbstractHotStuffView.NowPhaseComplete (fun r =>
        AbstractHotStuffView.PrepareReceiveTransitionOk cw pc
          (AbstractHotStuffView.proxy sw nv) id ew r.unseal_) q.nowPrepare ∧
      AbstractHotStuffView.NowEnterViewComplete pc sw nv id ew q.nowEnterView ∧
      AbstractHotStuffView.NowEnterViewExact pc sw nv id ew q.nowEnterView ∧
      AbstractHotStuffView.NowPrecommitStores pc cw sw nv id ew q.nowPrecommit
    := by
  obtain ⟨e, he, hq⟩ := viewQV h w
  exact ⟨e, he, hq, hq.1 _ (viewNode_honest hlive hn w)⟩

theorem msg_cases {M : Type} (codec : Codec.Bytes (View × M)) (evt : Event) :
    (ChainImplementation.messageView codec evt = none ∧
      ∀ msg sigs, evt = .message msg sigs → codec.dec msg = none) ∨
    ∃ msg sigs v m, evt = .message msg sigs ∧ codec.dec msg = some (v, m) := by
  cases evt with
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none =>
      left
      refine ⟨by simp [ChainImplementation.messageView, hd], ?_⟩
      intro msg' sigs' he; cases he; exact hd
    | some vm => right; exact ⟨msg, sigs, vm.1, vm.2, rfl, hd⟩
  | _ => left; exact ⟨rfl, by intro _ _ he; cases he⟩

theorem eventFor_msg {M : Type} {codec : Codec.Bytes (View × M)}
    {msg : Runtime.Message} {sigs : List Signature} {v : View} {m : M}
    (hd : codec.dec msg = some (v, m)) :
    JoinProgram.eventFor v codec.dec (.message msg sigs) = .message msg sigs :=
  by simp [JoinProgram.eventFor, hd]

theorem codecAt_dec {M : Type} {codec : Codec.Bytes (View × M)}
    {msg : Runtime.Message} {v : View} {m : M}
    (hd : codec.dec msg = some (v, m)) :
    ((JoinProgram.codecAt codec v).dec msg).isSome = true := by
  simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd]

theorem send_of_anyCertx {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy) (w : View)
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (c : ValueCertificate)
    (hc : (AbstractHotStuffView.anyCertx (pcallAt pcall0 codec w) e.priv
      c).isSome = true) :
    e.send.isSome = true := by
  obtain ⟨e', he', hq⟩ := viewQV h w
  rw [he] at he'; cases he'
  obtain ⟨-, -, hcs, -⟩ := hq
  obtain ⟨h1, h2⟩ := hcs c
  rw [h1] at h2
  have := (h2 hc).2
  cases hsd : e.send with
  | some _ => rfl
  | none =>
    simp only [stAt, hsd, Option.isSome_none, Bool.false_eq_true, if_false]
      at this
    rw [this] at hc; cases hc

theorem nowPrepareOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    (hpv : ViewParams st) (hv : VotesInvar pcall0 codec st)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowPhaseOk (interpretPrivateCall pcall0 codec)
      (istate codec st) (interpretNode n) evt
      (interpretPrivateCall pcall0 codec).checkPrepare
      (fun w => ((istate codec st).extra.certified w).isSome = true)
      (fun r vn w => AbstractChain.PrepareStep (interpretPrivateCall pcall0 codec)
        (istate codec st).extra.priv r vn id evt w)
      (ChainImplementation.nowPrepare codec evt qy) := by
  intro r
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · refine ⟨fun w hs => ?_, fun w c val hs => ?_⟩
    · exfalso
      obtain ⟨-, hs⟩ := hs
      simp only [AbstractChain.phaseCert] at hs
      split at hs
      · rename_i msg sigs
        simp [interpretPrivateCall, hnm msg sigs rfl] at hs
      · cases hs
    · simp [ChainImplementation.nowPrepare, hmv] at hs
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  obtain ⟨e, he, hq, -, hph, -, -, -, -, -, -, -, hcomp, -⟩ :=
    viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at hcomp
  have hvc := viewChecksVoted h hlive
  refine ⟨fun w hs => ?_, fun w c val hs => ?_⟩
  · obtain ⟨hnone, hs⟩ := hs
    simp only [AbstractChain.phaseCert] at hs
    by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
    · rw [hmv] at hw; cases hw
      rw [if_pos hmv] at hs
      cases hqc : (interpretPrivateCall pcall0 codec).prepare v
          (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
            (istate codec st).extra.priv r v)
          (istate codec st).extra.priv id msg sigs with
      | none => rw [hqc] at hs; cases hs
      | some qc =>
        rw [hqc] at hs
        simp only at hs
        obtain hck : (interpretPrivateCall pcall0 codec).checkPrepare
              (istate codec st).extra.priv { qc.1 with view := v } =
              some qc.2 := by
          split_ifs at hs with hok
          · exact hok
          · simp at hs
        simp only [interpretPrivateCall, istate_extra, interpretExtra,
          privateCheckPhase, checkAt, interpretPrivate, he] at hck
        rw [show (istate codec st).extra.priv = interpretPrivate st from rfl,
          unseal_eq h hl] at hqc
        simp only [interpretPrivateCall, privatePhase, interpretPrivate, he]
          at hqc
        have hsend := send_of_anyCertx h v e he { qc.1 with view := v } (by
          simp [AbstractHotStuffView.anyCertx, AbstractHotStuffView.firstSome,
            hck])
        have hps := (hvc v e he).1 { qc.1 with view := v } (by rw [hck]; rfl)
        rw [hck] at hps
        have hrecv := hcomp (ChainImplementation.viewReads r qy v) (by
          refine ⟨codecAt_dec hd, hsend, ?_, ?_, ?_, ?_⟩
          · simpa [interpretNode, interpretViewNode,
              AbstractHotStuffView.proxy] using hnone
          · simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
              stAt, nodesOverNat_eq hlive v, hps]
          · simp [ChainImplementation.viewReads, hqc,
              AbstractHotStuffView.proxy, stAt]
          · simp [ChainImplementation.viewReads, hqc,
              AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
              stAt, nodesOverNat_eq hlive v, hps])
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hrecv
        simp [ChainImplementation.nowPrepare, ChainImplementation.messageView,
          hd, hx]
    · rw [if_neg hw] at hs; cases hs
  · simp only [ChainImplementation.nowPrepare, ChainImplementation.messageView,
      hd, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hs
    obtain ⟨⟨c', val'⟩, hx, hxe⟩ := hs
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hw, hc, hval⟩ := hxe
    subst hw; subst hc; subst hval
    obtain ⟨hsend, hval, hmaj, hview, hck⟩ :=
      hph (ChainImplementation.viewReads r qy v) (by rw [hx]; rfl)
    rw [hx] at hval hmaj hview hck
    simp only [Option.get!_some] at hval hmaj hview hck
    simp only [stAt, nodesOverNat_eq hlive v] at hmaj hview
    have hcv : c'.view = v := by rw [hview, hpv v e he]
    have hblk := prepareSend_block hv v val' hmaj
    refine ⟨by simp [AbstractChain.msgViewOf, hmv], hcv, ?_, ?_, hblk, ?_⟩
    · simp [interpretPrivateCall, privateCheckPhase, checkAt, interpretExtra,
        interpretPrivate, hcv, he, hck]
    · simp [interpretExtra, interpretCertified, hmaj, hblk]
    · simp [interpretExtra, interpretCertified, hmaj]

theorem nowPrecommitOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    (hpv : ViewParams st) (hv : VotesInvar pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowPhaseOk (interpretPrivateCall pcall0 codec)
      (istate codec st) (interpretNode n) evt
      (interpretPrivateCall pcall0 codec).checkPrecommit
      (fun w => (istate codec st).extra.precommitted w = true)
      (fun r vn w => AbstractChain.PrecommitStep (interpretPrivateCall pcall0 codec)
        (istate codec st).extra r vn id evt w)
      (ChainImplementation.nowPrecommit codec evt qy) := by
  intro r
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · refine ⟨fun w hs => ?_, fun w c val hs => ?_⟩
    · exfalso
      obtain ⟨-, -, -, -, qc0, hs0, -⟩ := hs
      have hs := congrArg Option.isSome hs0
      simp only [Option.isSome_some] at hs
      simp only [AbstractChain.phaseCert] at hs
      split at hs
      · rename_i msg sigs
        simp [interpretPrivateCall, hnm msg sigs rfl] at hs
      · cases hs
    · simp [ChainImplementation.nowPrecommit, hmv] at hs
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  obtain ⟨e, he, hq, -, -, hph, -, -, -, -, -, hcomp, -, -⟩ :=
    viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at hcomp
  have hvc := viewChecksVoted h hlive
  refine ⟨fun w hs => ?_, fun w c val hs => ?_⟩
  · obtain ⟨hnone, -, -, -, qc0, hs0, -⟩ := hs
    have hs := congrArg Option.isSome hs0
    simp only [Option.isSome_some] at hs
    simp only [AbstractChain.phaseCert] at hs
    by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
    · rw [hmv] at hw; cases hw
      rw [if_pos hmv] at hs
      cases hqc : (interpretPrivateCall pcall0 codec).precommit v
          (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
            (istate codec st).extra.priv r v)
          (istate codec st).extra.priv id msg sigs with
      | none => rw [hqc] at hs; cases hs
      | some qc =>
        rw [hqc] at hs
        simp only at hs
        obtain hck : (interpretPrivateCall pcall0 codec).checkPrecommit
              (istate codec st).extra.priv { qc.1 with view := v } =
              some qc.2 := by
          split_ifs at hs with hok
          · exact hok
          · simp at hs
        simp only [interpretPrivateCall, istate_extra, interpretExtra,
          privateCheckPhase, checkAt, interpretPrivate, he] at hck
        rw [show (istate codec st).extra.priv = interpretPrivate st from rfl,
          unseal_eq h hl] at hqc
        simp only [interpretPrivateCall, privatePhase, interpretPrivate, he]
          at hqc
        have hsend := send_of_anyCertx h v e he { qc.1 with view := v } (by
          cases hpx : (pcallAt pcall0 codec v).pcertx e.priv { qc.1 with view := v } <;>
            simp [AbstractHotStuffView.anyCertx, AbstractHotStuffView.firstSome,
              hpx, hck])
        have hps := (hvc v e he).2.1 { qc.1 with view := v } (by rw [hck]; rfl)
        rw [hck] at hps
        have hrecv := hcomp (ChainImplementation.viewReads r qy v) (by
          refine ⟨codecAt_dec hd, hsend, ?_, ?_, ?_, ?_⟩
          · simpa [interpretNode, interpretViewNode,
              AbstractHotStuffView.proxy] using hnone
          · simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
              stAt, nodesOverNat_eq hlive v, hps]
          · simp [ChainImplementation.viewReads, hqc,
              AbstractHotStuffView.proxy, stAt]
          · simp [ChainImplementation.viewReads, hqc,
              AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
              stAt, nodesOverNat_eq hlive v, hps])
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hrecv
        simp [ChainImplementation.nowPrecommit, ChainImplementation.messageView,
          hd, hx]
    · rw [if_neg hw] at hs; cases hs
  · simp only [ChainImplementation.nowPrecommit, ChainImplementation.messageView,
      hd, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hs
    obtain ⟨⟨c', val'⟩, hx, hxe⟩ := hs
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hw, hc, hval⟩ := hxe
    subst hw; subst hc; subst hval
    obtain ⟨hsend, hval, hmaj, hview, hck⟩ :=
      hph (ChainImplementation.viewReads r qy v) (by rw [hx]; rfl)
    rw [hx] at hval hmaj hview hck
    simp only [Option.get!_some] at hval hmaj hview hck
    simp only [stAt, nodesOverNat_eq hlive v] at hmaj hview
    have hcv : c'.view = v := by rw [hview, hpv v e he]
    have hprep := prepare_of_precommit pcall0 codec st (viewChecksVoted h hlive)
      hnc v val' hmaj
    have hblk := prepareSend_block hv v val' hprep
    refine ⟨by simp [AbstractChain.msgViewOf, hmv], hcv, ?_, ?_, hblk, ?_⟩
    · simp [interpretPrivateCall, privateCheckPhase, checkAt, interpretExtra,
        interpretPrivate, hcv, he, hck]
    · simp [interpretExtra, interpretPrecommitted, hmaj]
    · simp [interpretExtra, interpretCertified, hprep]

theorem checkEarlier_agrees {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy) (w : View)
    (c : ValueCertificate) (val : ViewValue)
    (hc : (ChainImplementation.checkEarlier qy w c).get () = some val) :
    privateCheckAny pcall0 codec (interpretPrivate st) c = some val := by
  unfold ChainImplementation.checkEarlier at hc
  split_ifs at hc
  · simp at hc
  · rw [← checkAny_agrees h c]; exact hc

theorem nowProposalOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowProposalOk (interpretPrivateCall pcall0 codec)
      (istate codec st) evt (ChainImplementation.nowProposal codec evt qy) := by
  intro r w b qc hs
  rcases msg_cases codec evt with ⟨hmv, -⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · simp [ChainImplementation.nowProposal, hmv] at hs
  simp only [ChainImplementation.nowProposal, ChainImplementation.messageView,
    hd, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hs
  obtain ⟨⟨b', qc'⟩, hx, hxe⟩ := hs
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨hw, hb, hq⟩ := hxe
  subst hw; subst hb; subst hq
  obtain ⟨e, he, -, -, -, -, -, -, hprop, -⟩ := viewNodeQV h hlive hn v
  obtain ⟨-, pay, prop, hu, hdp, hblk, hqc⟩ :=
    hprop (ChainImplementation.viewReads r qy v) (by rw [hx]; rfl)
  rw [hx] at hblk hqc
  simp only [Option.get!_some] at hblk hqc
  refine ⟨by simp [AbstractChain.msgViewOf, interpretPrivateCall, hd],
    pay, prop, ?_, hdp, hblk, ?_⟩
  · rw [show (istate codec st).extra.priv = interpretPrivate st from rfl,
      unseal_eq h hl]
    exact hu
  · rcases qc' with _ | ⟨c, val⟩
    · exact hqc
    · obtain ⟨h1, h2⟩ := hqc
      exact ⟨h1, checkEarlier_agrees h v c val h2⟩

theorem nowProposalAcceptExact {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowProposalAcceptExact (interpretPrivateCall pcall0 codec)
      (istate codec st) id evt (ChainImplementation.nowProposal codec evt qy) := by
  intro r w pay prop hvp hpay hdec
  rcases msg_cases codec evt with ⟨-, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · cases evt with
    | message msg sigs =>
      simp [AbstractChain.acceptPay, interpretPrivateCall, hnm msg sigs rfl] at hpay
    | _ => exact hvp.elim
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  have hwv : w = v := by
    simp only [AbstractChain.acceptPay] at hpay
    by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
    · exact (Option.some.inj (hmv.symm.trans hw)).symm
    · simp [hw] at hpay
  subst hwv
  obtain ⟨e, he, -, -, -, -, -, -, -, hex, -⟩ := viewNodeQV h hlive hn w
  rw [eventFor_msg hd] at hex
  have hpriv : (istate codec st).extra.priv = interpretPrivate st := rfl
  have hun := unseal_eq h hl r w
  simp only [hpriv, hun] at hvp hpay
  simp only [AbstractChain.acceptPay, if_pos hmv, hun] at hpay
  simp only [interpretPrivateCall, privateProposal, privateVProof,
    interpretPrivate, he] at hpay hvp
  have hu' : (ChainImplementation.viewReads r qy w).unseal_ =
      ChainImplementation.unsealProposal r qy w := rfl
  have hpp : (pcallAt pcall0 codec w).pproof
      (ChainImplementation.unsealProposal r qy w) e.priv id msg sigs = some pay ∧
      (ChainImplementation.unsealProposal r qy w pay ()).isSome = true := by
    simp only [AbstractHotStuffView.messageViewProof] at hpay
    cases hv : (pcallAt pcall0 codec w).vproof
        (ChainImplementation.unsealProposal r qy w) e.priv id msg sigs with
    | some q =>
      have := hvp q hv
      rw [hv] at hpay
      simp only [this] at hpay
      cases hp : (pcallAt pcall0 codec w).pproof
          (ChainImplementation.unsealProposal r qy w) e.priv id msg sigs with
      | none => simp_all
      | some p0 =>
        by_cases hu1 : (ChainImplementation.unsealProposal r qy w p0 ()).isSome = true
          <;> simp_all
    | none =>
      rw [hv] at hpay
      cases hp : (pcallAt pcall0 codec w).pproof
          (ChainImplementation.unsealProposal r qy w) e.priv id msg sigs with
      | none => simp_all
      | some p0 =>
        by_cases hu1 : (ChainImplementation.unsealProposal r qy w p0 ()).isSome = true
          <;> simp_all
  have hq := hex (ChainImplementation.viewReads r qy w) pay (hu' ▸ hpp.1)
    (hu' ▸ hpp.2)
  rw [hdec] at hq
  simp only [Option.bind_some] at hq
  refine ⟨fun hn0 => ?_, fun c val hc hcw hck => ?_⟩
  · rw [hn0] at hq
    simp [ChainImplementation.nowProposal, ChainImplementation.messageView, hd, hq]
  · rw [hc] at hq
    have hce : (ChainImplementation.viewReads r qy w).checkEarlierCertificate c () =
        some val := by
      change (ChainImplementation.checkEarlier qy w c).get () = some val
      unfold ChainImplementation.checkEarlier
      rw [if_neg hcw, checkAny_agrees h c]
      exact hck
    simp only [hce, Option.map_some] at hq
    simp [ChainImplementation.nowProposal, ChainImplementation.messageView, hd, hq]

theorem nowProposalVoteExact {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowProposalVoteExact (interpretPrivateCall pcall0 codec)
      (istate codec st) id evt (ChainImplementation.nowProposal codec evt qy) := by
  intro r w pay prop hpay hdec
  rcases msg_cases codec evt with ⟨-, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · cases evt with
    | message msg sigs =>
      simp [AbstractChain.votePay, interpretPrivateCall, hnm msg sigs rfl] at hpay
    | _ => simp [AbstractChain.votePay] at hpay
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  have hwv : w = v := by
    simp only [AbstractChain.votePay] at hpay
    by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
    · exact (Option.some.inj (hmv.symm.trans hw)).symm
    · simp [hw] at hpay
  subst hwv
  obtain ⟨e, he, -, -, -, -, -, -, -, hex, -⟩ := viewNodeQV h hlive hn w
  rw [eventFor_msg hd] at hex
  have hpriv : (istate codec st).extra.priv = interpretPrivate st := rfl
  have hun := unseal_eq h hl r w
  simp only [hpriv, hun] at hpay
  simp only [AbstractChain.votePay, if_pos hmv, hun] at hpay
  simp only [interpretPrivateCall, privatePProof, interpretPrivate, he] at hpay
  have hu' : (ChainImplementation.viewReads r qy w).unseal_ =
      ChainImplementation.unsealProposal r qy w := rfl
  have hpp : (pcallAt pcall0 codec w).pproof
      (ChainImplementation.unsealProposal r qy w) e.priv id msg sigs = some pay ∧
      (ChainImplementation.unsealProposal r qy w pay ()).isSome = true := by
    cases hp : (pcallAt pcall0 codec w).pproof
        (ChainImplementation.unsealProposal r qy w) e.priv id msg sigs with
    | none => simp_all
    | some p0 =>
      by_cases hu1 : (ChainImplementation.unsealProposal r qy w p0 ()).isSome = true
        <;> simp_all
  have hq := hex (ChainImplementation.viewReads r qy w) pay (hu' ▸ hpp.1)
    (hu' ▸ hpp.2)
  rw [hdec] at hq
  simp only [Option.bind_some] at hq
  refine ⟨fun hn0 => ?_, fun c val hc hcw hck => ?_⟩
  · rw [hn0] at hq
    simp [ChainImplementation.nowProposal, ChainImplementation.messageView, hd, hq]
  · rw [hc] at hq
    have hce : (ChainImplementation.viewReads r qy w).checkEarlierCertificate c () =
        some val := by
      change (ChainImplementation.checkEarlier qy w c).get () = some val
      unfold ChainImplementation.checkEarlier
      rw [if_neg hcw, checkAny_agrees h c]
      exact hck
    simp only [hce, Option.map_some] at hq
    simp [ChainImplementation.nowProposal, ChainImplementation.messageView, hd, hq]

theorem nowProposalExact {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowProposalExact (interpretPrivateCall pcall0 codec)
      (istate codec st) id evt (ChainImplementation.nowProposal codec evt qy) :=
  ⟨nowProposalAcceptExact h hlive hl hn, nowProposalVoteExact h hlive hl hn⟩

theorem mvp_unseal {Pr : Type} {pc : AbstractHotStuffView.PrivateCall Pr}
    {u : PreprepareAPI.UnsealQ} {priv : Pr} {id : NodeID}
    {msg : Runtime.Message} {sigs : List Signature} {q : ViewProof}
    (h : AbstractHotStuffView.messageViewProof pc u false priv id msg sigs =
      some q) : (u q ()).isSome = true := by
  simp only [AbstractHotStuffView.messageViewProof] at h
  cases hv : pc.vproof u priv id msg sigs <;>
    cases hp : pc.pproof u priv id msg sigs <;> simp only [hv, hp] at h <;>
    (try split_ifs at h) <;>
    first | (cases h; done) | (cases h; assumption) | (cases h; simp_all) | simp_all

theorem nowEnterViewOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    {n : Node} (hn : HonestNode st.nodes id n)
    (hdec : ∀ w, ProofDecodes (viewNode n w)) :
    AbstractChain.NowEnterViewOk (interpretPrivateCall pcall0 codec)
      (istate codec st) (interpretNode n) id evt
      (ChainImplementation.nowEnterView codec evt qy) := by
  intro r
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · refine ⟨fun w hs => ?_, fun w p hs => ?_⟩
    · exfalso
      obtain ⟨-, hs⟩ := hs
      simp only [AbstractChain.acceptPay] at hs
      split at hs
      · rename_i msg sigs
        simp [interpretPrivateCall, hnm msg sigs rfl] at hs
      · cases hs
    · simp [ChainImplementation.nowEnterView, hmv] at hs
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  obtain ⟨e, he, -, -, -, -, -, henter, -, -, -, -, -, hcomp, hex, -⟩ :=
    viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at henter hcomp hex
  have hpriv : (istate codec st).extra.priv = interpretPrivate st := rfl
  refine ⟨fun w hs => ?_, fun w p hs => ?_⟩
  · obtain ⟨hacc, hs⟩ := hs
    simp only [AbstractChain.acceptPay] at hs
    by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
    · rw [hmv] at hw; cases hw
      rw [if_pos hmv, hpriv, unseal_eq h hl] at hs
      cases hpay : (interpretPrivateCall pcall0 codec).proposal v
          (ChainImplementation.unsealProposal r qy v) (interpretPrivate st) id
          msg sigs with
      | none => rw [hpay] at hs; cases hs
      | some pay =>
        rw [hpay] at hs
        simp only at hs
        have hu : ((ChainImplementation.unsealProposal r qy v pay).get
            ()).isSome = true := by
          split_ifs at hs with hu
          · exact hu
          · cases hs
        simp only [interpretPrivateCall, privateProposal, interpretPrivate, he]
          at hpay
        have hvp : (viewNode n v).vproof.isNone = true := by
          cases hx : (viewNode n v).vproof with
          | none => rfl
          | some x =>
            have := hdec v x hx
            simp only [interpretNode, interpretViewNode, hx] at hacc
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
            simp [hb] at hacc
        obtain ⟨vu, hvu⟩ := Option.isSome_iff_exists.mp hu
        obtain ⟨prop, hdp, -⟩ := unsealProposal_some r qy v pay vu hvu
        have hans := hcomp (ChainImplementation.viewReads r qy v) hvp (by
          simp [ChainImplementation.viewReads, AbstractHotStuffView.proxy, stAt,
            hpay, AbstractHotStuffView.proposalEntry, hdp])
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hans
        exact ⟨x, by simp [ChainImplementation.nowEnterView,
          ChainImplementation.messageView, hd, hx]⟩
    · rw [if_neg hw] at hs; cases hs
  · simp only [ChainImplementation.nowEnterView, ChainImplementation.messageView,
      hd, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hs
    obtain ⟨p', hx, hxe⟩ := hs
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hw, hp⟩ := hxe
    subst hw; subst hp
    refine ⟨by simp [AbstractChain.msgViewOf, hmv], ?_, ?_⟩
    rotate_left
    ·
      obtain ⟨-, hx2, -⟩ := hex (ChainImplementation.viewReads r qy v)
      have hA : (AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
          (ChainImplementation.viewReads r qy v).unseal_ false (stAt st v e).extra.priv
          id msg sigs).bind AbstractHotStuffView.proposalEntry =
          (AbstractChain.acceptPay (interpretPrivateCall pcall0 codec)
            (istate codec st).extra.priv r id (.message msg sigs) v).bind
            (fun q => (HotStuffBlock.decodeProposal q).map (·.entry)) := by
        simp only [AbstractChain.acceptPay, if_pos hmv, hpriv, unseal_eq h hl]
        simp only [interpretPrivateCall, privateProposal, interpretPrivate, he]
        change (AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
          (ChainImplementation.unsealProposal r qy v) false e.priv id msg sigs).bind
          _ = _
        cases hm : AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
          (ChainImplementation.unsealProposal r qy v) false e.priv id msg sigs with
        | none => simp
        | some q =>
          have hu := mvp_unseal hm
          simp [hu, AbstractHotStuffView.proposalEntry]
      rcases hx2 p' hx with hr | hx2r
      · cases hvp : (viewNode n v).vproof with
        | some x => simp [hvp] at hr
        | none =>
          left
          refine ⟨by simp [interpretNode, interpretViewNode, hvp], ?_⟩
          rw [← hA]
          simpa [hvp] using hr
      · obtain ⟨-, hen, hq, hck⟩ := hx2r
        right
        refine ⟨by simpa [interpretNode, interpretViewNode] using hen, ?_⟩
        have hq' : (interpretPrivateCall pcall0 codec).entry v
            (istate codec st).extra.priv id msg sigs = some p' := by
          simp only [interpretPrivateCall, privateEntry, hpriv, interpretPrivate, he]
          exact hq
        have hck' := (checkEntry_agrees h hl v p').symm.trans hck
        simp only [AbstractChain.voteEntry, if_pos hmv]
        rw [hq']
        exact if_pos hck'
    obtain ⟨-, hor⟩ := henter (ChainImplementation.viewReads r qy v)
      (by rw [hx]; rfl)
    rw [hx] at hor
    simp only [Option.get!_some] at hor
    show privateCheckEntry pcall0 codec (interpretPrivate st) v p' = true
    rcases hor with hc | ⟨pay, hu, hpe⟩
    · rw [← checkEntry_agrees h hl]; exact hc
    · obtain ⟨vu, hvu⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨prop, hdp, -, -, hce, -⟩ := unsealProposal_some r qy v pay vu hvu
      simp only [AbstractHotStuffView.proposalEntry, hdp, Option.map_some,
        Option.some.injEq] at hpe
      rw [← hpe, ← checkEntry_agrees h hl]; exact hce

theorem nowEnterViewExact {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    {n : Node} (hn : HonestNode st.nodes id n)
    (hdec : ∀ w, ProofDecodes (viewNode n w)) :
    AbstractChain.NowEnterViewExact (interpretPrivateCall pcall0 codec)
      (istate codec st) (interpretNode n) id evt
      (ChainImplementation.nowEnterView codec evt qy) := by
  intro r w p hent
  dsimp only
  intro harm
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · exfalso
    have hpay : AbstractChain.acceptPay (interpretPrivateCall pcall0 codec)
        (istate codec st).extra.priv r id evt w = none := by
      simp only [AbstractChain.acceptPay]
      split
      · rename_i msg sigs
        simp [interpretPrivateCall, hnm msg sigs rfl]
      · rfl
    have hve : AbstractChain.voteEntry (interpretPrivateCall pcall0 codec)
        (istate codec st).extra.priv id evt w = none := by
      simp only [AbstractChain.voteEntry]
      split
      · rename_i msg sigs
        simp [interpretPrivateCall, hnm msg sigs rfl]
      · rfl
    rw [hpay, hve] at harm
    simp at harm
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  have hwv : w = v := by
    rcases harm with ⟨-, hs⟩ | ⟨-, hs⟩
    · simp only [AbstractChain.acceptPay] at hs
      by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
      · exact (Option.some.inj (hmv.symm.trans hw)).symm
      · simp [hw] at hs
    · simp only [AbstractChain.voteEntry] at hs
      by_cases hw : (interpretPrivateCall pcall0 codec).msgView msg = some w
      · exact (Option.some.inj (hmv.symm.trans hw)).symm
      · simp [hw] at hs
  rw [hwv] at hent harm ⊢
  obtain ⟨e, he, -, -, -, -, -, -, -, -, -, -, -, -, hex, -⟩ :=
    viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at hex
  have hpriv : (istate codec st).extra.priv = interpretPrivate st := rfl
  obtain ⟨hx1, -, hx3⟩ := hex (ChainImplementation.viewReads r qy v)
  have hA : (AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
      (ChainImplementation.viewReads r qy v).unseal_ false (stAt st v e).extra.priv
      id msg sigs).bind AbstractHotStuffView.proposalEntry =
      (AbstractChain.acceptPay (interpretPrivateCall pcall0 codec)
        (istate codec st).extra.priv r id (.message msg sigs) v).bind
        (fun q => (HotStuffBlock.decodeProposal q).map (·.entry)) := by
    simp only [AbstractChain.acceptPay, if_pos hmv, hpriv, unseal_eq h hl]
    simp only [interpretPrivateCall, privateProposal, interpretPrivate, he]
    change (AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
      (ChainImplementation.unsealProposal r qy v) false e.priv id msg sigs).bind
      _ = _
    cases hm : AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
      (ChainImplementation.unsealProposal r qy v) false e.priv id msg sigs with
    | none => simp
    | some q =>
      have hu := mvp_unseal hm
      simp [hu, AbstractHotStuffView.proposalEntry]
  have hvp_of : ((interpretNode n).views v).accepted.isNone = true →
      (viewNode n v).vproof.isNone = true := by
    intro hacc
    cases hx : (viewNode n v).vproof with
    | none => rfl
    | some x =>
      have := hdec v x hx
      simp only [interpretNode, interpretViewNode, hx] at hacc
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
      simp [hb] at hacc
  have hacc_of : (viewNode n v).vproof.isNone = true →
      ((interpretNode n).views v).accepted.isNone = true := by
    intro hv
    simp [interpretNode, interpretViewNode, Option.isNone_iff_eq_none.mp hv]
  rcases harm with ⟨hacc, hpe⟩ | ⟨hnot, hve⟩
  ·
    have hvp := hvp_of hacc
    simp only [hvp, ↓reduceIte, hA, hpe, Option.isSome_some] at hx1
    have hc := hx1 trivial
    simp [ChainImplementation.nowEnterView, ChainImplementation.messageView, hd, hc]
  ·
    simp only [AbstractChain.voteEntry, if_pos hmv] at hve
    cases hq : (interpretPrivateCall pcall0 codec).entry v
        (istate codec st).extra.priv id msg sigs with
    | none => rw [hq] at hve; cases hve
    | some q =>
      rw [hq] at hve
      simp only at hve
      split_ifs at hve with hck
      cases hve
      simp only [interpretPrivateCall, privateEntry, hpriv, interpretPrivate, he]
        at hq
      have hc := hx3 (by
          split
          · rename_i hvp
            rw [hA]
            exact Option.not_isSome_iff_eq_none.mp
              (fun hs => hnot ⟨hacc_of hvp, hs⟩)
          · rfl)
        (by
          have he0 : (viewNode n v).eproof = none := hent
          simp [he0]) p hq
        ((checkEntry_agrees h hl v p).trans hck)
      simp [ChainImplementation.nowEnterView, ChainImplementation.messageView, hd, hc]

def PcertsConsistent {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ w e, st.extra w = some e →
    AbstractHotStuffView.CheckPrepareCertificateConsistent
      (routedAt pcall0 codec (interpretPrivate st)) e.pcerts

theorem newViewReceive_congr {Pr M : Type} (codec : Codec.Bytes M)
    (pcall : AbstractHotStuffView.PrivateCall Pr)
    (sp1 sp2 : AbstractHotStuffView.StateProxy Pr) (id : NodeID) (evt : Event)
    (unseal_ : PreprepareAPI.UnsealQ)
    (ce : HSViewChangeVoteAPI.CheckViewProofQ)
    (ec : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (hx : sp1.extra = sp2.extra) (hn : sp1.node = sp2.node)
    (hm : sp1.xz.msent = sp2.xz.msent)
    (hc : sp1.xz.committable = sp2.xz.committable) :
    AbstractHotStuffView.NewViewReceiveTransitionOk codec pcall sp1 id evt
        unseal_ ce ec ↔
      AbstractHotStuffView.NewViewReceiveTransitionOk codec pcall sp2 id evt
        unseal_ ce ec := by
  simp only [AbstractHotStuffView.NewViewReceiveTransitionOk,
    AbstractHotStuffView.CommitReceiveTransitionOk,
    AbstractHotStuffView.CheckEntryProof, AbstractHotStuffView.CheckViewProof,
    hx, hn, hm, hc]

theorem nowViewChangeOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    (hpv : ViewParams st) (hcons : PcertsConsistent pcall0 codec st)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowViewChangeOk (interpretPrivateCall pcall0 codec)
      (istate codec st) id evt
      (ChainImplementation.nowViewChangeCertificate codec evt qy) := by
  intro r
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · refine ⟨⟨fun hs => ?_, fun ⟨w, hw, _⟩ => ?_⟩, fun w p pl hs => ?_⟩
    · simp [ChainImplementation.nowViewChangeCertificate, hmv] at hs
    · cases evt with
      | message msg sigs =>
        simp [AbstractChain.msgViewOf, interpretPrivateCall,
          hnm msg sigs rfl] at hw
      | _ => simp [AbstractChain.msgViewOf] at hw
    · simp [ChainImplementation.nowViewChangeCertificate, hmv] at hs
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  obtain ⟨e, he, -, -, -, -, -, -, -, -, hvc, -, -, -⟩ := viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at hvc
  have hpriv : (istate codec st).extra.priv = interpretPrivate st := rfl
  let epc : ValueCertificate → Option ViewValue := fun c =>
    (ChainImplementation.checkEarlier qy v c).get ()
  obtain ⟨hiff, hsnd⟩ := hvc (ChainImplementation.viewReads r qy v) epc
  have hpcx : AbstractHotStuffView.privateCertificateValue
      (pcallAt pcall0 codec v) epc (stAt st v e).extra.priv
      (stAt st v e).extra.params.view =
      routedAt pcall0 codec (interpretPrivate st) := by
    funext c
    simp only [AbstractHotStuffView.privateCertificateValue, stAt,
      hpv v e he, routedAt, epc, ChainImplementation.checkEarlier]
    split_ifs with hcv
    · simp [privateCheckAny, checkAt, interpretPrivate, hcv, he]
    · exact checkAny_agrees h c
  refine ⟨⟨fun hs => ?_, fun ⟨w, hw, hstep⟩ => ?_⟩, fun w p pl hs => ?_⟩
  ·
    simp only [ChainImplementation.nowViewChangeCertificate,
      ChainImplementation.messageView, hd, Option.map_some, Option.bind_some,
      Option.isSome_map] at hs
    have hnv := hiff.mp hs
    refine ⟨v, by simp [AbstractChain.msgViewOf, hmv], hmv, ?_⟩
    rw [hpriv, unseal_eq h hl]
    show privateViewChange pcall0 codec v
      (ChainImplementation.unsealProposal r qy v) (interpretPrivate st) id msg
      sigs = true
    unfold privateViewChange
    have he' : (interpretPrivate st).extra v = some e := he
    rw [he']
    simp only [decide_eq_true_eq]
    refine ⟨n, hn, ?_⟩
    rw [entryFuture_eq h hl, earlier_eq h]
    have key := newViewReceive_congr (JoinProgram.codecAt codec v)
      (pcallAt pcall0 codec v)
      (AbstractHotStuffView.proxy (viewState (interpretPrivate st) v e)
        (viewNode n v))
      (AbstractHotStuffView.proxy (stAt st v e) (viewNode n v)) id
      (.message msg sigs) (ChainImplementation.unsealProposal r qy v)
      (ChainImplementation.checkEntry qy v)
      (ChainImplementation.checkEarlier qy v) rfl rfl
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        stAt, viewState, interpretPrivate, nodesOverNat_eq hlive v]
          exact decide_eq_decide.mpr Iff.rfl)
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        stAt, viewState, interpretPrivate, nodesOverNat_eq hlive v]
          exact decide_eq_decide.mpr Iff.rfl)
    exact key.mpr hnv
  · simp only [AbstractChain.msgViewOf, hmv, Option.some.injEq] at hw
    subst hw
    obtain ⟨-, hstep⟩ := hstep
    rw [hpriv, unseal_eq h hl] at hstep
    change privateViewChange pcall0 codec v
      (ChainImplementation.unsealProposal r qy v) (interpretPrivate st) id msg
      sigs = true at hstep
    unfold privateViewChange at hstep
    have he' : (interpretPrivate st).extra v = some e := he
    rw [he'] at hstep
    simp only [decide_eq_true_eq] at hstep
    obtain ⟨n', hn', hnv⟩ := hstep
    rw [entryFuture_eq h hl, earlier_eq h] at hnv
    have := HonestNode.unique hn hn'
    subst this
    have hnv' := (newViewReceive_congr (JoinProgram.codecAt codec v)
      (pcallAt pcall0 codec v)
      (AbstractHotStuffView.proxy (viewState (interpretPrivate st) v e)
        (viewNode n v))
      (AbstractHotStuffView.proxy (stAt st v e) (viewNode n v)) id
      (.message msg sigs) (ChainImplementation.unsealProposal r qy v)
      (ChainImplementation.checkEntry qy v)
      (ChainImplementation.checkEarlier qy v) rfl rfl
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        stAt, viewState, interpretPrivate, nodesOverNat_eq hlive v]
          exact decide_eq_decide.mpr Iff.rfl)
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        stAt, viewState, interpretPrivate, nodesOverNat_eq hlive v]
          exact decide_eq_decide.mpr Iff.rfl)).mp hnv
    have := hiff.mpr hnv'
    simp [ChainImplementation.nowViewChangeCertificate,
      ChainImplementation.messageView, hd, this]
  · simp only [ChainImplementation.nowViewChangeCertificate,
      ChainImplementation.messageView, hd, Option.map_some, Option.bind_some,
      Option.map_eq_some_iff] at hs
    obtain ⟨⟨p', pl'⟩, hx, hxe⟩ := hs
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hw, hp, hpl⟩ := hxe
    subst hw; subst hp; subst hpl
    have hso := (hsnd (by rw [hx]; rfl))
    rw [hx] at hso
    simp only [Option.get!_some] at hso
    obtain ⟨-, -, hcond⟩ := hso
    obtain ⟨hvx, hvxe, hpay⟩ := hcond ⟨fun _ => rfl, by
      rw [hpcx]; exact hcons v e he⟩
    rw [hpcx] at hvx hvxe hpay
    simp only [stAt] at hvx hvxe
    refine ⟨by simp [AbstractChain.msgViewOf, hmv], ?_, ?_⟩
    · have he' : (interpretPrivate st).extra v = some e := he
      show privateCheckEntry pcall0 codec (interpretPrivate st) (v + 1)
        (HotStuffBlock.entryViewChange p') = true
      simp only [privateCheckEntry, HotStuffBlock.decodeEntry_entryViewChange,
        Nat.add_sub_cancel, privateHighQCOf, he']
      simp [hvx]
    · have he' : (interpretPrivate st).extra v = some e := he
      simp only [hpriv, interpretPrivateCall, privateHighQCOf]
      rw [he']
      simp only
      obtain ⟨x, hxx⟩ := Option.isSome_iff_exists.mp hvx
      rw [hxx] at hvxe ⊢
      simp only [Option.get!_some] at hvxe
      subst hvxe
      rcases pl' with _ | ⟨c, val⟩
      · rfl
      · have := (hpay rfl).2
        simp only [Option.get!_some] at this
        simpa [routedAt] using this.symm

def CommitCorr {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (id : NodeID)
    (evt : Event) : Prop :=
  ∀ n, HonestNode st.nodes id n → ∀ msg sigs v e (r : ChainAPI.Reads),
    evt = .message msg sigs → (codec.dec msg).map (·.1) = some v →
    st.extra v = some e →
    (AbstractChain.CommitStep (interpretPrivateCall pcall0 codec)
        (interpretExtra st) r (interpretViewNode (viewNode n v)) id evt v ↔
      AbstractHotStuffView.CommitReceiveTransitionOk (JoinProgram.codecAt codec v)
        (pcallAt pcall0 codec v) (AbstractHotStuffView.proxy (stAt st v e)
          (viewNode n v)) id evt
        (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
          (interpretPrivate st) r v))

theorem routed_eq {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hpv : ViewParams st) (w : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e) :
    AbstractHotStuffView.privateCertificateValue (pcallAt pcall0 codec w)
      (fun c => (ChainImplementation.checkEarlier qy w c).get ()) e.priv
      e.params.view = routedAt pcall0 codec (interpretPrivate st) := by
  funext c
  simp only [AbstractHotStuffView.privateCertificateValue, hpv w e he, routedAt,
    ChainImplementation.checkEarlier]
  split_ifs with hcv
  · simp [privateCheckAny, checkAt, interpretPrivate, hcv, he]
  · exact checkAny_agrees h c

theorem viewChangeLocalized_of {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hpv : ViewParams st) : ViewChangeLocalized pcall0 codec st qy := by
  intro w e p he _
  obtain ⟨e', he', hq⟩ := viewQV h w
  rw [he] at he'; cases he'
  obtain ⟨-, ⟨hloc, -⟩, -⟩ := hq
  have := hloc (ChainImplementation.certReads qy w)
    (fun c => (ChainImplementation.checkEarlier qy w c).get ()) p
  simp only [stAt] at this
  rw [routed_eq h hpv w e he] at this
  exact this (fun _ => rfl)

theorem committable_of_commitSend (ns : List (Option AbstractHotStuffView.Node))
    (h : (AbstractHotStuffView.computeCommitSend ns).isSome = true) :
    AbstractHotStuffView.ComputeCommittable ns := by
  unfold AbstractHotStuffView.computeCommitSend at h
  unfold AbstractHotStuffView.ComputeCommittable
  simp only at h ⊢
  generalize SeqUtil.find _ = i at h ⊢
  unfold ifHonest at h
  split at h
  · rename_i nd hnd
    refine ⟨nd, hnd, ?_⟩
    by_cases hc : nd.cvote = true
    · simp only [hc, if_true, Option.isSome_map] at h
      exact ⟨h, hc⟩
    · simp [hc] at h
  · simp at h

theorem commitCorr_of {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hv : VotesInvar pcall0 codec st) (hnc : NodeCertsChecked pcall0 codec st)
    (hdec : ∀ id n, HonestNode st.nodes id n → ∀ w, ProofDecodes (viewNode n w)) :
    CommitCorr pcall0 codec st id evt := by
  intro n hn msg sigs v e r hevt hmv he
  subst hevt
  obtain ⟨⟨v', m⟩, hd0, hv'⟩ := Option.map_eq_some_iff.mp hmv
  have hd : codec.dec msg = some (v, m) := by
    simp only at hv'; rw [hd0, hv']
  obtain ⟨e', he', hq, -⟩ := viewNodeQV h hlive hn v
  rw [he] at he'; cases he'
  rw [eventFor_msg hd] at hq
  have hvc := viewChecksVoted h hlive
  have hmv' : (interpretPrivateCall pcall0 codec).msgView msg = some v := hmv
  have hpe : (interpretPrivate st).extra v = some e := he
  have hacc_iff : (interpretViewNode (viewNode n v)).accepted = none ↔
      (viewNode n v).vproof.isNone = true := by
    constructor
    · intro hacc
      cases hx : (viewNode n v).vproof with
      | none => rfl
      | some x =>
        have := hdec id n hn v x hx
        simp only [interpretViewNode, hx] at hacc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
        simp [hb] at hacc
    · intro hx
      simp only [Option.isNone_iff_eq_none] at hx
      simp [interpretViewNode, hx]
  obtain ⟨-, -, -, hccs, -⟩ := hq
  constructor
  · rintro ⟨hA, hB, ⟨qc, hcc, -, -⟩, hD⟩
    have hpx : (interpretExtra st).priv = interpretPrivate st := rfl
    simp only [AbstractChain.commitCert, hmv', if_true, hpx] at hcc
    simp only [AbstractChain.ViewProofUnseals, hpx] at hD
    cases hqc : (interpretPrivateCall pcall0 codec).commit v
        (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
          (interpretPrivate st) r v) (interpretPrivate st) id msg sigs with
    | none => rw [hqc] at hcc; cases hcc
    | some qc0 =>
      rw [hqc] at hcc
      simp only at hcc
      obtain ⟨c, hcv, hck⟩ : ∃ c : ValueCertificate, c.view = v ∧
          (interpretPrivateCall pcall0 codec).checkCommit
            (interpretPrivate st) c = some qc0.2 := by
        split_ifs at hcc with hx
        · exact hx
      change privateCheckPhase pcall0 codec (·.ccertx) (interpretPrivate st) c =
        some qc0.2 at hck
      simp only [privateCheckPhase, checkAt, hcv, hpe] at hck
      change privateCommit pcall0 codec v _ (interpretPrivate st) id msg sigs =
        some qc0 at hqc
      simp only [privateCommit, hpe] at hqc
      obtain ⟨h1, h2⟩ := hccs c
      simp only [stAt] at h1 h2
      rw [h1] at h2
      obtain ⟨-, hsend, -⟩ := h2 (by rw [hck]; rfl)
      rw [hck] at hsend
      have hse : e.send.isSome = true ∧ e.send.get!.1 = qc0.2 := by
        by_cases hs : e.send.isSome = true
        · simp only [hs, ite_true, Option.some.injEq] at hsend
          exact ⟨hs, hsend.symm⟩
        · simp [hs] at hsend
      have hcomm : (AbstractHotStuffView.computeCommitSend
          (viewNodes st.nodes v)).isSome = true := hB
      simp only [AbstractHotStuffView.CommitReceiveTransitionOk,
        AbstractHotStuffView.CheckViewProof, AbstractHotStuffView.proxy,
        AbstractHotStuffView.summarize, stAt, nodesOverNat_eq hlive v]
      refine ⟨codecAt_dec hd, hse.1, ?_, by simp [hqc], by simp [hqc, hse.2],
        by simpa [interpretViewNode] using hA, ?_⟩
      · simp only [decide_eq_true_eq]
        exact committable_of_commitSend _ hcomm
      · intro hvpn
        obtain ⟨p, hp, hu⟩ := hD ((hacc_iff).mpr hvpn)
        change privateVProof pcall0 codec v _ (interpretPrivate st) id msg
          sigs = some p at hp
        simp only [privateVProof, hpe] at hp
        rw [hp]
        exact ⟨rfl, hu⟩
  · intro hcr
    obtain ⟨cert, hcv, hck⟩ := AbstractHotStuffView.commitReceive_certified
      (pcallAt pcall0 codec v) (JoinProgram.codecAt codec v) (stAt st v e) id
      (.message msg sigs) (qy.fn v) (by
        obtain ⟨e', he', hq, -⟩ := viewNodeQV h hlive hn v
        obtain ⟨e'', he'', hlq⟩ := viewLQ h v
        rw [he] at he' he''; cases he'; cases he''
        rw [eventFor_msg hd] at hq; exact ⟨hq, hlq⟩)
      (viewNode_honest hlive hn v) _ rfl hcr
    obtain ⟨-, -, -, hcs, -, hcc0, hg⟩ := hcr
    simp only [AbstractHotStuffView.proxy, stAt] at hcv hck hcs hcc0 hg
    rw [hpv v e he] at hcv
    obtain ⟨qc0, hqc0⟩ := Option.isSome_iff_exists.mp hcs
    rw [hqc0] at hck
    simp only [Option.get!_some] at hck
    have hcs' := (hvc v e he).2.2 cert (by rw [hck]; rfl)
    rw [hck] at hcs'
    have hprep := prepare_of_precommit pcall0 codec st hvc hnc v qc0.2
      (precommit_of_commit pcall0 codec st hvc hnc v qc0.2 hcs')
    have hblk := prepareSend_block hv v qc0.2 hprep
    refine ⟨by simpa [AbstractHotStuffView.proxy, interpretViewNode] using hcc0,
      by simp [interpretExtra, interpretCommitted, hcs'], ⟨({ qc0.1 with view := v }, qc0.2), ?_,
        by simp [interpretExtra, interpretCertified, hprep], hblk⟩, ?_⟩
    · simp only [AbstractChain.commitCert, hmv', if_true]
      have : (interpretPrivateCall pcall0 codec).commit v
          (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
            (interpretExtra st).priv r v) (interpretExtra st).priv id msg sigs =
          some qc0 := by
        change privateCommit pcall0 codec v _ (interpretPrivate st) id msg
          sigs = some qc0
        simp only [privateCommit, hpe]; exact hqc0
      rw [this]
      simp only
      rw [if_pos ⟨cert, hcv, by
        change privateCheckPhase pcall0 codec (·.ccertx) (interpretPrivate st)
          cert = some qc0.2
        simp only [privateCheckPhase, checkAt, hcv, hpe]; exact hck⟩]
    · intro hacc
      have hvpn := (hacc_iff).mp hacc
      obtain ⟨hs, hu⟩ := hg hvpn
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨p, ?_, ?_⟩
      · change privateVProof pcall0 codec v _ (interpretPrivate st) id msg
          sigs = some p
        simp only [privateVProof, hpe]; exact hp
      · rw [hp] at hu; exact hu

theorem nowCommitOk {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hl : ViewChangeLocalized pcall0 codec st qy)
    (hpv : ViewParams st) (hv : VotesInvar pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hcc : CommitCorr pcall0 codec st id evt)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.NowCommitOk (interpretPrivateCall pcall0 codec)
      (istate codec st) (interpretNode n) id evt
      (ChainImplementation.nowCommitHelper codec evt qy) := by
  intro r
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · refine ⟨⟨fun hs => ?_, fun ⟨w, hw, _⟩ => ?_⟩, fun w c val hs => ?_⟩
    · simp [ChainImplementation.nowCommitHelper, hmv] at hs
    · cases evt with
      | message msg sigs =>
        simp [AbstractChain.msgViewOf, interpretPrivateCall,
          hnm msg sigs rfl] at hw
      | _ => simp [AbstractChain.msgViewOf] at hw
    · simp [ChainImplementation.nowCommitHelper, hmv] at hs
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  obtain ⟨e, he, -, hcom, -⟩ := viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at hcom
  have hvc := viewChecksVoted h hlive
  obtain ⟨hiff, hsnd⟩ := hcom (ChainImplementation.viewReads r qy v)
  have hcorr := hcc n hn msg sigs v e r rfl (by simp [hd]) he
  rw [unseal_eq h hl] at hcorr
  refine ⟨⟨fun hs => ?_, fun ⟨w, hw, hstep⟩ => ?_⟩, fun w c val hs => ?_⟩
  · simp only [ChainImplementation.nowCommitHelper,
      ChainImplementation.messageView, hd, Option.map_some, Option.bind_some,
      Option.isSome_map] at hs
    exact ⟨v, by simp [AbstractChain.msgViewOf, hmv], hcorr.mpr (hiff.mp hs)⟩
  · simp only [AbstractChain.msgViewOf, hmv, Option.some.injEq] at hw
    subst hw
    have := hiff.mpr (hcorr.mp hstep)
    simp [ChainImplementation.nowCommitHelper, ChainImplementation.messageView,
      hd, this]
  · simp only [ChainImplementation.nowCommitHelper,
      ChainImplementation.messageView, hd, Option.map_some, Option.bind_some,
      Option.map_eq_some_iff] at hs
    obtain ⟨⟨c', val'⟩, hx, hxe⟩ := hs
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hw, hc, hval⟩ := hxe
    subst hw; subst hc; subst hval
    obtain ⟨-, hval, hview, hck⟩ := hsnd (by rw [hx]; rfl)
    rw [hx] at hval hview hck
    simp only [Option.get!_some, AbstractHotStuffView.proxy, stAt]
      at hval hview hck
    have hcv : c'.view = v := by rw [hview, hpv v e he]
    have hcs := (hvc v e he).2.2 c' (by rw [hck]; rfl)
    rw [hck] at hcs
    have hprep := prepare_of_precommit pcall0 codec st hvc hnc v val'
      (precommit_of_commit pcall0 codec st hvc hnc v val' hcs)
    have hblk := prepareSend_block hv v val' hprep
    refine ⟨by simp [AbstractChain.msgViewOf, hmv], hcv, ?_, ?_, hblk, ?_⟩
    · simp [interpretPrivateCall, privateCheckPhase, checkAt, interpretExtra,
        interpretPrivate, hcv, he, hck]
    · simp [interpretExtra, interpretCommitted, hcs]
    · simp [interpretExtra, interpretCertified, hprep]

theorem honest_map {T U : Type} {l : List (Option T)} {f : T → U}
    {id : NodeID} {x : U} (h : HonestNode (l.map (Option.map f)) id x) :
    ∃ n, HonestNode l id n ∧ x = f n := by
  unfold HonestNode at h ⊢
  rw [List.getElem?_map] at h
  cases hl : l[id]? with
  | none => rw [hl] at h; cases h
  | some o =>
    rw [hl] at h
    cases o with
    | none => simp at h
    | some n => simp at h; exact ⟨n, rfl, h.symm⟩

theorem query_valid_of {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hv : VotesInvar pcall0 codec st) (hnc : NodeCertsChecked pcall0 codec st)
    (hdec : ∀ id n, HonestNode st.nodes id n → ∀ w, ProofDecodes (viewNode n w))
    (hcons : PcertsConsistent pcall0 codec st)
    (hstores : ∀ n, HonestNode st.nodes id n →
      AbstractChain.NowPrecommitStores (interpretPrivateCall pcall0 codec)
        (istate codec st) (interpretNode n) id evt
        (ChainImplementation.nowPrecommit codec evt qy) ∧
      AbstractChain.LeaderQuietC (interpretPrivateCall pcall0 codec)
        (istate codec st) id ∧
      AbstractChain.PproofAuthoredC (interpretPrivateCall pcall0 codec)
        (istate codec st) id) :
    AbstractChain.QueryValid (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec (fun _ => interpretExtra)
        (fun _ _ _ => interpretNode) st) id evt
      (ChainImplementation.interface codec evt qy) := by
  have hvc := viewChecksVoted h hlive
  have hl := viewChangeLocalized_of h hpv
  have hcc := commitCorr_of h hlive hpv hv hnc hdec
  change AbstractChain.QueryValid (interpretPrivateCall pcall0 codec)
    (istate codec st) id evt (ChainImplementation.interface codec evt qy)
  refine ⟨fun node hnode => ?_, fun cert => checkAny_agrees h cert,
    fun w p => checkEntry_agrees h hl w p, highQCOfOk h hlive hl,
    checkAnySecure hv hvc hnc, checkEntrySecure h hlive hvc⟩
  rw [istate_nodes] at hnode
  obtain ⟨n, hn, rfl⟩ := honest_map hnode
  exact ⟨nowCommitOk h hlive hl hpv hv hnc hcc hn,
    nowPrepareOk h hlive hl hpv hv hn,
    nowPrecommitOk h hlive hl hpv hv hnc hn,
    nowEnterViewOk h hlive hl hn (hdec id n hn),
    nowViewChangeOk h hlive hl hpv hcons hn,
    nowProposalOk h hlive hl hn,
    nowEnterViewExact h hlive hl hn (hdec id n hn),
    nowProposalExact h hlive hl hn, hstores n hn⟩

end ChainRestriction
