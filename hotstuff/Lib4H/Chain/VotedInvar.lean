import Lib4H.Chain.EdgeInvar

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction.VotedInvar

open ChainRestriction

def NodeCertsVoted {P : Type} (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n →
    ((viewNode n w).pcommit = true → ∃ c, (viewNode n w).pcert = some c ∧
      AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w) =
        some c.2) ∧
    ((viewNode n w).cvote = true → ∃ c, (viewNode n w).lock = some c ∧
      AbstractHotStuffView.computePrecommitSend (viewNodes st.nodes w) =
        some c.2)

def JustifyVoted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n u val pay prop c cv, HonestNode st.nodes id n →
    (viewNode n u).pvote = some (val, pay) →
    HotStuffBlock.decodeProposal pay = some prop →
    prop.highQC = some c →
    privateCheckAny pcall0 codec (interpretPrivate st) c = some cv →
    AbstractHotStuffView.computePrepareSend (viewNodes st.nodes c.view) =
      some cv

theorem certified_of_justify {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hjv : JustifyVoted pcall0 codec st) {id n u val pay prop c cv}
    (hn : HonestNode st.nodes id n) (hpay : (viewNode n u).pvote = some (val, pay))
    (hdec : HotStuffBlock.decodeProposal pay = some prop)
    (hq : prop.highQC = some c)
    (hck : privateCheckAny pcall0 codec (interpretPrivate st) c = some cv) :
    interpretCertified st c.view = AbstractChain.blockOf cv := by
  simp [interpretCertified, hjv id n u val pay prop c cv hn hpay hdec hq hck]

theorem prepare_of_precommit_v {P : Type} (st : State P)
    (hnc : NodeCertsVoted st) (w : View) (val : ViewValue)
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
    obtain ⟨c, hpcert, hps⟩ := (hnc id n w hn).1 hpc
    rw [hpcert] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    rw [hps, hf]
  · simp [hpc] at hf

theorem precommit_of_commit_v {P : Type} (st : State P)
    (hnc : NodeCertsVoted st) (w : View) (val : ViewValue)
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
    obtain ⟨c, hlock, hps⟩ := (hnc id n w hn).2 hcv
    rw [hlock] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    rw [hps, hf]
  · simp [hcv] at hf

theorem witness_of_voted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hjv : JustifyVoted pcall0 codec st) :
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
          · rw [certified_of_justify pcall0 codec st hjv hn hpay hdec hqc hck,
              hbo]

theorem commitsExtended_of_voted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hjv : JustifyVoted pcall0 codec st) :
    AbstractChain.CommitsExtended (interpretCertified st)
      (interpretCommitted st) :=
  AbstractChain.commitsExtended_of_witness _ _
    (witness_of_voted pcall0 codec st hv hjv)

theorem chainWellFormed_of_voted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hjv : JustifyVoted pcall0 codec st) :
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
      obtain ⟨prop, hdec, hval, hext, hpar⟩ := hsound u val' pay hpay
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
            rw [certified_of_justify pcall0 codec st hjv hn hpay hdec hq hck,
              hbo]

theorem majoritiesCertified_of_voted {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (hv : VotesInvar pcall0 codec st)
    (hnc : NodeCertsVoted st) :
    AbstractChain.MajoritiesCertified (interpretCertified st)
      (interpretPrecommitted st) (interpretCommitted st) := by
  intro w hw
  have hpre : ∃ val, AbstractHotStuffView.computePrepareSend
      (viewNodes st.nodes w) = some val := by
    rcases hw with hp | hc
    · simp only [interpretPrecommitted] at hp
      obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hp
      exact ⟨val, prepare_of_precommit_v st hnc w val hval⟩
    · simp only [interpretCommitted] at hc
      obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨val, prepare_of_precommit_v st hnc w val
        (precommit_of_commit_v st hnc w val hval)⟩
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

theorem chainInvar_of_voted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st)
    (hnc : NodeCertsVoted st)
    (hjv : JustifyVoted pcall0 codec st) : ChainInvar st :=
  ⟨chainWellFormed_of_voted pcall0 codec st hv hjv,
    commitsExtended_of_voted pcall0 codec st hv hjv,
    majoritiesCertified_of_voted pcall0 codec st hv hnc⟩

theorem nodeCertsVoted_of_checks {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) : NodeCertsVoted st := by
  intro id n w hn
  refine ⟨fun hpc => ?_, fun hcv => ?_⟩
  · obtain ⟨e, c, he, hpcert, hck⟩ := (hnc id n w hn).1 hpc
    refine ⟨c, hpcert, ?_⟩
    rw [(hvc w e he).1 c.1 (by rw [hck]; rfl), hck]
  · obtain ⟨e, c, he, hlock, hck⟩ := (hnc id n w hn).2 hcv
    refine ⟨c, hlock, ?_⟩
    rw [(hvc w e he).2.1 c.1 (by rw [hck]; rfl), hck]

theorem checkedPrepare_of_views {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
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
    have hv := hvc c.view e he
    simp only at hv
    obtain ⟨hp, hpc, hc⟩ := hv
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

theorem justifyVoted_of_checks {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) :
    JustifyVoted pcall0 codec st :=
  fun _ _ _ _ _ _ c cv _ _ _ _ hck =>
    checkedPrepare_of_views pcall0 codec st hvc hnc c cv hck

end ChainRestriction.VotedInvar
