import Lib4H.Chain.ContextLink
import Lib4H.Chain.Stability

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem checkAny_prepare {M P : Type} (pcall0 : PrePrivateCall M P)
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

theorem checkAny_live {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (c : ValueCertificate)
    (h : (privateCheckAny pcall0 codec (interpretPrivate st) c).isSome =
      true) :
    (st.extra c.view).isSome = true := by
  simp only [privateCheckAny, interpretPrivate, checkAt] at h
  cases he : st.extra c.view with
  | none => rw [he] at h; cases h
  | some _ => rfl

section JoinNodes

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

noncomputable abbrev joinNodes : List (Option Node) :=
  ProofBuilder.nextNodes
    (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0) st tr

theorem joinNodes_length :
    (joinNodes pcall0 crypto codec st tr).length = st.nodes.length := by
  simp [joinNodes, ProofBuilder.nextNodes, Dafny.Seq.gen]

theorem joinNodes_getElem (i : Nat) (hi : i < st.nodes.length) :
    (joinNodes pcall0 crypto codec st tr)[i]'(by
        rw [joinNodes_length]; exact hi) =
      st.nodes[i].map (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st tr i) := by
  simp only [joinNodes, ProofBuilder.nextNodes, Dafny.Seq.gen,
    List.getElem_ofFn]
  cases st.nodes[i] <;> rfl

theorem joinNodes_honest :
    EnumeratedNetwork.honestNodes (joinNodes pcall0 crypto codec st tr) =
      EnumeratedNetwork.honestNodes st.nodes := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, joinNodes_length]
  · intro i h1 h2
    have hi : i < st.nodes.length := by
      simpa [EnumeratedNetwork.honestNodes] using h2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map,
      joinNodes_getElem pcall0 crypto codec st tr i hi, Option.isSome_map]

theorem joinNodes_prepareVoters (u : View) (hlive : (st.extra u).isSome = true)
    (val : ViewValue) (i : Nat) (hi : i < st.nodes.length)
    (hi' : i < (joinNodes pcall0 crypto codec st tr).length)
    (h : (prepareVoters st.nodes u val)[i]'(by simp [prepareVoters]; omega)
      = true) :
    (prepareVoters (joinNodes pcall0 crypto codec st tr) u val)[i]'(by
      simp [prepareVoters]; omega) = true := by
  simp only [prepareVoters, gen_getElem] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin] at h ⊢
  obtain ⟨hs, hv⟩ := h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hg := joinNodes_getElem pcall0 crypto codec st tr i hi
  rw [hn, Option.map_some] at hg
  simp only [hg, Option.isSome_some, Option.get!_some, true_and]
  simp only [hn, Option.get!_some] at hv
  rcases joinNode_pvote_cases pcall0 crypto codec st tr i n u hlive with
    hk | ⟨h0, -⟩
  · rw [hk]; exact hv
  · rw [h0] at hv; cases hv

end JoinNodes

theorem checkAny_stable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hext : st'.extra = ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr)
    (hnodes : st'.nodes = st.nodes ∨
      st'.nodes = joinNodes pcall0 crypto codec st tr)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec st')
    (hnc' : NodeCertsChecked pcall0 codec st')
    (c : ValueCertificate) (val : ViewValue)
    (h : privateCheckAny pcall0 codec (interpretPrivate st) c = some val) :
    privateCheckAny pcall0 codec (interpretPrivate st') c = some val := by
  have hlive := checkAny_live pcall0 codec st c (by rw [h]; rfl)
  have hprep := checkAny_prepare pcall0 codec st hvc hnc c val h
  have hprep' : AbstractHotStuffView.computePrepareSend
      (viewNodes st'.nodes c.view) = some val := by
    rcases hnodes with hn | hn
    · rw [hn]; exact hprep
    · rw [hn]
      exact computePrepareSend_stable _ _ c.view val
        (joinNodes_honest pcall0 crypto codec st tr)
        (joinNodes_length pcall0 crypto codec st tr)
        (fun i hi hi' hv => joinNodes_prepareVoters pcall0 crypto codec st tr
          c.view hlive val i hi hi' hv)
        hprep
  have hsome : (privateCheckAny pcall0 codec (interpretPrivate st') c).isSome
      = true := by
    have := joinCheckAny_isSome pcall0 crypto codec st tr st'.nodes c
      (by rw [h]; rfl)
    simpa [interpretPrivate, hext] using this
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hsome
  have := checkAny_prepare pcall0 codec st' hvc' hnc' c v' hv'
  rw [hprep'] at this
  cases this
  exact hv'

theorem joinNext_cases {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (tickOk : State P → Prop) (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hst' : st' = ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr) :
    st' = st ∨
      (st'.extra = ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st tr ∧
       (st'.nodes = st.nodes ∨
         st'.nodes = joinNodes pcall0 crypto codec st tr)) := by
  subst hst'
  unfold ProofBuilder.next
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · cases g <;> simp only <;> split <;>
      first
      | (left; rfl)
      | (right; exact ⟨rfl, Or.inl rfl⟩)
  · simp only
    split
    · left; rfl
    · right; exact ⟨rfl, Or.inr rfl⟩

theorem joinNext_checkAny_stable {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (tickOk : State P → Prop)
    (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hst' : st' = ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec st')
    (hnc' : NodeCertsChecked pcall0 codec st')
    (c : ValueCertificate) (val : ViewValue)
    (h : privateCheckAny pcall0 codec (interpretPrivate st) c = some val) :
    privateCheckAny pcall0 codec (interpretPrivate st') c = some val := by
  rcases joinNext_cases pcall0 crypto codec tickOk st st' tr hst' with
    hs | ⟨hext, hnodes⟩
  · rw [hs]; exact h
  · exact checkAny_stable pcall0 crypto codec st st' tr hext hnodes hvc hnc
      hvc' hnc' c val h

theorem voteSoundAt_join {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hext : st'.extra = ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr)
    (hnodes : st'.nodes = st.nodes ∨
      st'.nodes = joinNodes pcall0 crypto codec st tr)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec st')
    (hnc' : NodeCertsChecked pcall0 codec st')
    (u : View) (n : AbstractHotStuffView.Node)
    (h : VoteSoundAt pcall0 codec st u n) : VoteSoundAt pcall0 codec st' u n :=
  voteSoundAt_mono pcall0 codec st st'
    (checkAny_stable pcall0 crypto codec st st' tr hext hnodes hvc hnc hvc' hnc')
    u n h

theorem voteSoundAt_kept {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hext : st'.extra = ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr)
    (hnodes : st'.nodes = st.nodes ∨
      st'.nodes = joinNodes pcall0 crypto codec st tr)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec st')
    (hnc' : NodeCertsChecked pcall0 codec st')
    (u : View) (n n' : AbstractHotStuffView.Node)
    (hkeep : n'.pvote = n.pvote)
    (h : VoteSoundAt pcall0 codec st u n) :
    VoteSoundAt pcall0 codec st' u n' := by
  intro val pay hp
  rw [hkeep] at hp
  exact voteSoundAt_join pcall0 crypto codec st st' tr hext hnodes hvc hnc
    hvc' hnc' u n h val pay hp

theorem voteSoundAt_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (tickOk : State P → Prop) (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hst' : st' = ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec st')
    (hnc' : NodeCertsChecked pcall0 codec st')
    (u : View) (n : AbstractHotStuffView.Node)
    (h : VoteSoundAt pcall0 codec st u n) : VoteSoundAt pcall0 codec st' u n :=
  voteSoundAt_mono pcall0 codec st st'
    (joinNext_checkAny_stable pcall0 crypto codec tickOk st st' tr hst' hvc hnc
      hvc' hnc') u n h

end ChainRestriction
