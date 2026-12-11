import Lib4H.Chain.JoinStep
import Lib4H.Chain.EdgeInvar
import Lib4H.HotStuff.ChainImplementation

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

def LiveViews {P : Type} (st : State P) : Prop :=
  ∀ w, (st.extra w).isSome = true ∧ ViewsInNodes st.nodes w

theorem joinExtra_live {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (w : View) (h : (st.extra w).isSome = true) :
    (ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr w).isSome = true := by
  have hm : Dafny.IMap.Mem st.extra w := h
  simp only [ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.isSome_some]

theorem joinNode_live {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) (h : (st.extra w).isSome = true)
    (hn : (n w).isSome = true) :
    (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n w).isSome = true := by
  have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w := ⟨h, hn⟩
  simp only [ProofBuilder.treeOverNatVertexNode, hm, and_self, dite_true,
    Option.isSome_some]

theorem liveViews_init {MPP M P Nonce : Type}
    (pgen : Nat → MPP → HotStuffViewAPI.Parameters)
    (pcall0 : PrePrivateCall M P) (params : List (Option MPP)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit pgen
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 params st) :
    LiveViews st := by
  intro w
  obtain ⟨hm, hk, _⟩ := h w
  refine ⟨hm, fun i hi m hmi => ?_⟩
  have := hk i hi (by simp [hmi])
  simp only [Dafny.IMap.Mem] at this
  have hg : st.nodes[i].get (by simp [hmi]) = m := by simp [hmi]
  rwa [hg] at this

theorem unsealProposal_some (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View)
    (pay : ViewProof) (v : ViewValue × Option ValueCertificate)
    (h : (ChainImplementation.unsealProposal r qy w pay).get () = some v) :
    ∃ p, HotStuffBlock.decodeProposal pay = some p ∧
      v = (some (HotStuffBlock.encodeBlock p.block), p.highQC) ∧
      AbstractChain.extendsHighQC w p.block p.highQC = true ∧
      (ChainImplementation.checkEntry qy w p.entry).force () = true ∧
      ChainImplementation.parentOk qy p.block p.highQC = true := by
  unfold ChainImplementation.unsealProposal at h
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd] at h
  | some p =>
    simp only [hd] at h
    split at h
    · simp at h
    · rename_i hext
      cases hr : p.block.request with
      | none => simp [hr] at h
      | some rq =>
        simp only [hr] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at h
          refine ⟨p, rfl, h.symm, ?_, hc.1.1, hc.2⟩
          revert hext
          unfold AbstractChain.extendsHighQC ChainImplementation.extendsHighQC
          cases p.highQC <;> simp
        · cases h

theorem viewReads_mayVote (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View)
    (pay : ViewProof)
    (h : (ChainImplementation.viewReads r qy w).mayVote pay = true) :
    ∃ p, HotStuffBlock.decodeProposal pay = some p ∧
      HotStuffBlock.mayVote (r.lockedQC ()) p.highQC = true := by
  simp only [ChainImplementation.viewReads] at h
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd] at h
  | some p => simp only [hd] at h; exact ⟨p, rfl, h⟩

def CheckAnyAgrees {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (st : State P) :
    Prop :=
  ∀ c v, (ChainImplementation.checkAny qy c).get () = some v →
    privateCheckAny pcall0 codec (interpretPrivate st) c = some v

theorem parentOk_private {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (st : State P)
    (hq : CheckAnyAgrees pcall0 codec qy st) (b : AbstractChain.Block)
    (hc : Option ValueCertificate)
    (h : ChainImplementation.parentOk qy b hc = true) :
    AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) b hc = true := by
  cases hc with
  | none => rfl
  | some c =>
    simp only [ChainImplementation.parentOk] at h
    cases hck : (ChainImplementation.checkAny qy c).get () with
    | none =>
      have : ChainImplementation.checkAny qy c () = none := hck
      simp [this] at h
    | some v =>
      have h' : ChainImplementation.checkAny qy c () = some v := hck
      simp only [h'] at h
      simp only [AbstractChain.parentOkAt, interpretPrivateCall,
        hq c v hck, AbstractChain.blockOf]
      exact h

theorem voteSound_of_unseal {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (st : State P)
    (hq : CheckAnyAgrees pcall0 codec qy st) (r : ChainAPI.Reads) (u : View)
    (pay : ViewProof)
    (hu : ((ChainImplementation.unsealProposal r qy u pay).get ()).isSome =
      true) :
    ∃ prop, HotStuffBlock.decodeProposal pay = some prop ∧
      ((ChainImplementation.unsealProposal r qy u pay).get ()).get!.1 =
        some (HotStuffBlock.encodeBlock prop.block) ∧
      AbstractChain.extendsHighQC u prop.block prop.highQC = true ∧
      AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) prop.block prop.highQC = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨p, hd, hvp, hext, -, hpar⟩ := unsealProposal_some r qy u pay v hv
  refine ⟨p, hd, ?_, hext, parentOk_private pcall0 codec qy st hq _ _ hpar⟩
  rw [hv, hvp]; rfl

theorem voteSoundAt_mono {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st st' : State P)
    (hmono : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec (interpretPrivate st') c = some v)
    (u : View) (n : AbstractHotStuffView.Node)
    (h : VoteSoundAt pcall0 codec st u n) : VoteSoundAt pcall0 codec st' u n := by
  intro val pay hp
  obtain ⟨prop, hd, hval, hext, hpar⟩ := h val pay hp
  refine ⟨prop, hd, hval, hext, ?_⟩
  cases hq : prop.highQC with
  | none => rfl
  | some c =>
    rw [hq] at hpar
    simp only [AbstractChain.parentOkAt, interpretPrivateCall] at hpar ⊢
    cases hck : privateCheckAny pcall0 codec (interpretPrivate st) c with
    | none => simp [hck] at hpar
    | some v =>
      rw [hck] at hpar
      rw [hmono c v hck]
      exact hpar

theorem votedAbove_prepare_after_commit (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (u v : View)
    (pay : ViewProof)
    (hmay : (ChainImplementation.viewReads r qy u).mayVote pay = true)
    (hlock : ∃ l, r.lockedQC () = some l ∧ v ≤ l.view) :
    ∃ prop c, HotStuffBlock.decodeProposal pay = some prop ∧
      prop.highQC = some c ∧ v ≤ c.view := by
  obtain ⟨p, hd, hm⟩ := viewReads_mayVote r qy u pay hmay
  obtain ⟨l, hl, hvl⟩ := hlock
  rw [hl] at hm
  cases hh : p.highQC with
  | none => rw [hh] at hm; simp [HotStuffBlock.mayVote] at hm
  | some c =>
    rw [hh] at hm
    simp only [HotStuffBlock.mayVote, decide_eq_true_eq] at hm
    exact ⟨p, c, hd, hh, le_trans hvl hm⟩

def VoteCovered (vns : View → AbstractHotStuffView.Node) (r : ChainAPI.Reads) :
    Prop :=
  ∀ u, (vns u).pvote.isSome = true → u ≤ r.curView ()

theorem votedAbove_commit_excluded (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (vns : View → AbstractHotStuffView.Node) (u v : View) (huv : v < u)
    (hcov : VoteCovered vns r) (hp : (vns u).pvote.isSome = true)
    (hleft : ¬ (ChainImplementation.viewReads r qy v).left.force () = true) :
    False := by
  have h1 := hcov u hp
  simp only [ChainImplementation.viewReads, decide_eq_true_eq] at hleft
  exact hleft (lt_of_lt_of_le huv h1)

end ChainRestriction

namespace ChainRestriction

theorem nextBase_priv {M P Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractHotStuffView.State P)
    (tr : AbstractHotStuffView.Transition P Nonce) :
    (AbstractHotStuffView.nextBase pcall crypto codec st tr).priv =
        st.extra.priv ∨
      AbstractHotStuffView.NextCheckCertificateValid pcall st.extra.priv
        (AbstractHotStuffView.nextBase pcall crypto codec st tr).priv := by
  unfold AbstractHotStuffView.nextBase
  split
  · left; rfl
  · unfold ifHonest
    split
    · unfold AbstractHotStuffView.nextExtra
      split
      · left; rfl
      · simp only [AbstractHotStuffView.proxy]
        by_cases hc : AbstractHotStuffView.NextCheckCertificateValid pcall
            st.extra.priv tr.abs.priv
        · right; simp only [hc, ↓reduceIte]
        · left; simp only [hc, ↓reduceIte]
    · left; rfl

theorem joinExtra_priv {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr w = some e') :
    e'.priv = e.priv ∨
      AbstractHotStuffView.NextCheckCertificateValid (pcallAt pcall0 codec w)
        e.priv e'.priv := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge]
  split
  · left; rfl
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build]
    exact nextBase_priv _ crypto _ _ _

theorem joinCheckAny_isSome {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (nodes' : List (Option Node)) (c : ValueCertificate)
    (h : (privateCheckAny pcall0 codec (interpretPrivate st) c).isSome = true) :
    (privateCheckAny pcall0 codec
      { extra := ProofBuilder.treeOverNatVertexExtra
          (AbstractHotStuffView.spec (Private := P) (Message := M)
            (Nonce := Nonce)) crypto codec pcall0 st tr,
        nodes := nodes' } c).isSome = true := by
  simp only [privateCheckAny, interpretPrivate, checkAt] at h ⊢
  cases he : st.extra c.view with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    have hl := joinExtra_live pcall0 crypto codec st tr c.view (by simp [he])
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hl
    rw [he']
    dsimp only at h ⊢
    rcases joinExtra_priv pcall0 crypto codec st tr c.view e e' he he' with
      hp | hp
    · rw [hp]; exact h
    · obtain ⟨h1, h2, h3, -⟩ := hp
      simp only [AbstractHotStuffView.anyCertx,
        AbstractHotStuffView.firstSome] at h ⊢
      have k1 := h1 c; have k2 := h2 c; have k3 := h3 c
      simp only [AbstractHotStuffView.CheckPrepareCertificateMonotonicAt]
        at k1 k2 k3
      cases ha : (pcallAt pcall0 codec c.view).pcertx e.priv c with
      | some a => rw [← k1 (by rw [ha]; rfl), ha]; rfl
      | none =>
        rw [ha] at h
        cases ha' : (pcallAt pcall0 codec c.view).pcertx e'.priv c with
        | some _ => rfl
        | none =>
          cases hb : (pcallAt pcall0 codec c.view).pccertx e.priv c with
          | some b => rw [← k2 (by rw [hb]; rfl), hb]; rfl
          | none =>
            rw [hb] at h
            cases hb' : (pcallAt pcall0 codec c.view).pccertx e'.priv c with
            | some _ => rfl
            | none =>
              simp only at h ⊢
              rw [← k3 h]; exact h

end ChainRestriction
