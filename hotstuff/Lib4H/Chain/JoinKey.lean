import Lib4H.Chain.JoinCerts

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem joinKey_core {M P Nonce : Type}
    (pc : Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codecw : Codec.Bytes M)
    (stk : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) (id : NodeID)
    (x : AbstractHotStuffView.Node) (hhon : HonestNode stk.nodes id x) :
    let x' := (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)).node' crypto codecw pc stk trk id x
    let e' := (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)).extra' crypto codecw pc stk trk
    (x' = x ∧ (e'.priv = stk.extra.priv ∨
        AbstractHotStuffView.NextCheckCertificateValid (pc codecw)
          stk.extra.priv e'.priv)) ∨
      ∃ (sp : AbstractHotStuffView.StateProxy P)
        (trk' : AbstractHotStuffView.Transition P Nonce),
        sp.node = x ∧ sp.extra = stk.extra ∧
        x' = AbstractHotStuffView.nextNodeLocal (pc codecw) crypto codecw sp
          trk' ∧
        e'.priv = ViewStep.stepPriv (pc codecw) sp trk' := by
  intro x' e'
  have hbase := nextBase_priv (pc codecw) crypto codecw stk trk
  simp only [x', e']
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
      AbstractHotStuffView.nextNode]
    cases hb : trk.base with
    | global g =>
      left
      refine ⟨rfl, ?_⟩
      exact hbase
    | local_ dest ctx l =>
      simp only
      split
      · rename_i hd
        right
        refine ⟨_, _, rfl, rfl, rfl, ?_⟩
        obtain ⟨rfl, -⟩ := hd
        unfold AbstractHotStuffView.nextBase
        rw [hb]
        simp only
        unfold ifHonest
        have hh : stk.nodes[id]? = some (some x) := hhon
        rw [hh]
        simp only
        unfold AbstractHotStuffView.nextExtra
        rw [hb]
        rfl
      · left
        refine ⟨rfl, ?_⟩
        exact hbase

section JoinKey

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

theorem joinKey_step (id : NodeID) (n : Node) (w : View)
    (x : AbstractHotStuffView.Node) (e : AbstractHotStuffView.ExtraState P)
    (hn : HonestNode st.nodes id n) (hx : n w = some x)
    (he : st.extra w = some e) :
    ∃ x' e', joinNode pcall0 crypto codec st tr id n w = some x' ∧
      joinExtra pcall0 crypto codec st tr w = some e' ∧
      ((x' = x ∧ (e'.priv = e.priv ∨
          AbstractHotStuffView.NextCheckCertificateValid (pcallAt pcall0 codec w)
            e.priv e'.priv)) ∨
        ∃ (sp : AbstractHotStuffView.StateProxy P)
          (trk : AbstractHotStuffView.Transition P Nonce),
          sp.node = x ∧ sp.extra = e ∧
          x' = AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec w)
            crypto (JoinProgram.codecAt codec w) sp trk ∧
          e'.priv = ViewStep.stepPriv (pcallAt pcall0 codec w) sp trk) := by
  have hme : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have hmn : Dafny.IMap.Mem n w := by simp [Dafny.IMap.Mem, hx]
  have hge : Dafny.IMap.get st.extra w hme = e := by simp [Dafny.IMap.get, he]
  have hgx : Dafny.IMap.get n w hmn = x := by simp [Dafny.IMap.get, hx]
  have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w := ⟨hme, hmn⟩
  have hhon : HonestNode (ProofBuilder.nodesOverNat st.nodes w) id x :=
    honestNode_nodesOverNat st.nodes id n w x hn hx
  refine ⟨ProofBuilder.treeOverNatVertexNodeKey
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) crypto codec pcall0 st tr id e x w,
    ProofBuilder.treeOverNatVertexExtraKey
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) crypto codec pcall0 st tr e w, ?_, ?_, ?_⟩
  · simp only [joinNode, ProofBuilder.treeOverNatVertexNode, hm, hge, hgx]
    simp
  · simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hme, hge]
    simp
  · unfold ProofBuilder.treeOverNatVertexNodeKey
      ProofBuilder.treeOverNatVertexExtraKey
    dsimp only
    split
    · left; exact ⟨rfl, Or.inl rfl⟩
    · exact joinKey_core (pcall0) crypto (JoinProgram.codecAt codec w)
        ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes w⟩
        (JoinNetwork.transitionAt codec
          { base := ProofBuilder.wrapTransition crypto codec
              (ProofBuilder.treeOverNatContext0
                (AbstractHotStuffView.spec (Private := P) (Message := M)
                  (Nonce := Nonce))) st tr.base,
            abs := tr.abs } w) id x hhon

theorem joinNodes_certsChecked (hlive : LiveViews st)
    (hnc : NodeCertsChecked pcall0 codec st) :
    NodeCertsChecked pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P) := by
  intro id n' w hn'
  obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  obtain ⟨hxl, hvn⟩ := hlive w
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hxl
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : st.nodes[id] = some n := by
    have h0 : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at h0; simpa using h0
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hvn id hid n hget)
  obtain ⟨x', e', hjn, hje, hcase⟩ :=
    joinKey_step pcall0 crypto codec st tr id n w x e hn hx he
  have hv' : viewNode (joinNode pcall0 crypto codec st tr id n) w = x' := by
    simp [viewNode, hjn]
  have hv : viewNode n w = x := by simp [viewNode, hx]
  obtain ⟨hpc, hcv⟩ := hnc id n w hn
  rw [hv] at hpc hcv
  have hpc' : x.pcommit = true → ∃ c, x.pcert = some c ∧
      (pcallAt pcall0 codec w).pcertx e.priv c.1 = some c.2 := by
    intro h
    obtain ⟨e0, c, he0, h1, h2⟩ := hpc h
    rw [he] at he0; cases he0
    exact ⟨c, h1, h2⟩
  have hcv' : x.cvote = true → ∃ c, x.lock = some c ∧
      (pcallAt pcall0 codec w).pccertx e.priv c.1 = some c.2 := by
    intro h
    obtain ⟨e0, c, he0, h1, h2⟩ := hcv h
    rw [he] at he0; cases he0
    exact ⟨c, h1, h2⟩
  rw [hv']
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hcase with ⟨rfl, hp⟩ | ⟨sp, trk, hsp, hse, rfl, hpe⟩
    · obtain ⟨c, h1, h2⟩ := hpc' h
      refine ⟨e', c, hje, h1, ?_⟩
      rcases hp with hp | hp
      · rw [hp]; exact h2
      · rw [← hp.1 c.1 (by rw [h2]; rfl), h2]
    · obtain ⟨c, h1, h2⟩ := ViewStep.nextNodeLocal_pcommitChecked _ crypto _ sp
        trk (by rw [hsp, hse]; exact hpc') h
      exact ⟨e', c, hje, h1, by rw [hpe]; exact h2⟩
  · rcases hcase with ⟨rfl, hp⟩ | ⟨sp, trk, hsp, hse, rfl, hpe⟩
    · obtain ⟨c, h1, h2⟩ := hcv' h
      refine ⟨e', c, hje, h1, ?_⟩
      rcases hp with hp | hp
      · rw [hp]; exact h2
      · rw [← hp.2.1 c.1 (by rw [h2]; rfl), h2]
    · obtain ⟨c, h1, h2⟩ := ViewStep.nextNodeLocal_cvoteChecked _ crypto _ sp
        trk (by rw [hsp, hse]; exact hcv') h
      exact ⟨e', c, hje, h1, by rw [hpe]; exact h2⟩

end JoinKey

end ChainRestriction
