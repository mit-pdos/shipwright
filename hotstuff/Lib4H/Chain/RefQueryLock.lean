import Lib4H.Chain.PrecommitCorr

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

theorem nowPrecommitStores {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hcc : CommitCorr pcall0 codec st id evt)
    {n : Node} (hn : HonestNode st.nodes id n)
    (hdec : ∀ w, ProofDecodes (viewNode n w)) :
    AbstractChain.NowPrecommitStores (interpretPrivateCall pcall0 codec)
      (istate codec st) (interpretNode n) id evt
      (ChainImplementation.nowPrecommit codec evt qy) := by
  intro r w c val hs
  rcases msg_cases codec evt with ⟨hmv, hnm⟩ | ⟨msg, sigs, v, m, rfl, hd⟩
  · simp [ChainImplementation.nowPrecommit, hmv] at hs
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some v := by
    simp [interpretPrivateCall, hd]
  have hl := viewChangeLocalized_of h hpv
  simp only [ChainImplementation.nowPrecommit, ChainImplementation.messageView,
    hd, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hs
  obtain ⟨⟨c', val'⟩, hx, hxe⟩ := hs
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨hw, -, -⟩ := hxe
  subst hw
  obtain ⟨e, he, -, -, -, -, -, -, -, -, -, -, -, -, -, hsto⟩ :=
    viewNodeQV h hlive hn v
  rw [eventFor_msg hd] at hsto
  have hvn : (interpretNode n).views v = interpretViewNode (viewNode n v) := rfl
  rw [hvn]
  rcases hsto (ChainImplementation.viewReads r qy v) (by rw [hx]; rfl) with
    hL | hC | hCR | ⟨hPR, hNV, hVP, hVC⟩
  · exact Or.inl hL
  · exact Or.inr (Or.inl hC)
  · refine Or.inr (Or.inr (Or.inl ?_))
    refine (hcc n hn msg sigs v e r rfl (by simp [hd]) he).mpr ?_
    rw [unseal_eq h hl]
    exact hCR
  refine Or.inr (Or.inr ?_)
  by_cases hcs : AbstractChain.CommitStep (interpretPrivateCall pcall0 codec)
      (istate codec st).extra r (interpretViewNode (viewNode n v)) id
      (.message msg sigs) v
  · exact Or.inl hcs
  refine Or.inr ?_
  obtain ⟨hsend, hpcd⟩ := PrecommitCorr.precommitLinks_of (viewChecksVoted h hlive)
    hlive v e he (viewNode n v) |> fun x => (⟨x.1, x.2.2⟩ : _ ∧ _)
  simp only [AbstractHotStuffView.PrecommitReceiveTransitionOk] at hPR
  obtain ⟨-, hsome, hlk, hpcs, hpre, hval⟩ := hPR
  simp only at hVC
  refine ⟨⟨?_, hcs, fun hvs => ?_, ?_, ?_⟩, ?_⟩
  · simpa [interpretViewNode, AbstractHotStuffView.proxy] using hlk
  · exact hNV _ _ (PrecommitCorr.viewChangeStep_newViewReceive r h hlive hpv n hn
      msg sigs v e rfl he hvs)
  · change (RefStep.ast st).extra.precommitted v = true
    rw [hpcd]; exact hpcs
  · have hpp : (stAt st v e).extra.params.view = v := by
      simpa [stAt] using hpv v e he
    obtain ⟨rcv, hrcv⟩ := Option.isSome_iff_exists.mp hpre
    change (pcallAt pcall0 codec v).precommit _ (stAt st v e).extra.priv id msg sigs =
      some rcv at hrcv
    rw [hrcv, hpp] at hVC
    simp only [AbstractHotStuffView.setCertificateView, Option.isSome_some, if_true,
      Option.get!_some] at hVC
    obtain ⟨hck, hv2⟩ := hVC
    have hq1 : (interpretPrivateCall pcall0 codec).precommit v
        (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
          (istate codec st).extra.priv r v)
        (istate codec st).extra.priv id msg sigs = some rcv := by
      rw [show (istate codec st).extra.priv = interpretPrivate st from rfl,
        unseal_eq h hl]
      simp only [interpretPrivateCall, privatePhase, interpretPrivate, he]
      exact hrcv
    have hck1 : (interpretPrivateCall pcall0 codec).checkPrecommit
        (istate codec st).extra.priv { rcv.1 with view := v } = some rcv.2 := by
      simp only [interpretPrivateCall, istate_extra, interpretExtra,
        privateCheckPhase, checkAt, interpretPrivate, he]
      rw [hv2]
      exact hck
    refine ⟨({ rcv.1 with view := v }, rcv.2), ?_, ?_⟩
    · simp only [AbstractChain.phaseCert, hmv, if_true, hq1, hck1]
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
      have hs' : (stAt st v e).extra.send = some s := hs
      rw [show (istate codec st).extra.send v = (RefStep.ast st).extra.send v from rfl,
        hsend, hs, hv2, hs']
      rfl
  ·
    rcases hVP with hvp | hall
    · left
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hvp
      simp only [interpretViewNode, hq, Option.bind_some]
      exact hdec v q hq
    by_cases hacc : ((interpretViewNode (viewNode n v)).accepted).isSome = true
    · exact Or.inl hacc
    right
    have hun : AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
        (istate codec st).extra.priv r v =
        (ChainImplementation.viewReads r qy v).unseal_ := unseal_eq h hl r v
    have ht := hall true
    rw [RefNode.messageViewProof_stop] at ht
    have hvu : RefNode.vproofUnseals (pcallAt pcall0 codec v)
        (ChainImplementation.viewReads r qy v).unseal_ (stAt st v e).extra.priv
        id msg sigs = true := by
      by_contra hc
      simp [hc] at ht
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hall false)
    refine ⟨⟨by simpa using hacc, ?_⟩, Or.inr ?_⟩
    · simp only [AbstractChain.acceptPay, hmv, if_true, hun]
      rw [show (istate codec st).extra.priv = interpretPrivate st from rfl]
      simp only [interpretPrivateCall, privateProposal, interpretPrivate, he]
      change (match AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec v)
        (ChainImplementation.viewReads r qy v).unseal_ false (stAt st v e).extra.priv
        id msg sigs with
        | some pay => if ((ChainImplementation.viewReads r qy v).unseal_ pay ()).isSome
            then some pay else none
        | none => none).isSome = true
      rw [hp]
      simp [(RefNode.messageViewProof_unstop _ _ _ _ _ _ _ p hp).2]
    · simp only [AbstractChain.CarriesProposal, hun]
      rw [show (istate codec st).extra.priv = interpretPrivate st from rfl]
      simp only [interpretPrivateCall, privateVProof, interpretPrivate, he]
      have hvu' : RefNode.vproofUnseals (pcallAt pcall0 codec v)
          (ChainImplementation.viewReads r qy v).unseal_ e.priv id msg sigs = true := hvu
      unfold RefNode.vproofUnseals at hvu'
      revert hvu'
      cases (pcallAt pcall0 codec v).vproof (ChainImplementation.viewReads r qy v).unseal_
        e.priv id msg sigs <;> simp

theorem leaderQuietC_of {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hla : ∀ w e, st.extra w = some e →
      (interpretExtra st).params.leader0 = e.params.leader0)
    {n : Node} (hn : HonestNode st.nodes id n) :
    AbstractChain.LeaderQuietC (interpretPrivateCall pcall0 codec)
      (istate codec st) id := by
  intro w u msg sigs hid hsend
  obtain ⟨e, he, hlq⟩ := viewLQ h w
  have hL : AbstractChain.leader (istate codec st).extra.params
      (istate codec st).nodes.length w =
      AbstractHotStuffView.leader (stAt st w e).extra.params
        (stAt st w e).nodes.length := by
    rw [istate_nodes]
    change AbstractChain.leader (interpretExtra st).params _ w = _
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, stAt,
      List.length_map, ProofBuilder.nodesOverNat, Dafny.Seq.gen, List.length_ofFn,
      hla w e he, hpv w e he]
  rw [hL] at hid
  have hsn : e.send = none := by
    change (interpretExtra st).send w = none at hsend
    simpa [interpretExtra, he] using hsend
  subst hid
  obtain ⟨hA, hB, -⟩ := hlq ⟨viewNode n w, viewNode_honest hlive hn w⟩
  have hB' := hB hsn
  simp only [interpretPrivateCall, privateProposal]
  rw [show (istate codec st).extra.priv = interpretPrivate st from rfl]
  simp only [interpretPrivate, he]
  show AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec w) u false e.priv _
    msg sigs = none
  unfold AbstractHotStuffView.messageViewProof
  have h1 : (pcallAt pcall0 codec w).vproof u e.priv _ msg sigs = none := hA u msg sigs
  have h2 : (pcallAt pcall0 codec w).pproof u e.priv _ msg sigs = none := hB' u msg sigs
  rw [h1, h2]

theorem pproofAuthoredC_of {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hla : ∀ w e, st.extra w = some e →
      (interpretExtra st).params.leader0 = e.params.leader0) :
    AbstractChain.PproofAuthoredC (interpretPrivateCall pcall0 codec)
      (istate codec st) id := by
  intro w u msg sigs p hld hp
  obtain ⟨e, he, hlq⟩ := viewLQ h w
  have hL : AbstractChain.leader (istate codec st).extra.params
      (istate codec st).nodes.length w =
      AbstractHotStuffView.leader (stAt st w e).extra.params
        (stAt st w e).nodes.length := by
    rw [istate_nodes]
    change AbstractChain.leader (interpretExtra st).params _ w = _
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, stAt,
      List.length_map, ProofBuilder.nodesOverNat, Dafny.Seq.gen, List.length_ofFn,
      hla w e he, hpv w e he]
  rw [hL] at hld
  obtain ⟨node, hnode⟩ := hld
  rw [istate_nodes] at hnode
  obtain ⟨n, hn, rfl⟩ := honest_map hnode
  obtain ⟨-, -, hC⟩ := hlq ⟨viewNode n w, viewNode_honest hlive hn w⟩
  have hp' : (pcallAt pcall0 codec w).pproof u e.priv id msg sigs = some p := by
    simp only [interpretPrivateCall, privatePProof] at hp
    rw [show (istate codec st).extra.priv = interpretPrivate st from rfl] at hp
    simpa only [interpretPrivate, he] using hp
  obtain ⟨v, hv⟩ := hC u id msg sigs p hp'
  refine ⟨v, ?_⟩
  change (interpretExtra st).send w = _
  simpa [interpretExtra, he, stAt] using hv

theorem query_valid {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {qy : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hla : ∀ w e, st.extra w = some e →
      (interpretExtra st).params.leader0 = e.params.leader0)
    (hv : VotesInvar pcall0 codec st) (hnc : NodeCertsChecked pcall0 codec st)
    (hdec : ∀ id n, HonestNode st.nodes id n → ∀ w, ProofDecodes (viewNode n w))
    (hcons : PcertsConsistent pcall0 codec st) :
    AbstractChain.QueryValid (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec (fun _ => interpretExtra)
        (fun _ _ _ => interpretNode) st) id evt
      (ChainImplementation.interface codec evt qy) :=
  query_valid_of h hlive hpv hv hnc hdec hcons
    (fun _ hn => ⟨nowPrecommitStores h hlive hpv
      (commitCorr_of h hlive hpv hv hnc hdec) hn (hdec _ _ hn),
      leaderQuietC_of h hlive hpv hla hn, pproofAuthoredC_of h hlive hpv hla⟩)

end ChainRestriction
