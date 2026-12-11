import Lib4.View.Task
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Event)
open ProtocolDefinitions (ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ViewRestriction

noncomputable def refinement {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (aparams : List (Option ViewAPI.Parameters)) (crypto : Cryptosystem Nonce) :
    Edge P1 P2 (Message M1 M2) Nonce :=
  let cparams := ProofBuilder.mapParams ViewImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar }

noncomputable def Traverses {M1 M2 P1 P2 Nonce : Type}
    (pcall : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option ViewAPI.Parameters)) : Prop :=
  let spec1 := @AbstractEphemeralBroadcast.spec P1 M1 Nonce
  let spec2 := @AbstractViewChangeVote.spec P2 M2 Nonce
  let cparams := ProofBuilder.mapParams ViewImplementation.pp aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto)
    ViewImplementation.context ViewImplementation.interface cparams aparams
    (AbstractProtocol2ViewChange.spec spec1 spec2) pcall
    AbstractView.spec (interpretPrivateCall pcall)
    (AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractEphemeralBroadcast.contextStep AbstractViewChangeVote.contextStep)
    AbstractView.contextStep

theorem query_sendFreshPartition_eq {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (st : State P1 P2) (p : Option ValueCertificate) :
    AbstractView.sendFreshPartition
      (ProofBuilder.semiInterpretNodes interpretNode codec st) p =
      AbstractViewChangeVote.sendFreshPartition
        (AbstractProtocol2ViewChange.nodes2 st.nodes) p := by
  have hl := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  apply List.ext_getElem
  · simp [AbstractView.sendFreshPartition,
      AbstractViewChangeVote.sendFreshPartition,
      ProofBuilder.semiInterpretNodes, hl, -AbstractProtocol2Sum.nodes1_length,
      -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractView.sendFreshPartition,
      AbstractViewChangeVote.sendFreshPartition,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    simp only [nodes2_getElem]
    have hi : i < st.nodes.length := by
      rw [AbstractViewChangeVote.sendFreshPartition_spec, ← hl] at h2; exact h2
    cases hx : st.nodes[i] with
    | none => simp
    | some x =>
      simp only [Option.isSome_some, Option.get!_some,
        Option.map_some, Bool.true_and, interpretNode, interpretNodeHelper]
      by_cases hs : x.second.send.isSome = true
      · simp only [hs, ↓reduceIte, Bool.true_and]
        exact decide_eq_decide.mpr Iff.rfl
      · simp [hs]

theorem reachable_query_sendable_new_view {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (cparams : List (Option ViewImplementation.Parameters2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : Invar crypto codec st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : AbstractEphemeralBroadcast.QueryValid
      (pcall0.first (AbstractProtocol2ViewChange.codec1 codec)) crypto
      (AbstractProtocol2ViewChange.codec1 codec)
        (AbstractProtocol2ViewChange.state1 st) id evt
      qy.first)
    (h4 : AbstractViewChangeVote.QueryValid
      (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
      (AbstractProtocol2ViewChange.codec2 codec)
      (AbstractProtocol2ViewChange.state2 st) id evt qy.second) :

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let aqy := ViewImplementation.interface codec evt qy
    let apcall := interpretPrivateCall pcall0
    id < ast.nodes.length ∧
    ast.nodes[id]!.isSome = true ∧
    AbstractView.CheckSendableNewViewMessageOk (apcall codec) crypto
      codec ast id evt ast.nodes[id]!.get! aqy.checkSendableNewViewMessage := by
  intro ast aqy apcall
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have hlen : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes]
  have han : ast.nodes[id]! = some (interpretNodeHelper n) := by
    simp only [ast, ProofBuilder.semiInterpretStateExtra]
    rw [semiInterpretNodes_getElem!, hn]; rfl
  refine ⟨by rw [hlen]; exact h2.1, by rw [han]; rfl, ?_⟩
  rw [han, Option.get!_some]
  intro eccheck unseal_ epcertx
  obtain ⟨hview, hloc2, -, -, hvn, hap⟩ := h4
  have hn2 : (AbstractProtocol2ViewChange.state2 st).nodes[id]! =
      some n.second := by
    simp only [AbstractProtocol2ViewChange.state2]; rw
        [nodes2_getElem!, hn]; rfl
  have hl2 : (AbstractProtocol2ViewChange.state2 st).nodes.length =
      st.nodes.length := by simp [AbstractProtocol2ViewChange.state2]
  obtain ⟨-, hnsm, -, -, -⟩ := (forall_honestNode_iff_get! _ _ _).1 hloc2
      ⟨by rw [hl2]; exact h2.1, by rw [hn2]; rfl⟩
  rw [hn2, Option.get!_some] at hnsm
  obtain ⟨-, -, -, -, -, -, -, -, hlocE, -, hcurE, -⟩ := h3
  simp only [AbstractView.CheckSendableNewViewMessageOkAt]
  have hvw : st.extra.first.params.view = st.extra.second.params.view := h1.2.1
  have hview' : qy.second.getView () = st.extra.second.params.view := hview
  have hlocE' : ∀ c, qy.first.checkPrepareCertificate c () =
      (applyCodec pcall0 codec).first.certx st.extra.first.priv c := hlocE
  generalize hcc : ViewImplementation.checkCertificate qy.second.getView
    qy.first.checkPrepareCertificate eccheck = ccheck
  have hccv :
      ∀ c, ccheck c () = checkPrepareCertificate st.extra.second.params.view
      st.extra.first.priv
      (applyCodec pcall0 codec).first.certx eccheck c () := by
    intro c; rw [← hcc]
    simp only [ViewImplementation.checkCertificate,
        checkPrepareCertificate, hview']
    split <;> simp [hlocE']
  have hnsm' :=
      hnsm ccheck (ViewAPI.checkViewProof unseal_) (fun c => ccheck c ())
  have haqy :
      aqy.checkSendableNewViewMessage eccheck (ViewAPI.checkViewProof unseal_) =
      qy.second.nowSendableMessage ccheck (ViewAPI.checkViewProof unseal_) := by
    rw [← hcc]; rfl
  rw [haqy]
  generalize qy.second.nowSendableMessage ccheck
      (ViewAPI.checkViewProof unseal_) () = nsm at hnsm' ⊢
  simp only [AbstractViewChangeVote.NowSendableMessageOkAt] at hnsm'
  obtain ⟨hiff, hgood⟩ := hnsm'
  have hl2' : (AbstractProtocol2ViewChange.nodes2 st.nodes).length =
      st.nodes.length := by simp
  simp only [AbstractViewChangeVote.proxy, AbstractProtocol2ViewChange.state2,
    AbstractViewChangeVote.summarize, hl2'] at hiff hgood
  cases evt with
  | message msg sigs =>
    have eA : (applyCodec pcall0 codec).second =
        pcall0.second (AbstractProtocol2ViewChange.codec2 codec) := rfl
    have hdec2 : ((AbstractProtocol2ViewChange.codec2 codec).dec msg) =
        match codec.dec msg with | some (.viewChange m) =>
                                    some m | _ => none := rfl
    have hasp_node : (AbstractView.proxy (apcall codec) crypto ast
        (interpretNodeHelper n)).node = interpretNodeHelper n := rfl
    have hasp_msent : (AbstractView.proxy (apcall codec) crypto ast
        (interpretNodeHelper n)).xz.msent =
        decide (MajorityViewChangeSent st.nodes) := by
      simp only [AbstractView.proxy_old, AbstractView.summarize, ast,
        ProofBuilder.semiInterpretStateExtra]
      exact decide_eq_decide.mpr (majorityViewChangeSent_iff codec st).symm
    have hasp_priv : (AbstractView.proxy (apcall codec) crypto ast
        (interpretNodeHelper n)).extra.priv = interpretPrivate st := rfl
    have hast_priv : ast.extra.priv = interpretPrivate st := rfl
    have hmajP : AbstractViewChangeVote.MajoritySent
        (AbstractProtocol2ViewChange.nodes2 st.nodes) ↔
        MajorityViewChangeSent st.nodes := by
      simp only [AbstractViewChangeVote.MajoritySent, MajorityViewChangeSent,
        ← seqHonest_nodes2, ← nodesViewChangeSent_nodes2]
    have hNV : AbstractView.NewViewReceiveTransitionOk codec (apcall codec)
        (AbstractView.proxy (apcall codec) crypto ast (interpretNodeHelper n))
          id
        (.message msg sigs) unseal_ eccheck ↔ nsm.isSome = true := by
      rw [hiff]
      simp only [AbstractView.NewViewReceiveTransitionOk, hasp_node,
        hasp_msent, hasp_priv,
        apcall, interpretPrivateCall_nvrecv, interpretEnterNewView,
          interpretPrivate,
        AbstractViewChangeVote.MessageReceiveOk, hdec2, eA]
      cases hd : codec.dec msg with
      | none => simp
      | some u =>
        cases u with
        | first b => simp
        | second m =>
          cases hvote :
              (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).vote
              msg sigs with
          | none => simp
          | some v =>
            have hcrt : ¬ AbstractView.CommitReceiveTransitionOk codec
                (interpretPrivateCall pcall0 codec)
                (AbstractView.proxy (interpretPrivateCall pcall0 codec) crypto
                  ast
                  (interpretNodeHelper n)) id (.message msg sigs) unseal_ := by
              simp [AbstractView.CommitReceiveTransitionOk,
                interpretPrivateCall_commit, interpretCommit, hd]
            have hcq :
                AbstractViewChangeVote.CheckPrepareCertificateEquivalence ccheck
                (checkPrepareCertificate st.extra.second.params.view
                  st.extra.first.priv
                  (applyCodec pcall0 codec).first.certx eccheck) :=
                    fun c => hccv c
            have hvnc := hvn _ _ st.extra.second.priv id v.src v.raw sigs hcq
            have hMO : ∀ sn, AbstractViewChangeVote.MessageOk
                (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                  n.second sn v ccheck
                (ViewAPI.checkViewProof unseal_) ↔
                  AbstractViewChangeVote.MessageOk
                (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                  n.second sn v
                (checkPrepareCertificate st.extra.second.params.view
                  st.extra.first.priv
                  (applyCodec pcall0 codec).first.certx eccheck)
                    (ViewAPI.checkViewProof unseal_) := by
              intro sn; simp only [AbstractViewChangeVote.MessageOk, hccv]
            simp only [hn, Option.isSome_some, Option.get!_some, h2.1,
                true_and, hvnc, nodes2_getElem!,
              ← hMO, decide_eq_true_eq, hmajP, interpretNodeHelper_nvrecv, hcrt,
              not_false_eq_true, and_true, ↓reduceIte]
            by_cases hsrc : v.src < st.nodes.length
            · simp only [hsrc, true_and, ↓reduceIte]
              obtain ⟨-, -, -, -, hvpm, -⟩ :=
                  nodeInvar_some st h1.2.2.2.2.1 id n hn
              have hcv : ∀ sn, st.nodes[v.src]! = sn →
                  AbstractViewChangeVote.MessageOk
                  (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                    n.second
                  (Option.map (fun n => n.second) sn) v ccheck
                    (ViewAPI.checkViewProof unseal_) →
                  AbstractView.CheckViewProof
                    (interpretPrivateCall pcall0 codec) unseal_
                    (interpretPrivate st) (interpretNodeHelper n) id
                      (.message msg sigs) := by
                intro sn hsn hmo
                apply checkViewProof_of_enter_ok pcall0 codec st n id unseal_
                  msg sigs m v hn h2.1 hvpm hd hvote hsrc
                have e : (if st.nodes[v.src]!.isSome = true then some
                                                                  st.nodes[v.src]!.get!.second
                    else none) = Option.map (fun n => n.second) sn := by
                  rw [hsn]; cases sn <;> rfl
                rw [e]; exact hmo.1
              cases hs : st.nodes[v.src]! with
              | none =>
                simp only [Option.map_none]
                constructor
                · rintro ⟨hi, hr, hm, -⟩
                  by_contra hP
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (by tauto))]
                      at hi; simp at hi
                · rintro ⟨hm, hmo, hr, hv⟩
                  refine
                      ⟨by rw [ite_eq_left_of_eq_true _ _
                           (eq_true ⟨hm, hmo, hr, hv⟩)]; exact hv, hr, hm, ?_⟩
                  exact hcv none hs hmo
              | some sn =>
                simp only [Option.map_some]
                constructor
                · rintro ⟨hi, hr, hm, -⟩
                  by_contra hP
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (by tauto))]
                      at hi; simp at hi
                · rintro ⟨hm, hmo, hr, hv⟩
                  refine
                      ⟨by rw [ite_eq_left_of_eq_true _ _
                           (eq_true ⟨hm, hmo, hr, hv⟩)]; exact hv, hr, hm, ?_⟩
                  exact hcv (some sn) hs hmo
            · simp [hsrc]
    refine ⟨hNV.symm, fun hs => ?_⟩
    have hNVs := hNV.mpr hs
    have hmro := hiff.mp hs
    simp only [AbstractViewChangeVote.MessageReceiveOk, hdec2] at hmro
    obtain ⟨hdv, hvs, -⟩ := hmro
    obtain ⟨v, hvote⟩ := Option.isSome_iff_exists.mp hvs
    obtain ⟨m, hd⟩ : ∃ m, codec.dec msg = some (.viewChange m) := by
      revert hdv; cases codec.dec msg with
      | none => simp
      | some u => cases u <;> simp
    have hcq : AbstractViewChangeVote.CheckPrepareCertificateEquivalence ccheck
        (checkPrepareCertificate st.extra.second.params.view st.extra.first.priv
          (applyCodec pcall0 codec).first.certx eccheck) := fun c => hccv c
    have hvnc := hvn _ _ st.extra.second.priv id v.src v.raw sigs hcq
    have hnvr : (apcall codec).nvrecv (ViewAPI.checkViewProof unseal_) eccheck
        ast.extra.priv id msg sigs = (pcall0.second
          (AbstractProtocol2ViewChange.codec2 codec)).voteNewCertificate ccheck
          st.extra.second.priv id v.src v.raw sigs := by
      have hi := hNVs.2.1
      rw [hasp_priv] at hi
      rw [hast_priv, hvnc]
      revert hi
      simp only [apcall, interpretPrivateCall_nvrecv, interpretEnterNewView,
        interpretPrivate, eA, hvote, hd]
      split_ifs <;> simp
    have hg := hgood hs
    dsimp only at hg ⊢
    rw [hvote] at hg
    simp only [Option.get!_some] at hg
    obtain ⟨hval, hfresh, hshape, hloc⟩ := hg
    refine ⟨by rw [hval, hnvr], ?_, hshape, ?_⟩
    · simp only [AbstractView.NodesSendsFresh, ast,
        ProofBuilder.semiInterpretStateExtra,
        query_sendFreshPartition_eq, seqHonest_semiInterpretNodes,
          seqHonest_nodes2]
      exact hfresh
    rintro ⟨hL, hC⟩
    generalize hpx :
      AbstractView.privateCertificateValue (apcall codec).pcertx epcertx
      ast.extra.priv ast.extra.params.view = pcertx at hC ⊢
    have hq : (fun c => ccheck c ()) = pcertx := by
      funext c
      rw [hccv, ← hpx]
      simp only [checkPrepareCertificate, AbstractView.privateCertificateValue,
        AbstractView.privateCertificateValueHelper, ast,
          ProofBuilder.semiInterpretStateExtra,
        interpretExtra, apcall, interpretPrivateCall,
          interpretCheckCurrentPrepareCertificate,
        interpretPrivate, hvw]
      split <;> simp [hL c]
    rw [hq] at hloc
    have hcons : AbstractViewChangeVote.CheckPrepareCertificateConsistent pcertx
        st.extra.second.pcerts := fun pc hpc => hC pc hpc
    obtain ⟨r1, r2, r3, r4, r5⟩ := hloc ⟨fun c => by rw [← hq], hcons⟩
    have hqc : ∀ c, ccheck c () = pcertx c := fun c => congrFun hq c
    have hq0 : ∀ c, checkPrepareCertificate st.extra.second.params.view
        st.extra.first.priv
        (applyCodec pcall0 codec).first.certx eccheck c () = pcertx c :=
      fun c => (hccv c).symm.trans (hqc c)
    have hpc' := hap st.extra.second.priv id msg sigs ccheck _
      (ViewAPI.checkViewProof unseal_)
      (ViewAPI.checkViewProof unseal_) ⟨hcq, fun _ => rfl⟩
    have hadd : (apcall codec).pcert' ast.extra.priv id msg sigs eccheck
        (ViewAPI.checkViewProof unseal_) =
        if v.pcert.isSome = true ∧
            (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).Pcert'
            st.extra.second.priv id msg sigs ccheck
              (ViewAPI.checkViewProof unseal_) ∧
            (pcertx v.pcert.get!).isSome =
              true then some v.pcert.get! else none := by
      rw [hast_priv]
      simp only [apcall, interpretPrivateCall, interpretAddPrepareCertificate,
        interpretPrivate,
        eA, hvote, hd, hq0, Option.isSome_some, Option.get!_some,
          true_and, ← hpc']
      by_cases hA : v.pcert.isSome = true ∧
          (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).Pcert'
          st.extra.second.priv id msg sigs ccheck
            (ViewAPI.checkViewProof unseal_)
      · by_cases hC : (pcertx v.pcert.get!).isSome = true
        · simp [hA, hC]
        · simp [hA, hC]
      · have : ¬ (v.pcert.isSome = true ∧
          (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).Pcert'
          st.extra.second.priv id msg sigs ccheck
            (ViewAPI.checkViewProof unseal_) ∧
            (pcertx v.pcert.get!).isSome = true) := fun h => hA ⟨h.1, h.2.1⟩
        simp only [hA, this, ↓reduceIte]
    have hvcx : (apcall codec).vcertx ast.extra.priv =
        (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).vcertx
          st.extra.second.priv := rfl
    have hpcs : ast.extra.pcerts = st.extra.second.pcerts := rfl
    rw [hvcx, hadd, hpcs]
    simp only [hqc] at r5
    refine ⟨r1, by rw [r2], r3, r4, fun hsm => ?_⟩
    have hm := r5 hsm
    refine ⟨?_, ?_⟩
    · by_cases hc : v.pcert.isSome = true ∧
          (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).Pcert'
          st.extra.second.priv id msg sigs ccheck
            (ViewAPI.checkViewProof unseal_) ∧
          (pcertx v.pcert.get!).isSome = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hm ⊢
        simp only [Option.isSome_some, Option.get!_some, true_and,
            hc.2.2, ↓reduceIte]
        exact hm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hm ⊢; exact hm
    · split_ifs at hm with hc
      · rcases Finset.mem_union.mp hm with h | h
        · exact (hcons _ h).symm
        · rw [Finset.mem_singleton] at h
          rw [Prod.mk.injEq] at h
          rw [h.1, h.2]
          exact Option.some_get! _ hc.2.2
      · exact (hcons _ hm).symm
  | _ =>
    simp only [AbstractViewChangeVote.MessageReceiveOk, iff_false,
      Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hiff
    simp [hiff, AbstractView.NewViewReceiveTransitionOk]

theorem reachable_query {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option ViewAPI.Parameters)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : Invar crypto codec st) :
    let apcall := interpretPrivateCall pcall0
    let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let qyp := AbstractProtocol2ViewChange.QueryOk
        (spec1.Qyp crypto (AbstractProtocol2ViewChange.codec1 codec)
        pcall0.first)
        (spec2.Qyp crypto (AbstractProtocol2ViewChange.codec2 codec)
        pcall0.second)

    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar qyp
      (AbstractView.QueryValid (apcall codec) crypto codec) interpretExtra
        interpretNode ViewImplementation.interface
      st id evt qy := by
  intro apcall spec1 spec2 qyp
  rintro ⟨-, hq⟩
  obtain ⟨h3, h4⟩ := hq
  simp only [spec1, spec2, AbstractEphemeralBroadcast.spec,
      AbstractViewChangeVote.spec] at h3 h4
  have h3' := h3
  have h4' := h4
  obtain ⟨-, hnodeE, hsecE, -, -, -, -, -, hlocE, -, -, -, -, -, -⟩ := h3'
  obtain ⟨hview, hnodeV, ⟨hcvl, hcvs⟩, hmono, -, -⟩ := h4'
  generalize hast :
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st
    = ast
  have hlen : ast.nodes.length = st.nodes.length := by
    rw [← hast]; simp [ProofBuilder.semiInterpretStateExtra,
                       ProofBuilder.semiInterpretNodes]
  have hanodes : ∀ i :
      Nat, ast.nodes[i]! = Option.map interpretNodeHelper st.nodes[i]! := by
    intro i; rw [← hast]; exact semiInterpretNodes_getElem! codec st i
  have hextra : ast.extra = interpretExtra codec st := by rw [← hast]; rfl
  simp only [AbstractView.QueryValid, AbstractView.QueryValidHelper]
  have hvc : (apcall codec).vcertx ast.extra.priv =
      (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).vcertx
        st.extra.second.priv := by
    rw [hextra]; rfl
  have hfresh : ∀ p, AbstractViewChangeVote.PrepareCertificateFresh
      (AbstractProtocol2ViewChange.state2 st).nodes p →
        AbstractView.NodesSendsFresh ast.nodes p := by
    intro p hp
    rw [← hast]
    simp
      only [AbstractView.NodesSendsFresh, ProofBuilder.semiInterpretStateExtra,
      query_sendFreshPartition_eq, seqHonest_semiInterpretNodes,
        seqHonest_nodes2]
    exact hp
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro node hnode
    obtain ⟨hid, hsome, rfl⟩ := honestNode_iff_get!.1 hnode
    rw [hlen] at hid
    have hs : st.nodes[id]!.isSome = true := by
      rw [hanodes] at hsome; simpa using hsome
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have han :
        ast.nodes[id]!.get! = interpretNodeHelper n := by rw [hanodes, hn]; rfl
    obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some st h1.2.2.2.2.1 id n hn
    have hl1 : (AbstractProtocol2ViewChange.state1 st).nodes.length =
        st.nodes.length := by simp [AbstractProtocol2ViewChange.state1]
    have hl2 : (AbstractProtocol2ViewChange.state2 st).nodes.length =
        st.nodes.length := by simp [AbstractProtocol2ViewChange.state2]
    have hn1 : (AbstractProtocol2ViewChange.state1 st).nodes[id]! =
        some n.first := by
      simp only [AbstractProtocol2ViewChange.state1]; rw
          [nodes1_getElem!, hn]; rfl
    have hn2 : (AbstractProtocol2ViewChange.state2 st).nodes[id]! =
        some n.second := by
      simp only [AbstractProtocol2ViewChange.state2]; rw
          [nodes2_getElem!, hn]; rfl
    obtain ⟨-, -, hncE, -⟩ := hnodeE _
        (honestNode_iff_get!.2 ⟨by rw [hl1]; exact hid, by rw [hn1]; rfl, rfl⟩)
    obtain ⟨-, -, hgc, -, hcur⟩ := (forall_honestNode_iff_get! _ _ _).1 hnodeV
        ⟨by rw [hl2]; exact hid, by rw [hn2]; rfl⟩
    rw [hn1, Option.get!_some] at hncE
    rw [hn2, Option.get!_some] at hgc hcur
    obtain ⟨-, -, hsnv⟩ := reachable_query_sendable_new_view pcall0 crypto codec
          (ProofBuilder.mapParams ViewImplementation.pp aparams) st id evt
        qy h1 ⟨hid, hs⟩ h3 h4
    rw [hast, han] at hsnv
    rw [han]
    refine ⟨?_, ?_, ?_, hsnv⟩
    · intro unseal_
      have hret : ¬ n.first.retired := by
        have := (nodesInvar_cvote st h1.2.2.2.2.1 id ⟨hid, hs⟩).1
        rwa [hn] at this
      have hnc := hncE hret unseal_
      have hcorr := commit_receive_transition_correspondence pcall0 crypto codec
        (ProofBuilder.mapParams ViewImplementation.pp aparams) st id evt qy
          unseal_ h1 ⟨hid, hs⟩ ⟨h3, h4⟩
      have hcs : (AbstractEphemeralBroadcast.summarize
          (AbstractProtocol2ViewChange.nodes1 st.nodes) unseal_).csend =
            computeCommitSend st.nodes :=
        (commit_send_bridge_invar st h1.2.2.2.2.1).2.1
      simp only [AbstractEphemeralBroadcast.NowCommitOkAt,
        AbstractEphemeralBroadcast.proxy_old,
        AbstractProtocol2ViewChange.state1, hcs,
          ← AbstractProtocol2ViewChange.nodes1_spec] at hnc
      simp only [hn, Option.get!_some] at hcorr
      rw [hast] at hcorr
      simp only [AbstractView.NowCommitOkAt]
      have hnci :
          (ViewImplementation.interface codec evt qy).nowCommit unseal_ =
          qy.first.nowCommit (EphemeralBroadcastAPI.checkViewProof unseal_) :=
            rfl
      have hsend : (AbstractView.proxy (apcall codec) crypto ast
          (interpretNodeHelper n)).extra.send = st.extra.first.send := by
        simp only [AbstractView.proxy_old, hextra, interpretExtra]
      rw [hnci, hsend]
      exact ⟨hnc.1.trans hcorr.symm, fun h => (hnc.2 h).2.2.2⟩
    · simp only [ViewImplementation.interface, hgc, interpretNodeHelper]
      by_cases hsd : n.second.send.isSome = true
      · simp [hsd, Option.some_get! _ hsd]
      · simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at hsd
        simp [hsd]
    · simp only [ViewImplementation.interface, hcur, interpretNodeHelper, hvpm]
  ·
    intro epcertx ccheck vproof
    simp only [AbstractView.CheckViewProofLocalizesAt]
    intro hl
    have := hcvl (AbstractView.privateCertificateValue (apcall codec).pcertx
      epcertx ast.extra.priv ast.extra.params.view) ccheck vproof hl
    simp only [AbstractProtocol2ViewChange.state2] at this
    simp only [hvc]
    simp only [ViewImplementation.interface]
    obtain ⟨e1, e2⟩ := this
    refine ⟨by rw [e1], fun hs => ?_⟩
    obtain ⟨f1, f2⟩ := e2 hs
    refine ⟨f1, fun hs' => ?_⟩
    obtain ⟨g1, g2, g3, -⟩ := f2 hs'
    refine ⟨g1, g2, ?_⟩
    rw [← g3]
    simp [Option.isSome_iff_ne_none.mp g1]
  · intro vproof pcertx
    simp only [hvc]
    intro hs
    exact hfresh _ (hcvs vproof pcertx hs)
  · intro cert hc
    obtain ⟨e1, e2⟩ := hsecE cert hc
    refine ⟨by rw [hextra]; exact e1, ?_⟩
    exact e2.trans (by rw [hextra]; rfl)
  · intro cert
    rw [hextra]
    exact hlocE cert
  · intro e e' priv vproof hm
    exact hmono e e' priv.extra.second.priv vproof hm
  · intro u u' priv i msg sigs hu
    have : u = u' := by funext vp; ext x : 2; cases x; exact hu vp
    rw [this]
  · intro c c' priv i msg sigs hc
    have : c = c' := by funext vp; ext x; cases x; exact hc vp
    rw [this]

theorem p_cert_eqv_sym (a : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (b : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h1 : AbstractView.CheckPrepareCertificateEquivalence a b) :
    AbstractView.CheckPrepareCertificateEquivalence b a := by
  intro pcert
  exact (h1 pcert).symm

theorem p_cert_eqv_refl (a : ViewChangeVoteAPI.CheckPrepareCertificateQ) :
    AbstractView.CheckPrepareCertificateEquivalence a a := by
  intro pcert
  rfl

theorem v_proof_eqv_sym (a : ViewAPI.CheckViewProofQ)
    (b : ViewAPI.CheckViewProofQ)
    (h1 : AbstractView.CheckViewProofEquivalence a b) :
    AbstractView.CheckViewProofEquivalence b a := by
  intro pf
  exact (h1 pf).symm

theorem v_proof_eqv_refl (a : ViewAPI.CheckViewProofQ) :
    AbstractView.CheckViewProofEquivalence a a := by
  intro pf
  rfl

theorem p_cert_eqv_trans (a : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (b : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (c : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h1 : AbstractView.CheckPrepareCertificateEquivalence a b)
    (h2 : AbstractView.CheckPrepareCertificateEquivalence b c) :
    AbstractView.CheckPrepareCertificateEquivalence a c := by
  intro pcert
  exact (h1 pcert).trans (h2 pcert)

theorem unseal_eqv_sym (a : PreprepareAPI.UnsealQ) (b : PreprepareAPI.UnsealQ)
    (h1 : AbstractView.UnsealEquivalent a b) :
    AbstractView.UnsealEquivalent b a := by
  intro vproof
  exact (h1 vproof).symm

theorem unseal_eqv_refl (a : PreprepareAPI.UnsealQ) :
    AbstractView.UnsealEquivalent a a := by
  intro vproof
  rfl

theorem av_queryEquivalence_iff_eq (q q' : ViewAPI.Query) :
    AbstractView.QueryEquivalence q q' ↔ q = q' := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    cases q; cases q'
    simp only at h1 h2 h3 h4 h5 h6
    congr 1
    · funext u; exact h1 u u (fun _ => rfl)
    · funext u; exact h3
    · funext u; exact h2
    · funext c; ext u : 2; exact h4 c
    · funext c v; ext u : 2; exact h5 c c v v ⟨fun _ => rfl, fun _ => rfl⟩
    · funext c pf; ext u : 2; exact h6 c c (fun _ => rfl) pf
  · rintro rfl
    refine ⟨?_, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · intro c c' hc
      have : c = c' := by funext pf; ext u : 2; exact hc pf
      rw [this]
    · rintro c c' v v' ⟨hc, hv⟩
      have e1 : c = c' := by funext pf; ext u : 2; exact hc pf
      have e2 : v = v' := by funext pf; ext u; exact hv pf
      rw [e1, e2]
    · intro c c' hc pf
      have e1 : c = c' := by funext pf; ext u : 2; exact hc pf
      rw [e1]
      rfl

theorem vc_queryEquivalence_eq (q q' : ViewChangeVoteAPI.Query)
    (h : AbstractViewChangeVote.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases q; cases q'
  simp only at h1 h2 h3 h4 h5 h6 h7
  congr 1
  · funext u; exact h1
  · funext u; exact h3
  · ext u; exact h2
  · funext u; exact h6
  · funext c v; ext u : 2; exact h5 c c v v ⟨fun _ => rfl, fun _ => rfl⟩
  · funext c pf; ext u : 2; exact h7 c c (fun _ => rfl) pf
  · funext c v; ext u : 2; exact h4 c c v v ⟨fun _ => rfl, fun _ => rfl⟩

theorem eb_queryEquivalence_eq (q q' : EphemeralBroadcastAPI.Query)
    (h : AbstractEphemeralBroadcast.QueryEquivalence q q') :
    q = { q' with nowPrepare := q.nowPrepare } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases q with
  | mk cl gp cp cc np nc nev ic gc =>
    cases q'
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    congr 1
    · funext u; exact h1
    · funext u; exact h2
    · funext c; ext u : 2; exact h3 c
    · funext c; ext u : 2; exact h4 c
    · funext c; exact h5 c c (fun _ => rfl)
    · funext u ok; exact h6 u u ok ok ⟨fun _ => rfl, rfl⟩
    · funext u; exact h7
    · funext u; exact h8

theorem join_queryEquivalence_eqF (qy qy' : Query)
    (h : AbstractProtocol2ViewChange.Equivalence
      AbstractEphemeralBroadcast.QueryEquivalence
      AbstractViewChangeVote.QueryEquivalence qy qy') : qy =
      { first := { qy'.first with nowPrepare := qy.first.nowPrepare }, second :=
         qy'.second } := by
  obtain ⟨h1, h2⟩ := h
  cases qy
  simp only at h1 h2 ⊢
  rw [← vc_queryEquivalence_eq _ _ h2, ← eb_queryEquivalence_eq _ _ h1]

theorem view_impl_context_eqvF {M : Type} (codec : Codec.Bytes M)
    (evt : Event) (qy qy' : Query) (ctx : ViewAPI.Context)
    (h : AbstractProtocol2ViewChange.Equivalence
      AbstractEphemeralBroadcast.QueryEquivalence
      AbstractViewChangeVote.QueryEquivalence qy qy') :
    ViewImplementation.context codec evt qy ctx =
      ViewImplementation.context codec evt qy' ctx := by
  rw [join_queryEquivalence_eqF qy qy' h]
  rfl

theorem view_impl_interface_eqvF {M : Type} (codec : Codec.Bytes M)
    (evt : Event) (qy qy' : Query) (h : AbstractProtocol2ViewChange.Equivalence
      AbstractEphemeralBroadcast.QueryEquivalence
      AbstractViewChangeVote.QueryEquivalence qy qy') :
    ViewImplementation.interface codec evt qy =
      ViewImplementation.interface codec evt qy' := by
  rw [join_queryEquivalence_eqF qy qy' h]
  rfl

theorem join_contextEquivalence_reflF (ctx : Context) :
    AbstractProtocol2ViewChange.Equivalence
      (fun c c' : EphemeralBroadcastAPI.Context => c = c')
      (fun c c' : ViewChangeVoteAPI.Context => c = c') ctx ctx :=
  ⟨rfl, rfl⟩

theorem av_contextEquivalence_eq (ctx ctx' : ViewAPI.Context)
    (h : AbstractView.ContextEquivalence ctx ctx')
    (hr : ctx.pp.retire = ctx'.pp.retire) : ctx = ctx' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨⟨i, u, r⟩, c⟩ := ctx
  obtain ⟨⟨i', u', r'⟩, c'⟩ := ctx'
  simp only at h1 h2 h3 hr
  have e1 : i = i' := by funext x; exact h1
  have e2 : u = u' := by funext p; ext x : 2; exact h2 p
  have e3 : c = c' := by funext p; ext x : 2; exact h3 p
  rw [e1, e2, e3, hr]

theorem abs_nextNodes_getElem!
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem transition1_restricted {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h2 : QueryValidity args) :
    AbstractProtocol2ViewChange.transition1 args.codec args.ctx0 args.st
      { base := ProofBuilder.restrictTransition ViewImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base,
        abs := args.tr.abs } =
      transition1 args.crypto args.codec args.tr args.ctx0 args.qy := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2ViewChange.transition1,
      AbstractProtocol2ViewChange.wrapTransition,
      AbstractProtocol2ViewChange.lockstep1, ProofBuilder.restrictTransition,
      transition1, base1, hb]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    have h3' : args.st.nodes[dest].isSome = true := by
      have := hv.2; rwa [getElem!_pos args.st.nodes dest hv.1] at this
    simp [AbstractProtocol2ViewChange.transition1,
      AbstractProtocol2ViewChange.wrapTransition,
      ProofBuilder.restrictTransition, transition1, base1, hb, hq, hv, h3']
  · have hqn : args.qy = none := by
      have := h2.1; rw [hb] at this
      cases hq : args.qy with
      | none => rfl
      | some q => rw [hq] at this; exact absurd (this.mpr rfl) hv
    simp [AbstractProtocol2ViewChange.transition1,
      AbstractProtocol2ViewChange.wrapTransition,
      ProofBuilder.restrictTransition, transition1, base1, hb, hqn]

theorem child_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) : AbstractEphemeralBroadcast.HonestContextStep
      (AbstractProtocol2ViewChange.state1 args.st)
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy) := by
  unfold AbstractEphemeralBroadcast.HonestContextStep
    AbstractEphemeralBroadcast.ContextStep
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp only [transition1, base1, hb]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    obtain ⟨-, -, hro, -⟩ := eb_step_is_rule_local args dest ctx l hb hv h2 h1
    obtain ⟨hevce, hebvc, -, -⟩ :=
        context_ok_persists args h1 h2 hctx dest ctx l hb hv
    obtain ⟨l1, e1, -⟩ := transition1_eq_node_next_local args dest ctx l hb q hq
    rw [e1] at hro ⊢
    intro _
    have hvc := ebValidContext_iff args.st.nodes ctx.pp.unseal_
    refine ⟨by simpa [ViewImplementation.context,
        AbstractProtocol2ViewChange.state1] using hevce,
      by simpa [ViewImplementation.context,
        AbstractProtocol2ViewChange.state1] using
          hvc.mpr hebvc, fun node hn => ?_⟩
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
    have e2 : (AbstractProtocol2ViewChange.state1 args.st).nodes[dest]!.get! =
        args.st.nodes[dest]!.get!.first := by
      show (AbstractProtocol2ViewChange.nodes1 args.st.nodes)[dest]!.get! = _
      rw [nodes1_getElem!]
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
      rw [hn]; rfl
    rw [e2]; exact hro
  · simp only [transition1, base1, hb]
    rw [(lockstep1_local args.codec dest _ l).choose_spec]
    intro hn
    exfalso
    apply hv
    have := honestNode_iff_guard.1 hn
    rw [AbstractProtocol2ViewChange.state1,
      ← AbstractProtocol2ViewChange.nodes1_spec,
      nodes1_getElem!, Option.isSome_map] at this
    exact this

theorem vc_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) : AbstractViewChangeVote.ContextStep
      (AbstractProtocol2ViewChange.state2 args.st)
      (AbstractProtocol2ViewChange.transition2 args.codec args.ctx0 args.st
        { base := ProofBuilder.restrictTransition ViewImplementation.context
            args.crypto args.codec args.ctx0 args.qy args.tr.base,
          abs := args.tr.abs }) := by
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  unfold AbstractViewChangeVote.ContextStep
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2ViewChange.transition2,
      AbstractProtocol2ViewChange.wrapTransition,
      AbstractProtocol2ViewChange.lockstep2, ProofBuilder.restrictTransition]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    obtain ⟨-, -, hvc, -⟩ :=
        context_ok_persists args h1 h2 hctx dest ctx l hb hv
    rw [task_transition2_local args dest ctx l hb q hq] at hvc
    rw [← hb, task_j_transition2_local args dest ctx l hb q hq hv args.ctx0]
    generalize ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx =
        C at hvc ⊢
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
    rw [e2] at hvc ⊢
    exact fun _ => (task_viewChangeValidContext_nodes2 _ _).mp hvc
  · simp only [AbstractProtocol2ViewChange.transition2,
      ProofBuilder.restrictTransition,
      AbstractProtocol2ViewChange.wrapTransition, hv, ↓reduceIte]
    rw [(lockstep2_local args.codec dest _ l).choose_spec]
    intro hn
    exfalso
    apply hv
    have := honestNode_iff_guard.1 hn
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, ← hl2,
      Option.isSome_map] at this
    exact this

theorem traversal {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option ViewAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams := by
  unfold Traverses ProofBuilder.TransparentSemiReducedConditions
  refine ⟨Orders.nat_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun st tr qy ⟨hinv, hqv, hcs⟩ =>
      let args : NextArgs M1 M2 P1 P2 Nonce :=
        ⟨crypto, ProofBuilder.mapParams ViewImplementation.pp aparams, codec,
          (AbstractProtocol2ViewChange.spec (NN := Nonce)
            (AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1))
            (AbstractViewChangeVote.spec (Private := P2) (Message := M2))).ctx0,
          pcall0, st, tr, qy⟩
      ⟨(transition1_restricted args hqv).symm ▸
        child_context_step args hinv hqv hcs,
        vc_context_step args hinv hqv hcs⟩⟩
  · refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · simp only [AbstractView.spec, av_queryEquivalence_iff_eq]; exact eq_comm
    · simp only [AbstractView.spec, av_queryEquivalence_iff_eq]; rintro
          ⟨rfl, rfl⟩; rfl
  · intro evt ctx qy qy' h
    rw [view_impl_context_eqvF codec evt qy qy' ctx h]
    exact join_contextEquivalence_reflF _
  · intro evt qy qy' h
    show AbstractView.QueryEquivalence _ _
    rw [view_impl_interface_eqvF codec evt qy qy' h, av_queryEquivalence_iff_eq]
  · rintro evt qy ctx ctx' ⟨-, h⟩
    have e : ViewImplementation.context codec evt qy ctx' =
        ViewImplementation.context codec evt qy
          { ctx' with pp := { ctx'.pp with retire := ctx.pp.retire } } := rfl
    rw [e, ← av_contextEquivalence_eq ctx
      { ctx' with pp := { ctx'.pp with retire := ctx.pp.retire } } h rfl]
    exact join_contextEquivalence_reflF _
  · intro st id evt qy qy' h
    have h' : qy = qy' := (av_queryEquivalence_iff_eq qy qy').mp h
    rw [h']
  · intro st
    exact reachable_state pcall0 crypto codec aparams st
  · intro st id evt qy h
    exact reachable_query pcall0 crypto codec aparams st id evt qy h.1 h
  · intro st tr qy
    rintro ⟨hinv, hqv, hcs⟩
    let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, ProofBuilder.mapParams ViewImplementation.pp aparams, codec,
        (AbstractProtocol2ViewChange.spec (NN := Nonce)
          (AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1))
          (AbstractViewChangeVote.spec (Private := P2) (Message := M2))).ctx0,
            pcall0, st, tr, qy⟩
    have hqv' : QueryValidity args := hqv
    have hS := (simplify_next args hqv').2
    intro brtr rtr ast atr st'
    have hst' : st' = next args := hS
    rw [hst']
    have hcs' : ContextStepArgs args := hcs
    refine ⟨reachable_invar_next args hinv hqv' hcs', ?_⟩
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact reachable_global_nextExtra args trivial
    | local_ dest ctx l =>
      have hE := reachable_node_nextExtra args hinv hqv'
          (reachable_invar_next args hinv hqv' hcs') trivial hcs'
      simp only [args] at hE
      change interpretExtra codec (next args) =
        AbstractView.nextBase ((interpretPrivateCall pcall0) codec)
          crypto codec ast atr
      simp only [AbstractView.nextBase_old, atr]
      split_ifs with hd
      · exact hE hd
      · have hd' :
            ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
          simpa only [ast, ProofBuilder.semiInterpretStateExtra, refinement,
            ProofBuilder.semiInterpretNodes_spec, semiInterpretNodes_getElem!,
            Option.isSome_map] using hd
        have hN : next args = st := by
          simp only [next, nextNodes, nextExtra, args, hd', ↓reduceIte]
          simp
        rw [hN]
        rfl
  · intro st tr qy id h
    obtain ⟨hinv, hqv, hid1, hid2, hcs⟩ := h
    have hn : st.nodes[id]!.get hid2 = st.nodes[id]!.get! := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid2
      simp only [hx, Option.get_some, Option.get!_some]
    dsimp only
    rw [hn]
    let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, ProofBuilder.mapParams ViewImplementation.pp aparams, codec,
        (AbstractProtocol2ViewChange.spec (NN := Nonce)
          (AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1))
          (AbstractViewChangeVote.spec (Private := P2) (Message := M2))).ctx0,
            pcall0, st, tr, qy⟩
    have hqv' : QueryValidity args := hqv
    have hS := (simplify_next args hqv').2
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => rfl
    | local_ d c l =>
      have hcs' : ContextStepArgs args := hcs
      have hR :=
          reachable_node_next_local args id hinv ⟨hid1, hid2⟩ hqv' trivial hcs'
            (reachable_invar_next args hinv hqv' hcs')
      generalize hst' : ProofBuilder.next _ _ _ st _ = st' at hS ⊢
      have hnodes : st'.nodes = ProofBuilder.nextNodes
            ((AbstractProtocol2ViewChange.spec (NN := Nonce)
                AbstractEphemeralBroadcast.spec
                AbstractViewChangeVote.spec).node' crypto codec pcall0) st
          ⟨ProofBuilder.restrictTransition ViewImplementation.context crypto
            codec args.ctx0 qy (.local_ d c l), abs⟩ := by
        rw [← hst']
        simp only [ProofBuilder.next]
        rfl
      have hx : st'.nodes[id]!.get! =
            ((AbstractProtocol2ViewChange.spec (NN := Nonce)
              AbstractEphemeralBroadcast.spec AbstractViewChangeVote.spec).node'
              crypto codec pcall0) st
          ⟨ProofBuilder.restrictTransition ViewImplementation.context crypto
            codec args.ctx0 qy (.local_ d c l), abs⟩ id st.nodes[id]!.get! := by
        rw [hnodes, abs_nextNodes_getElem!]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid2
        simp only [hx, Option.map_some, Option.get!_some]
      rw [← hx, hS]
      exact hR
  · intro atask st tr qy
    exact reachable_task_top ⟨crypto, _, codec, _, pcall0, st, tr, qy⟩ atask rfl

noncomputable def proof {M1 M2 P1 P2 Nonce : Type} : ProofBuilder.Edge Nonce Nat
          (sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (JoinToView.U2 M1 M2))
          (AbstractView.sig
          (Codec.Bytes (JoinToView.U2 M1 M2) → AbstractView.PrivateCall
          (Private P1 P2)) (Private P1 P2) (JoinToView.U2 M1 M2)) :=
  let spec1 := @AbstractEphemeralBroadcast.spec P1 M1 Nonce
  let spec2 := @AbstractViewChangeVote.spec P2 M2 Nonce

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
            (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters))
          (ProofBuilder.Params.Agree
            (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters)),
        vx := AbstractProtocol2ViewChange.spec spec1 spec2 },
    aspec := AbstractView.proofSpec,
    apcall := @interpretPrivateCall M1 M2 P1 P2,
    prog := ViewImplementation.edge,
    cContextStep := AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractEphemeralBroadcast.contextStep AbstractViewChangeVote.contextStep,
    aContextStep := AbstractView.contextStep }

theorem param_refinement {M1 M2 P1 P2 Nonce : Type}
    (aparams : List (Option ViewAPI.Parameters))
    (h1 : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).cspec.ParamsOk (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).prog.pp aparams) := by
  have hpp : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).prog.pp = ViewImplementation.pp := rfl
  rw [hpp]
  obtain ⟨pub, hpub⟩ := h1
  refine ⟨⟨⟨pub.leader0, pub.view⟩, fun k q hq => ?_⟩,
    ⟨⟨pub.duration0, pub.view⟩, fun k q hq => ?_⟩⟩
  · rw [cp0_eq] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    have h := hpub k a ha
    exact EphemeralBroadcastAPI.PublicParameters.ext
      (congrArg ViewAPI.PublicParameters.leader0 h)
      (congrArg ViewAPI.PublicParameters.view h)
  · rw [cp1_eq] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    have h := hpub k a ha
    exact ViewChangeVoteAPI.PublicParameters.ext
      (congrArg ViewAPI.PublicParameters.duration0 h)
      (congrArg ViewAPI.PublicParameters.view h)

theorem proof_ok {M1 M2 P1 P2 Nonce : Type} [DecidableEq M1] [DecidableEq M2] :
    ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact
      ⟨fun h => param_refinement params h, traversal pcall crypto codec params⟩

theorem proof_from {M1 M2 P1 P2 Nonce : Type} [DecidableEq M1]
    [DecidableEq M2] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
          (ProofBuilder.Params.UI dir))
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h => ViewImplementation.pp_ui h⟩

end ViewRestriction
