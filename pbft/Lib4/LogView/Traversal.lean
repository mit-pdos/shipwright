import Lib4.LogView.NodeLocal
import Lib4.LogView.Task
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open ProtocolDefinitions (ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

theorem sendFreshPartition_align {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (p : Option ValueCertificate) : AbstractLogView.sendFreshPartition
      (ProofBuilder.semiInterpretNodes interpretNode codec st) p =
    AbstractViewChangeVote.sendFreshPartition
      (AbstractProtocol2ViewChange.nodes2 st.nodes) p := by
  have hl := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  apply List.ext_getElem
  · simp [AbstractLogView.sendFreshPartition_spec,
      AbstractViewChangeVote.sendFreshPartition_spec, hl, ← hl2]
  · intro i h1 h2
    have hi : i < st.nodes.length := by
      simpa [AbstractLogView.sendFreshPartition_spec, hl] using h1
    simp only [AbstractLogView.sendFreshPartition,
      AbstractViewChangeVote.sendFreshPartition,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have e := semiInterpretNodes_getElem! codec st i
    have e2 := nodes2_getElem! st.nodes i
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at e
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at e2
    simp only [e, e2]
    rcases st.nodes[i] with _ | n
    · rfl
    · rcases hs : n.second.send with _ | o
      · simp [interpretNodeHelper, hs]
      · rcases o with _ | c <;>
          simp [interpretNodeHelper, hs, AbstractLogView.SendFresh,
            AbstractViewChangeVote.SendFresh]

theorem traversal_query {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQuery crypto codec
      (Invar pcall0) (vx.Qyp crypto codec pcall0)
      (AbstractLogView.QueryValid (interpretPrivateCall pcall0 codec) codec)
        interpretExtra interpretNode
      LogViewImplementation.interface := by
  intro vx st id evt qy ⟨hinv, hq⟩
  have hEL : AbstractEphemeralLog.QueryValid
      (pcall0.first (AbstractProtocol2ViewChange.codec1 codec))
      (AbstractProtocol2ViewChange.codec1 codec)
      (AbstractProtocol2ViewChange.state1 st) id evt qy.first := hq.1
  have hVC : AbstractViewChangeVote.QueryValid
      (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
      (AbstractProtocol2ViewChange.codec2 codec)
      (AbstractProtocol2ViewChange.state2 st) id evt qy.second := hq.2
  clear hq
  have hVC0 := hVC
  obtain ⟨hE1, hE2, hE3, hE4, hE5, -, -, hE8, -, -, -, hE12, hE13, hE15⟩ := hEL
  simp only [AbstractViewChangeVote.QueryValid,
      AbstractViewChangeVote.QueryValidHelper] at hVC
  obtain ⟨hVview, hVnode, hVrecv, -, hVvnc, -⟩ := hVC
  have hc1 : SumCodec2View.codec1 codec =
      AbstractProtocol2ViewChange.codec1 codec := rfl
  have hc2 : SumCodec2View.codec2 codec =
      AbstractProtocol2ViewChange.codec2 codec := rfl
  have hlen := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  have hl1 := state1_nodes_length st
  have hl2 := state2_nodes_length st
  have hview : st.extra.first.params.view = st.extra.second.params.view :=
      hinv.1.1
  have hhon : id <
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes.length ∧
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st).nodes[id]!.isSome = true →
      id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    intro ⟨a, b⟩
    simp only [ProofBuilder.semiInterpretStateExtra] at a b
    rw [hlen] at a
    rw [semiInterpretNodes_getElem!, Option.isSome_map] at b
    exact ⟨a, b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro hg
    obtain ⟨hi, hs⟩ := honestNode_iff_guard.1 hg
    obtain ⟨hi', hs'⟩ := hhon ⟨hi, hs⟩
    have h := hE12 ⟨_, honestNode_of_guard ⟨by rw [hl1]; exact hi',
      by rw [state1_node, Option.isSome_map]; exact hs'⟩⟩
    intro u
    obtain ⟨hA, hB⟩ := h u
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
      interpretPrivateCall,
      interpretPrivate, applyCodec, LogViewImplementation.interface, hc1]
    simp only [AbstractProtocol2ViewChange.state1] at hA hB
    refine ⟨fun hn => ?_, ?_⟩
    · have := hA hn
      cases evt with
      | message msg sigs => exact ⟨this.1, this.2.2.1, this.2.2.2⟩
      | _ => exact this.elim
    · cases evt with
      | message msg sigs =>
        intro hs2
        rw [hB hs2]
        simp
      | _ => trivial
  ·
    intro node hnode
    obtain ⟨hi, hs, rfl⟩ := honestNode_iff_get!.1 hnode
    obtain ⟨hi', hs'⟩ := hhon ⟨hi, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs'
    have h := hE13 n.first (honestNode_iff_get!.2 ⟨by rw [hl1]; exact hi',
      by rw [state1_node, Option.isSome_map]; exact hs', by
                                                       rw [state1_node, hn];
                                                        rfl⟩)
    simp only [AbstractProtocol2ViewChange.state1,
        AbstractEphemeralLog.HeldCommitInValues] at h
    simp only [ProofBuilder.semiInterpretStateExtra,
      AbstractLogView.HeldCommitInValues,
      semiInterpretNodes_getElem!, hn, interpretExtra]
    simpa [interpretNodeHelper] using h
  ·
    obtain ⟨hRL, hRS⟩ := hVrecv
    refine ⟨?_, ?_⟩
    · intro epcertx ccheck vproof
      simp only [AbstractLogView.CheckViewProofLocalizesAt]
      intro hloc
      have h := hRL _ ccheck vproof hloc
      simp only [AbstractProtocol2ViewChange.state2] at h
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretPrivateCall,
        interpretPrivate, applyCodec, LogViewImplementation.interface, hc2]
      obtain ⟨e1, e2⟩ := h
      refine ⟨e1, fun hs => ?_⟩
      obtain ⟨f1, f2⟩ := e2 hs
      refine ⟨f1, fun hs2 => ?_⟩
      obtain ⟨g1, g2, g3, -⟩ := f2 hs2
      refine ⟨g1, g2, ?_⟩
      have hn :
          ¬ ((qy.second.checkReceivedMessage ccheck vproof ()).get!.isNone =
          true) := by
        rw [Option.isNone_iff_eq_none]; intro hn; rw [hn] at g1; cases g1
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact g3
    · intro vproof pcertx
      dsimp only
      intro hs
      have h := hRS vproof pcertx hs
      simp only [AbstractViewChangeVote.PrepareCertificateFresh,
        AbstractProtocol2ViewChange.state2] at h
      simp only [AbstractLogView.NodesSendsFresh,
        ProofBuilder.semiInterpretStateExtra,
        seqHonest_semiInterpretNodes, seqHonest_nodes2,
          sendFreshPartition_align]
      exact h
  ·
    intro hon eccheck vccheck epcertx hloc
    obtain ⟨hi', hs'⟩ := hhon (honestNode_iff_guard.1 hon)
    have hon2 : id < (AbstractProtocol2ViewChange.state2 st).nodes.length ∧
        (AbstractProtocol2ViewChange.state2 st).nodes[id]!.isSome = true := by
      rw [hl2, state2_node, Option.isSome_map]; exact ⟨hi', hs'⟩
    obtain ⟨-, hns, -⟩ := (forall_honestNode_iff_get! _ _ _).1 hVnode hon2
    have hns2 := (hns (LogViewImplementation.checkCertificate qy.second.getView
      qy.first.checkPrepareCertificate eccheck) vccheck
        (AbstractLogView.privateCertificateValue
        (interpretPrivateCall pcall0 codec).pcertx epcertx
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st).extra.priv
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
          st).extra.params.view)).2
    have hlocq : AbstractViewChangeVote.CheckPrepareCertificateLocalizes
        (LogViewImplementation.checkCertificate qy.second.getView
            qy.first.checkPrepareCertificate eccheck)
        (AbstractLogView.privateCertificateValue
          (interpretPrivateCall pcall0 codec).pcertx epcertx
          (ProofBuilder.semiInterpretStateExtra codec
            interpretExtra interpretNode st).extra.priv
          (ProofBuilder.semiInterpretStateExtra codec
            interpretExtra interpretNode st).extra.params.view) := by
      intro cert
      simp only [AbstractProtocol2ViewChange.state2] at hVview
      simp only [LogViewImplementation.checkCertificate,
        AbstractLogView.privateCertificateValue,
        AbstractLogView.privateCertificateValueHelper,
          ProofBuilder.semiInterpretStateExtra,
        interpretExtra, interpretPrivateCall, interpretPrivate,
          applyCodec, hVview]
      by_cases hcv : cert.view = st.extra.second.params.view
      · simp only [hcv, ↓reduceIte]; exact hE1 cert
      · simp only [hcv, ↓reduceIte]; exact hloc cert
    show AbstractLogView.CheckSendableNewViewMessageOkAt _ _
      (qy.second.nowSendableMessage _ vccheck ()) epcertx
    unfold AbstractLogView.CheckSendableNewViewMessageOkAt
    dsimp only
    revert hns2 hlocq
    generalize qy.second.nowSendableMessage
      (LogViewImplementation.checkCertificate qy.second.getView
      qy.first.checkPrepareCertificate eccheck) vccheck () = nsm
    generalize AbstractLogView.privateCertificateValue
      (interpretPrivateCall pcall0 codec).pcertx epcertx
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st).extra.priv
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).extra.params.view = qcertx
    intro hns2 hlocq
    simp only [AbstractViewChangeVote.proxy, AbstractProtocol2ViewChange.state2]
        at hns2
    simp only [interpretPrivateCall, applyCodec,
      ProofBuilder.semiInterpretStateExtra,
      interpretExtra, interpretPrivate, hc2]
    have hmem : ∀ x, x ∈ st.extra.second.pcerts →
        x ∈ pcertsOf st.extra.second.pcerts := fun x hx => hx
    refine ⟨fun hs => ?_, fun ⟨hs, hcons⟩ => ?_⟩
    · have h := hns2 hs
      cases evt with
      | message msg sigs => exact h.2.2.1
      | _ => exact h.elim
    · have h := hns2 hs
      cases evt with
      | message msg sigs =>
        obtain ⟨-, -, -, h4⟩ := h
        obtain ⟨p1, p2, p3, p4, p5⟩ :=
            h4 ⟨hlocq, fun p hp => hcons p (hmem p hp)⟩
        refine ⟨p1, p2, p3, p4, fun hs2 => ?_⟩
        have hm := p5 (p2 ▸ hs2)
        rw [← p3 hs2]
        by_cases hc :
            ((pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).vote msg
            sigs).get!.pcert.isSome = true ∧
          (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).Pcert'
            st.extra.second.priv id msg sigs
            (LogViewImplementation.checkCertificate qy.second.getView
              qy.first.checkPrepareCertificate eccheck) vccheck ∧
          (qcertx
            ((pcall0.second (AbstractProtocol2ViewChange.codec2 codec)).vote msg
            sigs).get!.pcert.get!).isSome = true
        · simp only [hc, and_self, ↓reduceIte] at hm
          rcases Finset.mem_union.mp hm with hm | hm
          · exact hcons _ (hmem _ hm)
          · rw [Finset.mem_singleton] at hm
            obtain ⟨ha, hb⟩ := Prod.mk.inj hm
            rw [ha, hb]
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc.2.2
            rw [hv]; rfl
        · simp only [hc, ↓reduceIte] at hm
          exact hcons _ (hmem _ hm)
      | _ => exact h.elim
  ·
    intro cert hc
    have := hE2 cert hc
    simp only [AbstractProtocol2ViewChange.state1] at this
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra]
    rw [this, hview]
  · intro cert
    exact hE1 cert
  · intro cert ⟨a, c, d⟩
    exact hE3 cert ⟨a, c, d⟩
  · intro cert a
    exact hE4 cert a
  · exact hE5
  · intro u u' priv nid msg sigs hu
    exact hE8 u u' priv.extra.first.priv nid msg sigs hu
  · intro node hnode hc
    obtain ⟨hi, hs, rfl⟩ := honestNode_iff_get!.1 hnode
    obtain ⟨hi', hs'⟩ := hhon ⟨hi, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs'
    have h := hE15 n.first (honestNode_iff_get!.2 ⟨by rw [hl1]; exact hi',
      by rw [state1_node, Option.isSome_map]; exact hs', by
                                                       rw
                                                        [state1_node, hn]; rfl⟩)
      (by
        simp only [ProofBuilder.semiInterpretStateExtra,
          semiInterpretNodes_getElem!, hn] at hc
        simpa [interpretNodeHelper] using hc)
    exact h
  ·
    intro hon vccheck eccheck hnv
    obtain ⟨hi', hs'⟩ := hhon (honestNode_iff_guard.1 hon)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs'
    have hon2 : id < (AbstractProtocol2ViewChange.state2 st).nodes.length ∧
        (AbstractProtocol2ViewChange.state2 st).nodes[id]!.isSome = true := by
      rw [hl2, state2_node, Option.isSome_map]; exact ⟨hi', hs'⟩
    obtain ⟨-, hns, -⟩ := (forall_honestNode_iff_get! _ _ _).1 hVnode hon2
    have hcc : LogViewImplementation.checkCertificate qy.second.getView
        qy.first.checkPrepareCertificate
        eccheck = checkPrepareCertificate st.extra.second.params.view
          st.extra.first.priv
          (pcall0.first (SumCodec2View.codec1 codec)).certx eccheck := by
      funext cert; ext u : 2
      cases u
      simp only [AbstractProtocol2ViewChange.state2] at hVview
      simp only [LogViewImplementation.checkCertificate,
          checkPrepareCertificate, hVview]
      split_ifs
      · exact hE1 cert
      · rfl
    have hiff := (hns (LogViewImplementation.checkCertificate qy.second.getView
      qy.first.checkPrepareCertificate eccheck) vccheck (fun _ => none)).1
    show (qy.second.nowSendableMessage _ vccheck ()).isSome = true
    apply hiff.mpr
    rw [hcc]
    cases evt with
    | message msg sigs =>
      simp only [AbstractLogView.NewViewReceiveTransitionOk,
        interpretPrivateCall,
        interpretEnterNewView, ProofBuilder.semiInterpretStateExtra,
          interpretExtra,
        interpretPrivate, applyCodec] at hnv
      split_ifs at hnv with hg hm
      · obtain ⟨-, -, -, -, hdv⟩ := hg
        have hd2 : ((AbstractProtocol2ViewChange.codec2 codec).dec msg).isSome =
            true := by
          simp only [AbstractProtocol2ViewChange.codec2,
            AbstractProtocol2ViewChange.decode2, SumCodec2View.decode2]
          split at hdv
          · rename_i v hv; rw [hv]; rfl
          · exact hdv.elim
        have hsn : ∀ o : Option Node,
            (match o with | some n => some n.second | none => none) =
            Option.map (fun n => n.second) o := fun o => by cases o <;> rfl
        have hms : decide (MajorityViewChangeSent st.nodes) = decide
            (AbstractViewChangeVote.MajoritySent
              (AbstractProtocol2ViewChange.nodes2 st.nodes)) := by
          simp only [decide_eq_decide]; exact majoritySent_aligns st.nodes
        have hl2' := AbstractProtocol2ViewChange.nodes2_spec st.nodes
        simp only [AbstractViewChangeVote.MessageReceiveOk] at hm ⊢
        obtain ⟨-, hv, hsrc, hmaj, hmo, hnr, hvnc⟩ := hm
        rw [hms] at hmaj
        simp only [hn, Option.get!_some] at hmo hnr
        rw [hc2] at hv hsrc hmo hvnc
        simp
          only [AbstractViewChangeVote.proxy, AbstractViewChangeVote.summarize,
          AbstractProtocol2ViewChange.state2, hv, ↓reduceIte, ← hl2',
            nodes2_getElem!, hn,
          Option.map_some, Option.get!_some]
        simp only [hsrc, ↓reduceIte]
        revert hmo
        generalize st.nodes[((pcall0.second
          (AbstractProtocol2ViewChange.codec2 codec)).vote msg
          sigs).get!.src]! = S
        intro hmo
        cases S <;> exact ⟨hd2, trivial, trivial, hmaj, hmo, hnr, hvnc⟩
      · simp at hnv
      · simp at hnv
    | _ => exact hnv.elim
  · intro hon
    obtain ⟨hi', hs'⟩ := hhon (honestNode_iff_guard.1 hon)
    have :=
        sendable_is_majority pcall0 crypto codec st id evt qy ⟨hi', hs'⟩ hVC0
    intro vc ec h
    exact this ec vc h

theorem deadline_bound_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : InterpretContextOkDeadline args.st) :
    InterpretContextOkDeadline (next args) := by
  cases hb : args.tr.base with
  | global g => exact log_deadline_bound_next args (by rw [hb]; trivial) h
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · exact log_deadline_bound_next args (by rw [hb]; exact hv) h
    · obtain ⟨heb, -, -⟩ := byzantine_destination_stable args
        (by rw [hb]; trivial) (by rw [hb]; exact hv)
      unfold InterpretContextOkDeadline
      rw [heb, next_time_local args dest ctx l hb]
      exact h

theorem traversal_transition {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) :
    let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransition crypto codec vx.ctx0
      LogViewImplementation.context (Invar pcall0) interpretExtra interpretNode
      (interpretTransition pcall0 cparams) (vx.extra' crypto codec pcall0)
      (AbstractLogView.nextBase (interpretPrivateCall pcall0 codec) crypto
          codec) (vx.node' crypto codec pcall0) vx.Tickp
            (vx.Qyp crypto codec pcall0)
            (AbstractLogView.HonestContextStep
              (interpretPrivateCall pcall0 codec)) := by
  intro cparams vx st tr qy ⟨hinv, hqv, hcs⟩
  let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, cparams, codec, pcall0, st, tr, qy⟩
  have hcx : ViewContextStep args := hcs
  exact ⟨⟨invar_step args hinv.1 hqv, deadline_bound_step args hinv.2⟩,
    extra_step args hcx hinv.1 hqv hinv.2⟩

theorem child_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)
    (h1 : QueryValidity args) : AbstractEphemeralLog.HonestContextStep
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := by
  unfold AbstractEphemeralLog.HonestContextStep AbstractEphemeralLog.ContextStep
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [transition1_global args g hbase]; trivial
  obtain ⟨c0, l0, e0⟩ := transition1_local args dest ctx l hbase
  rw [e0]
  intro hn
  have hv : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true := by
    have := honestNode_iff_guard.1 hn
    rw [state1_nodes_length, state1_node, Option.isSome_map] at this
    exact this
  obtain ⟨c1, l1, e, hu, hg⟩ :=
      interrupt_gates_agree args h1 dest ctx l hbase hv
  rw [e0] at e
  simp only [EnumeratedNetwork.Transition.local_.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  obtain ⟨hnb, hex, -, hvi⟩ :=
      viewContextStep_local args hcx dest ctx l hbase hv
  have hne := (context_steps_agree_at args ctx.unseal_).mp ⟨hnb, hex⟩
  rw [← hu] at hne
  exact ⟨hne.1, hne.2, hg.mpr hvi⟩

theorem vc_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)
    (h1 : QueryValidity args) : AbstractViewChangeVote.ContextStep
      (AbstractProtocol2ViewChange.state2 args.st)
      (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := by
  unfold AbstractViewChangeVote.ContextStep
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [tr2_global args.codec _ args.st _ g
      (restrictedTransition_global args g hbase)]
    trivial
  obtain ⟨c2, l2, ht2⟩ := transition2_local args dest ctx l hbase
  rw [ht2]
  intro hn
  have hv : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true := by
    have := honestNode_iff_guard.1 hn
    rw [state2_nodes_length, state2_node, Option.isSome_map] at this
    exact this
  have hcv := viewChangeContext_valid args h1 (by rw [hbase]; trivial)
    (by rw [hbase]; exact hv)
    (by simp only [AbstractValidContextNodes, hbase]
        exact (viewContextStep_local args hcx dest ctx l hbase hv).2.2.1)
  simp only at hcv
  rw [ht2] at hcv
  exact hcv

theorem traversal {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.nat_spec, queryEquivalence_relation,
    traversal_queryContextCompatible pcall0
      (ProofBuilder.mapParams LogViewImplementation.pp aparams) crypto codec,
    traversal_queryEquivalencePreserved pcall0
      (ProofBuilder.mapParams LogViewImplementation.pp aparams) crypto codec,
    traversal_contextEquivalencePreserved pcall0
      (ProofBuilder.mapParams LogViewImplementation.pp aparams) crypto codec,
    traversal_queryValidCompatible pcall0 crypto codec,
    traversal_state pcall0 crypto codec aparams,
    traversal_query pcall0 crypto codec aparams,
    traversal_transition pcall0 crypto codec aparams,
    traversal_transition_node pcall0 crypto codec aparams,
    traversal_transition_task pcall0 crypto codec aparams,
    fun st tr qy ⟨_, hqv, hcs⟩ =>
      ⟨child_context_step
        ⟨crypto, ProofBuilder.mapParams LogViewImplementation.pp aparams, codec,
          pcall0, st, tr, qy⟩ hcs hqv,
        vc_context_step
        ⟨crypto, ProofBuilder.mapParams LogViewImplementation.pp aparams, codec,
          pcall0, st, tr, qy⟩ hcs hqv⟩⟩

noncomputable def proof {M1 M2 P1 P2 Nonce : Type} : ProofBuilder.Edge Nonce Nat
          (sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (JoinToView.U2 M1 M2))
          (AbstractLogView.sig
          (Codec.Bytes (JoinToView.U2 M1 M2) → AbstractLogView.PrivateCall
          (Private P1 P2)) (Private P1 P2) (JoinToView.U2 M1 M2)) :=
  let spec1 := @AbstractEphemeralLog.spec P1 M1 Nonce
  let spec2 := @AbstractViewChangeVote.spec P2 M2 Nonce

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
            (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters))
          (ProofBuilder.Params.Agree
            (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters)),
        vx := AbstractProtocol2ViewChange.spec spec1 spec2 },
    aspec := AbstractLogView.proofSpec,
    apcall := @interpretPrivateCall M1 M2 P1 P2,
    prog := LogViewImplementation.edge,
    cContextStep := AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractEphemeralLog.contextStep AbstractViewChangeVote.contextStep,
    aContextStep := AbstractLogView.contextStep }

theorem param_refinement {M1 M2 P1 P2 Nonce : Type}
    (aparams : List (Option LogViewAPI.Parameters))
    (h1 : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).cspec.ParamsOk (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).prog.pp aparams) := by
  have hpp : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).prog.pp = LogViewImplementation.pp := rfl
  rw [hpp]
  obtain ⟨pub, hpub⟩ := h1
  refine ⟨⟨⟨pub.leader0, pub.view⟩, fun k q hq => ?_⟩,
    ⟨⟨pub.duration0, pub.view⟩, fun k q hq => ?_⟩⟩
  · rw [cp0_eq] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    have h := hpub k a ha
    exact EphemeralBroadcastAPI.PublicParameters.ext
      (congrArg LogViewAPI.PublicParameters.leader0 h)
      (congrArg LogViewAPI.PublicParameters.view h)
  · rw [cp1_eq] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    have h := hpub k a ha
    exact ViewChangeVoteAPI.PublicParameters.ext
      (congrArg LogViewAPI.PublicParameters.duration0 h)
      (congrArg LogViewAPI.PublicParameters.view h)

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
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h => LogViewImplementation.pp_ui h⟩

end LogViewRestriction
