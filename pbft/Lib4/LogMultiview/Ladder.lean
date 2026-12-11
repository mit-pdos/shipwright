import Lib4.LogMultiview.Transition

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

theorem view_interrupt_ok_nonzero_aux {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st) (h3 : view > 0)
    (h4 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h5 : qy.isSome = true)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h7 : MultiviewContextStep pcall0 codec st tr) :
    ∀ q : Query, qy = some q →
      match tr.base with
      | .local_ _ ctx _ =>
        let ctrl := LogMultiviewImplementation.interruptImpl codec q view ctx ()
        (match ctrl with
         | .send _ val pay ocert =>
           LogMultiviewImplementation.unsealImpl q view ctx.unseal_ pay () =
               some (val, ocert)
         | _ => True) ∧
        (match ctrl with
         | .wake pay val ocert =>
           LogMultiviewImplementation.unsealImpl q view ctx.unseal_ pay () =
               some (val, ocert)
         | _ => True)
      | .global _ => False := by
  intro q hq
  subst hq
  have hqv := h6.2 q rfl
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h4; exact h4.elim
  rw [hb] at h4 hqv
  have hreq :=
      (multiviewContextStep_local pcall0 codec st tr dest c l hb h4 h7).2.2.2
  obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
      ⟨view - 1, (Nat.sub_add_cancel h3).symm⟩
  have hw := h1.1 w
  have hqw :=
      queryValid_at_view pcall0 cparams crypto codec st dest _ q hqv w hw
  have hd : dest < (viewSt st w hw).nodes.length ∧
      (viewSt st w hw).nodes[dest]!.isSome = true := by
    refine ⟨by simpa [viewSt, ProofBuilder.nodesOverNat] using h4.1, ?_⟩
    simp only [viewSt]
    rw [(nodesOverNat_honest st h1.2.1 w dest).2 h4.1]; exact h4.2
  have hok := hqw.2.2.2.1 (honestNode_iff_guard.2 hd)
    (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
    (LogMultiviewImplementation.checkViewProofImpl q w c.unseal_)
    (earlierCertProxy pcall0 codec st.extra w)
    (fun cert => earlier_check_proxy_at_q pcall0 cparams crypto codec st dest _
        q w h1 hqv cert)
  have hpv : (viewSt st w hw).extra.params.view = w := h1.2.2.1 w hw
  have hq' : AbstractLogView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec w)).pcertx
        (earlierCertProxy pcall0 codec st.extra w)
      (viewSt st w hw).extra.priv (viewSt st w hw).extra.params.view =
      viewCertValue pcall0 codec st.extra w := by
    rw [hpv]; simp only [viewSt, viewCertValue, hw, dite_true]
  simp only [AbstractLogView.CheckSendableNewViewMessageOkAt, hq'] at hok
  have hcons := h2 w hw
  have hvpc : ∀ pf, viewProofCheck pcall0 codec st.extra w pf =
      (pcall0 (JoinProgram.codecAt codec w)).vcertx
        (Dafny.IMap.get st.extra w hw).priv
        (viewCertValue pcall0 codec st.extra w) (bareProof pf) := by
    intro pf; simp only [viewProofCheck, hw, dite_true]
  have hun :
      ∀ pf, LogMultiviewImplementation.unsealImpl q (w + 1) c.unseal_ pf () =
      LogMultiviewImplementation.unsealImplHelper q w c.unseal_ pf := by
    intro pf
    simp only [LogMultiviewImplementation.unsealImpl,
      Nat.succ_ne_zero, ↓reduceIte,
      LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel]
  unfold LogMultiviewImplementation.interruptImpl
  have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  generalize hres : (q.fn w).checkSendableNewViewMessage
    (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
    (LogMultiviewImplementation.checkViewProofImpl q w c.unseal_) () =
      res at hok ⊢
  rcases res with _ | ⟨val, ocert, pay⟩
  · simp
  obtain ⟨hshape, hrest⟩ := hok
  have hsh := hshape rfl
  simp only [Option.get!_some] at hsh hrest
  have hcons' : AbstractLogView.CheckPrepareCertificateConsistent
      (viewCertValue pcall0 codec st.extra w)
        (viewSt st w hw).extra.pcerts := by
    simpa [viewCertValue, hw, viewSt] using hcons
  obtain ⟨hps, hiff, heqc, hnn, hval⟩ := hrest ⟨rfl, hcons'⟩
  simp only [viewSt] at hps hiff heqc hnn
  have hbare : LogMultiviewImplementation.decodeEntryProof pay = none := by
    have := LogMultiviewImplementation.not_entry_proof_shape pay hsh
    simpa [Option.isNone_iff_eq_none] using this
  have hbp : bareProof pay = pay := by simp [bareProof, hbare]
  have hbareun :
      LogMultiviewImplementation.unsealImpl q (w + 1) c.unseal_ pay () =
      some (val, ocert) := by
    rw [hun]
    simp only [LogMultiviewImplementation.unsealImplHelper, hbare,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hrc := received_check_view_check_q pcall0 cparams crypto codec st dest
        _ q w pay h1 hqv
    simp only [hbp] at hrc
    obtain ⟨hiff2, hrc⟩ := hrc
    rw [← hbp, ← hvpc pay] at hps hiff heqc hnn
    generalize (q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
        pay () = vres
      at hiff2 hrc ⊢
    generalize hpc : viewProofCheck pcall0 codec st.extra w pay =
        pc at hps hiff heqc hnn hiff2 hrc
    rcases pc with _ | (_ | cert)
    · simp at hps
    · have hvn := (hrc rfl).1 rfl
      rcases vres with _ | (_ | x)
      · simp at hiff2
      · simp only [Option.get!_some, Option.isSome_none] at hiff hnn
        have hv : val = none := by simpa using hnn rfl
        cases ocert
        · subst hv; simp [LogMultiviewImplementation.unsealHelper2]
        · simp at hiff
      · simp at hvn
    · obtain ⟨hvs, hv2, hv1⟩ := (hrc rfl).2 rfl
      simp only [Option.get!_some, Option.isSome_some] at hiff heqc hvs hv2 hv1
      cases ocert with
      | none => simp at hiff
      | some oc =>
      have hoc : cert = oc := by simpa using heqc
      subst hoc
      have hv := hval rfl
      simp only [Option.get!_some] at hv
      rcases vres with _ | (_ | x)
      · simp at hiff2
      · simp at hvs
      · simp only [Option.get!_some, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at hv1 hv2
        rw [hv] at hv1
        cases x
        simp only at hv1 hv2
        simp only [Option.some.injEq] at hv1
        subst hv1 hv2
        simp [LogMultiviewImplementation.unsealHelper2]
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.get!_some]
  by_cases hc1 : (ocert.isSome && val.isSome) = true
  · simp only [hc1, ↓reduceIte]
    exact ⟨hbareun, trivial⟩
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : (c.request ()).isSome = true
    · simp only [hc2, ↓reduceIte]
      refine ⟨?_, trivial⟩
      rw [hun]
      have hrequ := hreq hc2
      simp only [LogMultiviewImplementation.unsealImplHelper,
        LogMultiviewImplementation.entry_proof_invertible,
          Option.isSome_some, ↓reduceIte,
        Option.get!_some, hrequ, Bool.and_true]
      have hadm : ((q.fn w).checkReceivedNewViewMessage
          (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q
              (w + 1)) pay ()).isSome
          = true := by
        have hrc :=
            received_check_view_check_q pcall0 cparams crypto codec st dest
            _ q w pay h1 hqv
        simp only [hbp] at hrc
        rw [← hrc.1, hvpc, hbp]; exact hps
      simp [hadm]
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hbareun⟩

theorem view_zero_interrupt_is_interrupt {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (q : Query)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (d' : Nat) (c' : LogViewAPI.Context)
    (htr : (viewTr pcall0 cparams crypto codec st tr (some q) 0).base =
        .local_ d' c' .interrupt) : l = .interrupt := by
  have hs := (viewTr_shape pcall0 cparams crypto codec st tr (some q) 0).2.2
  rw [hb] at hs
  have hs := hs hh q rfl
  cases l with
  | interrupt => rfl
  | timeout time => rw [hs] at htr; cases htr
  | message created src msg presigs =>
    obtain ⟨a, b, c3⟩ := hs
    by_cases hx : ∃ ov, codec.dec msg = some ov ∧ (ov.1 = 0 ∨ ov.1 + 1 = 0)
    · obtain ⟨ov, he, ho⟩ := hx
      rcases ho with ho | ho
      · rw [a ov he ho] at htr; cases htr
      · exact absurd ho (Nat.succ_ne_zero _)
    · rw [c3 hx] at htr; cases htr

theorem stateUnseal_is_impl {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (view : View) (unseal_ : LogMultiviewAPI.UnsealQ)
    (pf : ViewProof) (h1 : InvarAt st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy) :
    stateUnseal pcall0 codec st.extra view unseal_ pf () =
      LogMultiviewImplementation.unsealImpl qy view unseal_ pf () := by
  have _ := h2
  cases view with
  | zero => simp [stateUnseal, LogMultiviewImplementation.unsealImpl]
  | succ w =>
  simp only [stateUnseal, LogMultiviewImplementation.unsealImpl,
    Nat.succ_ne_zero, ↓reduceIte,
    LogMultiviewImplementation.unsealImplNonzero, Nat.succ_sub_one,
    LogMultiviewImplementation.unsealImplHelper, stateUnsealAt]
  have hrc := received_check_view_check_q pcall0 cparams crypto codec st id
      evt qy w pf h1 h3
  simp only at hrc
  obtain ⟨hiff, hrc⟩ := hrc
  cases hd : LogMultiviewImplementation.decodeEntryProof pf with
  | some d =>
    have hbp : bareProof pf = d.1 := by simp [bareProof, hd]
    simp only [hbp] at hiff
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, hiff,
        Bool.and_eq_true, and_assoc]
  | none =>
    have hbp : bareProof pf = pf := by simp [bareProof, hd]
    simp only [hbp] at hiff hrc
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    generalize (qy.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy (w + 1))
        pf () = vres
      at hiff hrc ⊢
    generalize viewProofCheck pcall0 codec st.extra w pf = pc at hiff hrc ⊢
    rcases pc with _ | (_ | cert)
    · rcases vres with _ | _
      · simp [LogMultiviewImplementation.unsealHelper2]
      · simp at hiff
    · have := (hrc rfl).1 rfl
      rcases vres with _ | (_ | x)
      · simp at hiff
      · simp [LogMultiviewImplementation.unsealHelper2]
      · simp at this
    · obtain ⟨hvs, hv2, hv1⟩ := (hrc rfl).2 rfl
      rcases vres with _ | (_ | ⟨v, c⟩)
      · simp at hiff
      · simp at hvs
      · simp only [Option.get!_some] at hv1 hv2
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hv1
        subst hv2
        simp only [Option.isNone_some, Option.get!_some,
          Bool.false_eq_true, ↓reduceIte,
          ← hv1, Option.isSome_some, LogMultiviewImplementation.unsealHelper2]

theorem viewSt_honest {P : Type} (st : State P) (h1 : InvarAt st) (w : View)
    (hw : Dafny.IMap.Mem st.extra w) (id : NodeID)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    id < (viewSt st w hw).nodes.length ∧
      (viewSt st w hw).nodes[id]!.isSome = true := by
  refine ⟨by simpa [viewSt, ProofBuilder.nodesOverNat] using h.1, ?_⟩
  simp only [viewSt]
  rw [(nodesOverNat_honest st h1.2.1 w id).2 h.1]; exact h.2

theorem child_nowCommit_value {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (unseal_ : LogMultiviewAPI.UnsealQ) (h1 : InvarAt st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy) :
    match evt with
    | .message msg sigs =>
      ∀ ov, codec.dec msg = some ov →
      ∀ h : Dafny.IMap.Mem st.extra ov.1,
        let view := ov.1
        let res := (qy.fn view).nowCommit
          (LogMultiviewImplementation.unsealImpl qy view unseal_)
        let ccall := (pcall0 (JoinProgram.codecAt codec view)).commit
          (stateUnseal pcall0 codec st.extra view unseal_)
          (Dafny.IMap.get st.extra view h).priv id msg sigs
        res.isSome = true
        → ccall.isSome = true ∧ ccall.get!.2.2 = res.get!.2 ∧ (∃ pf : ViewProof,
            (res.get!.2, pf) ∈ (Dafny.IMap.get st.extra view h).evalues)
    | _ => True := by
  cases evt with
  | message msg sigs =>
    intro ov hdec h
    simp only
    intro hres
    have hv :=
        queryValid_at_view pcall0 cparams crypto codec st id _ qy h4 ov.1 h
    have hd := viewSt_honest st h1 ov.1 h id h3
    have hnc := hv.1 (honestNode_iff_guard.2 hd)
    have hev : JoinProgram.eventFor ov.1 codec.dec (.message msg sigs) =
        .message msg sigs := by simp [JoinProgram.eventFor, hdec]
    rw [hev] at hnc
    obtain ⟨hnc1, _⟩ :=
        hnc (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
    obtain ⟨hcs, hc2, hcv⟩ := hnc1 hres
    have hceq := hv.2.2.2.2.2.2.2.2.2.1
      (stateUnseal pcall0 codec st.extra ov.1 unseal_)
      (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
      (Dafny.IMap.get st.extra ov.1 h).priv id msg sigs
      (fun pay => stateUnseal_is_impl pcall0 cparams crypto codec st id _ qy
        ov.1 unseal_ pay h1 h3 h4)
    simp only [viewSt] at hceq hcs hc2 hcv
    rw [hceq]
    exact ⟨hcs, hc2, hcv⟩
  | _ => trivial

theorem nextNodeLocal_vproof_keep {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (h : node.vproof.isSome = true) :
    (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
        node).vproof = node.vproof := by
  unfold AbstractLogView.nextNodeLocal
  split <;> simp [h]

theorem view_node_proof_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    id < st.nodes.length ∧ st.nodes[id]!.isSome = true
    →
    (id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true) ∧
    (Dafny.IMap.Mem st.nodes[id]!.get! view ∧
      Dafny.IMap.Mem st'.nodes[id]!.get! view →
      ((st.nodes[id]!.get! view).get!.vproof.isSome = true →
        (st'.nodes[id]!.get! view).get!.vproof =
          (st.nodes[id]!.get! view).get!.vproof) ∧
      (¬
        (match tr.base with | .local_ dest _ _ => id =
                             dest | .global _ => False) →
        (st'.nodes[id]!.get! view).get! = (st.nodes[id]!.get! view).get!)) := by
  intro st' hh
  obtain ⟨_, hl, hs, _, _, hun, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 hh
  refine ⟨⟨hl, hs⟩, fun _ => ⟨fun hv => ?_, fun hn => ?_⟩⟩
  · by_cases hx :
        (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => dest = id | .global _ => False)
    · rw [hloc hx]; exact nextNodeLocal_vproof_keep _ _ _ _ _ _ _ hv
    · rw [hun hx]
  · exact hun (fun hx => hn
        (viewTr_local_at pcall0 cparams crypto codec st tr qy view id hx))

theorem view_valid_interrupt {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (q : Query) (view : View)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base (some q))
    (h7 : MultiviewContextStep pcall0 codec st tr) :
    AbstractLogView.ValidContextInterrupt
      (viewTr pcall0 cparams crypto codec st tr (some q) view) := by
  unfold AbstractLogView.ValidContextInterrupt
  rcases hk : (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
    g | ⟨d', ck, lk⟩
  · trivial
  obtain ⟨_, hck⟩ :=
      viewTr_ctx pcall0 cparams crypto codec st tr q view dest c l
      hb hh d' ck lk hk
  subst hck
  simp only [viewCtx]
  intro hlk
  rcases Nat.eq_zero_or_pos view with hz | hpos
  · subst hz
    cases lk with
    | interrupt =>
      have hl :=
        view_zero_interrupt_is_interrupt pcall0 cparams crypto codec st tr
        q dest c l hb hh d' _ hk
      subst hl
      have hvi :=
          (multiviewContextStep_local pcall0 codec st tr dest c .interrupt
          hb hh h7).2.2.1
      simp only [AbstractLogMultiview.ValidContextInterrupt] at hvi
      unfold LogMultiviewImplementation.interruptImpl
      simp only [↓reduceIte]
      revert hvi
      cases c.interrupt () with
      | send v p =>
        intro hvi
        by_cases hvs : v.isSome = true
        · simp [hvs, LogMultiviewImplementation.unsealImpl,
                LogMultiviewImplementation.unsealImplZero,
            hvi hvs]
        · simp [hvs]
      | noop => simp
    | _ => simp at hlk
  · have hok := view_interrupt_ok_nonzero_aux pcall0 cparams crypto codec st tr
      (some q) view h1 h2 hpos (by rw [hb]; exact hh) rfl hq h7 q rfl
    rw [hb] at hok
    simp only at hok
    obtain ⟨hs, hw⟩ := hok
    refine ⟨?_, ?_⟩
    · revert hs; cases LogMultiviewImplementation.interruptImpl codec q
          view c () <;> simp
    · revert hw; cases LogMultiviewImplementation.interruptImpl codec q view c
          () <;> simp_all

theorem unseal_nonzero_pinned {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (q : Query) (h1 : InvarAt st)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt q)
    (w : View) (u : LogMultiviewAPI.UnsealQ) (pf : ViewProof)
    (hs : (LogMultiviewImplementation.unsealImpl q (w + 1) u pf ()).isSome =
        true) :
    ProofValuePinnedAt pcall0 codec st.extra (w + 1)
      (LogMultiviewImplementation.unsealImpl q (w + 1) u pf ()).get!.1 pf := by
  intro _
  simp only [Nat.add_sub_cancel]
  have hadm := unseal_nonzero_admits q w u pf hs
  have hrc := received_check_view_check_q pcall0 cparams crypto codec st id
      evt q w pf h1 hq
  simp only at hrc
  obtain ⟨hiff, hrc⟩ := hrc
  refine ⟨by rw [hiff]; exact hadm, fun hd => ?_⟩
  have hbp : bareProof pf = pf := by simp [bareProof, hd]
  simp only [LogMultiviewImplementation.unsealImpl,
    Nat.succ_ne_zero, ↓reduceIte,
    LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
    LogMultiviewImplementation.unsealImplHelper, hd, Option.isSome_none,
      Bool.false_eq_true]
  simp only [hbp] at hrc hiff hadm
  generalize (q.fn w).checkReceivedNewViewMessage
    (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1)) pf
      () = vres
    at hiff hrc hadm ⊢
  generalize viewProofCheck pcall0 codec st.extra w pf = pc at hiff hrc ⊢
  rcases pc with _ | (_ | cert)
  · rcases vres with _ | _ <;> simp_all
  · have := (hrc rfl).1 rfl
    rcases vres with _ | (_ | x)
    · simp at hiff
    · simp [LogMultiviewImplementation.unsealHelper2]
    · simp at this
  · obtain ⟨hvs, hv2, hv1⟩ := (hrc rfl).2 rfl
    rcases vres with _ | (_ | ⟨v, c⟩)
    · simp at hiff
    · simp at hvs
    · simp only [Option.get!_some] at hv1 hv2
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hv1
      subst hv2
      simp only [Option.isNone_some, Option.get!_some,
        Bool.false_eq_true, ↓reduceIte,
        Option.isSome_some, LogMultiviewImplementation.unsealHelper2,
          true_implies, ← hv1,
        Option.isNone_some, false_implies, and_true]

theorem proof_value_pinned_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (view : View) (val : ViewValue) (pf : ViewProof)
    (h : ProofValuePinnedAt pcall0 codec st.extra view val pf) :
    ProofValuePinnedAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy).extra view val pf := by
  intro hpos
  obtain ⟨hs, hb⟩ := h hpos
  have e := proof_checkStable_step pcall0 cparams crypto codec st tr qy
      (view - 1) pf h1 h3 hs
  simp only
  rw [e]
  refine ⟨hs, fun hd => ⟨(hb hd).1, fun hc => ?_⟩⟩
  have hq := (hb hd).2 hc
  rw [cert_value_grows_step pcall0 cparams crypto codec st tr qy (view - 1) h1 _
      (by rw [hq]; rfl)]
  exact hq

theorem nextNodeLocal_vproof_new {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : trk.base = .local_ d c l) (hn : node.vproof.isSome = false)
    (hs : (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
        node).vproof.isSome = true) :
    let vp :=
      (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
        node).vproof.get!
    (c.unseal_ vp.1 ()).isSome = true ∧ vp.2.1 = (c.unseal_ vp.1 ()).get!.1 ∧
      vp.2.2 = (c.unseal_ vp.1 ()).get!.2 := by
  simp only [AbstractLogView.nextNodeLocal, hb, hn, Bool.false_eq_true,
      ↓reduceIte] at hs ⊢
  split_ifs at hs ⊢ with hc
  · simp_all
  · simp [hn] at hs

theorem node_proof_certified_step_carry {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (val : ViewValue) (pf : ViewProof) (h1 : InvarAt st)
    (h2 : AbstractLogView.InitCheckMonotonic pcall0) (_h3 : view > 0)
    (h4 : ProofValuePinnedAt pcall0 codec st.extra view val pf) :
    ProofValuePinnedAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy).extra view val pf :=
  proof_value_pinned_step pcall0 cparams crypto codec st tr qy h1
    h2 view val pf h4

theorem node_proof_certified_step_new {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (pf : ViewProof) (h1 : InvarAt st) (h2 : view > 0)
    (h3 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h4 : qy.isSome = true)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h6 : match tr.base with
          | .local_ _ ctx _ =>
            (LogMultiviewImplementation.unsealImpl (qy.get h4) view ctx.unseal_
                pf ()).isSome = true
          | .global _ => True) :
    match tr.base with
    | .local_ _ ctx _ =>
      ProofValuePinnedAt pcall0 codec st.extra view
        (LogMultiviewImplementation.unsealImpl (qy.get h4) view ctx.unseal_
            pf ()).get!.1 pf
    | .global _ => True := by
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h4
  have hq := h5.2 q rfl
  simp only [Option.get_some] at h6 ⊢
  revert hq h3 h6
  rcases tr.base with g | ⟨dest, c, l⟩
  · intro h3; exact h3.elim
  · intro h3 h6 hq
    obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
        ⟨view - 1, (Nat.sub_add_cancel h2).symm⟩
    exact unseal_nonzero_pinned pcall0 cparams crypto codec st dest _ q h1 hq w
        c.unseal_ pf h6

theorem node_proof_certified_step_filter {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : MultiviewContextStep pcall0 codec st tr)
    (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (_h5 : view > 0)
    (h6 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! view)
    (h7 : (st.nodes[id]!.get! view).get!.vproof.isNone = true)
    (h8 : let st' := stepState pcall0 cparams crypto codec st tr qy
          id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
          Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
          (st'.nodes[id]!.get! view).get!.vproof.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let pf := (st'.nodes[id]!.get! view).get!.vproof.get!.1
    let val := (st'.nodes[id]!.get! view).get!.vproof.get!.2.1
    match tr.base with
    | .local_ dest ctx _ =>
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
      qy.isSome = true ∧
      ∀ q : Query, qy = some q →
        (LogMultiviewImplementation.unsealImpl q view ctx.unseal_ pf
            ()).isSome = true ∧
        val = (LogMultiviewImplementation.unsealImpl q view
            ctx.unseal_ pf ()).get!.1
    | .global _ => False := by
  intro st' pf val
  obtain ⟨hl, hs, hm⟩ := h6
  obtain ⟨_, hs', hm', hvp'⟩ := h8
  obtain ⟨_, _, _, _, _, hun, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 ⟨hl, hs⟩
  have hold : (st.nodes[id]!.get! view).get!.vproof.isSome = false := by
    simpa [Option.isNone_iff_eq_none] using h7
  by_cases hx :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  swap
  · rw [hun hx] at hvp'; rw [hold] at hvp'; exact absurd hvp' Bool.false_ne_true
  have hloc' := hloc hx
  have htl := viewTr_local_at pcall0 cparams crypto codec st tr qy view id hx
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at htl; exact htl.elim
  rw [hb] at htl
  simp only at htl
  subst htl
  have hqs : qy.isSome = true := h4.1.1 (by rw [hb]; exact ⟨hl, hs⟩)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  refine ⟨hl, hs, rfl, fun q' hq' => ?_⟩
  cases hq'
  have hvi :=
    view_valid_interrupt pcall0 cparams crypto codec st tr q view h1 h2 id
    c l hb ⟨hl, hs⟩ h4 h3
  rcases hk : (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
    g | ⟨d', ck, lk⟩
  · rw [hk] at hx; exact hx.elim
  obtain ⟨_, hck⟩ :=
      viewTr_ctx pcall0 cparams crypto codec st tr q view id c l hb
      ⟨hl, hs⟩ d' ck lk hk
  subst hck
  simp only [pf, val, st']
  rw [hloc'] at hvp' ⊢
  obtain ⟨hus, hv1, _⟩ :=
    nextNodeLocal_vproof_new pcall0 crypto (JoinProgram.codecAt codec view) _ _
    id _ d' _ lk hk hold hvp'
  simp only [viewCtx] at hus hv1
  exact ⟨hus, hv1⟩

theorem node_proof_certified_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : AllProofsCertified pcall0 codec st)
    (h5 : MultiviewContextStep pcall0 codec st tr)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    NodeProofCertifiedAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy) id view := by
  intro ⟨hl', hs', hm', hvp', hpos⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hl : id < st.nodes.length := by rw [← hlen]; exact hl'
  have hs : st.nodes[id]!.isSome = true := by rw [← hsome id hl]; exact hs'
  obtain ⟨hv, _, _, hm, _, hun, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 ⟨hl, hs⟩
  by_cases hold : (st.nodes[id]!.get! view).get!.vproof.isSome = true
  · have e := ((view_node_proof_frozen pcall0 cparams crypto codec st tr qy id
      view h1 ⟨hl, hs⟩).2 ⟨hm, hm'⟩).1 hold
    have pre := h4.1 id view ⟨hl, hs, hm, hold, hpos⟩
    rw [e]
    exact node_proof_certified_step_carry pcall0 cparams crypto codec st tr qy
        view _ _ h1 h3 hpos pre
  have hf :=
    node_proof_certified_step_filter pcall0 cparams crypto codec st tr qy id
    view h1 h2 h5 h6
    hpos ⟨hl, hs, hm⟩ (by simpa [Option.isNone_iff_eq_none] using hold)
      ⟨hl', hs', hm', hvp'⟩
  simp only at hf
  have hn :=
    node_proof_certified_step_new pcall0 cparams crypto codec st tr qy view
    ((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
        view).get!.vproof.get!.1 h1 hpos
  revert hf hn h6
  rcases tr.base with g | ⟨dest, c, l⟩
  · intro _ hf; exact hf.elim
  intro h6 hf hn
  obtain ⟨hd, hds, hqs, hf⟩ := hf
  obtain ⟨hus, hv⟩ := hf _ (Option.some_get hqs).symm
  have hp := hn ⟨hd, hds⟩ hqs h6 hus
  rw [hv]
  exact node_proof_certified_step_carry pcall0 cparams crypto codec st tr qy
      view _ _ h1 h3 hpos hp

theorem send_proof_certified_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : AllProofsCertified pcall0 codec st)
    (h5 : MultiviewContextStep pcall0 codec st tr)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    SendProofCertifiedAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy) view := by
  intro h' ⟨hs, hp, hpos⟩
  have hm :=
      (stepState_extra_mem pcall0 cparams crypto codec st tr qy view).1 h'
  suffices hx : ProofValuePinnedAt pcall0 codec
    (stepState pcall0 cparams crypto codec st tr qy).extra view
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
        h').send.get!.1
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
        h').send.get!.2.get!
    from hx hpos
  by_cases hold : (Dafny.IMap.get st.extra view hm).send.isSome = true
  · have he :=
        (view_step_frozen pcall0 cparams crypto codec st tr qy view hm h').2.1
        hold
    rw [he] at hp ⊢
    have pre : ProofValuePinnedAt pcall0 codec st.extra view _ _ :=
      fun hpos => h4.2.1 view hm ⟨hold, hp, hpos⟩
    exact proof_value_pinned_step pcall0 cparams crypto codec st tr qy h1
        h3 view _ _ pre
  rcases stepState_view_cases pcall0 cparams crypto codec st tr qy view
      hm h' with e | e
  · rw [e] at hs; exact absurd hs hold
  rw [e] at hs hp ⊢
  simp only [(nextExtra_send _ _ _ _ _).1] at hs hp ⊢
  generalize hstk :
      (⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view hm,
      ProofBuilder.nodesOverNat st.nodes view⟩ : AbstractLogView.State P) =
        stk at hs hp ⊢
  have hse : stk.extra = Dafny.IMap.get st.extra view hm := by rw [← hstk]
  have hsn :
      stk.nodes = ProofBuilder.nodesOverNat st.nodes view := by rw [← hstk]
  have hold' : stk.extra.send.isSome = false := by rw [hse]; simpa using hold
  unfold AbstractLogView.nextSend at hs hp ⊢
  simp only [hold', Bool.false_eq_true, ↓reduceIte] at hs hp ⊢
  split_ifs at hs hp ⊢ with hh hmal
  · have hh' := hh
    rw [AbstractLogView.honestSendTransitionOk_old] at hh'
    rcases hk : (stepTrk pcall0 cparams crypto codec st tr qy view).base with
      g | ⟨d, ck, lk⟩
    · rw [hk] at hh'; exact absurd hh' id
    rw [hk] at hh'
    try rw [hk] at hp
    obtain ⟨_, hd, hds, _, _, _, hsend, _⟩ := hh'
    obtain ⟨c0, l0, htb, _⟩ :=
        stepTrk_interrupt pcall0 cparams crypto codec st tr qy view d ck lk hk
    have hlen := (nodesOverNat_honest st h1.2.1 view d).1
    rw [hsn, hlen] at hd
    have hds' : st.nodes[d]!.isSome = true := by
      rw [hsn, (nodesOverNat_honest st h1.2.1 view d).2 hd] at hds; exact hds
    have hqs : qy.isSome = true := h6.1.1 (by rw [htb]; exact ⟨hd, hds'⟩)
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
    have hqv := h6.2 q rfl
    rw [htb] at hqv
    obtain ⟨_, hck⟩ :=
      viewTr_ctx pcall0 cparams crypto codec st tr q view d c0 l0 htb ⟨hd, hds'⟩
      d ck lk hk
    subst hck
    simp only [viewCtx] at hsend hp ⊢
    have hok := (view_interrupt_ok_nonzero_aux pcall0 cparams crypto codec st
      tr (some q) view
      h1 h2 hpos (by rw [htb]; exact ⟨hd, hds'⟩) rfl h6 h5) q rfl
    rw [htb] at hok
    simp only at hok
    rcases hint :
        LogMultiviewImplementation.interruptImpl codec q view c0 () with
      ⟨num, val, pay, oc⟩ | ⟨_, _, _⟩ | _
    · simp only [hint] at hok ⊢
      obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
          ⟨view - 1, (Nat.sub_add_cancel hpos).symm⟩
      have pin :=
        unseal_nonzero_pinned pcall0 cparams crypto codec st d _ q h1 hqv
        w c0.unseal_ pay (by rw [hok.1]; rfl)
      rw [hok.1] at pin
      simp only [Option.get!_some] at pin ⊢
      exact proof_value_pinned_step pcall0 cparams crypto codec st tr (some q)
          h1 h3 (w + 1) _ _ pin
    · simp [hint] at hsend
    · simp [hint] at hsend
  · split at hp
    · simp at hp
    · have hn : stk.extra.send = none := by simpa using hold'
      rw [hn] at hp; exact absurd hp (by decide)
  · simp [hold'] at hs

theorem unsealImpl_reqs (q : Query) (view : View)
    (u : LogMultiviewAPI.UnsealQ) (pf : ViewProof)
    (hs : (LogMultiviewImplementation.unsealImpl q view u pf ()).isSome =
        true) :
    let r := LogMultiviewImplementation.unsealImpl q view u pf ()
    (view = 0 → AbstractLogMultiview.ValidContextReqsAt (r.get!.1, pf) u) ∧
    (view > 0 ∧ (LogMultiviewImplementation.decodeEntryProof pf).isSome = true →
      AbstractLogMultiview.ValidContextReqsAt
        (r.get!.1, (LogMultiviewImplementation.decodeEntryProof pf).get!.2)
          u) := by
  intro r
  refine ⟨fun hz => ?_, fun ⟨hpos, hd⟩ => ?_⟩
  · subst hz
    simp only [r, LogMultiviewImplementation.unsealImpl, ↓reduceIte,
      LogMultiviewImplementation.unsealImplZero] at hs ⊢
    simp only [AbstractLogMultiview.ValidContextReqsAt]
    cases hu : u pf () with
    | none => simp [hu] at hs
    | some x =>
      cases x with
      | none => simp [hu] at hs
      | some x => simp
  · obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
        ⟨view - 1, (Nat.sub_add_cancel hpos).symm⟩
    simp only [r, LogMultiviewImplementation.unsealImpl,
      Nat.succ_ne_zero, ↓reduceIte,
      LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
      LogMultiviewImplementation.unsealImplHelper, hd] at hs ⊢
    simp only [AbstractLogMultiview.ValidContextReqsAt]
    split_ifs at hs ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨_, h2⟩, h3⟩ := hc
      simp only [Option.get!_some]
      refine ⟨?_, h3⟩
      cases hu : u (LogMultiviewImplementation.decodeEntryProof pf).get!.2
          () <;> simp_all
    · simp at hs

theorem new_node_proof_is_filtered {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : MultiviewContextStep pcall0 codec st tr)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h6 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h7 : qy.isSome = true)
    (h8 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ _ ctx _ =>
      (id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
       Dafny.IMap.Mem st.nodes[id]!.get! view ∧
         Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
       (st.nodes[id]!.get! view).get!.vproof.isNone = true ∧
       (st'.nodes[id]!.get! view).get!.vproof.isSome = true)
      →
      (let vp := (st'.nodes[id]!.get! view).get!.vproof.get!
       (view = 0 → AbstractLogMultiview.ValidContextReqsAt
           (vp.2.1, vp.1) ctx.unseal_) ∧
       (view > 0 ∧ (LogMultiviewImplementation.decodeEntryProof vp.1).isSome =
         true → AbstractLogMultiview.ValidContextReqsAt
           (vp.2.1, (LogMultiviewImplementation.decodeEntryProof vp.1).get!.2)
             ctx.unseal_))
    | .global _ => False := by
  intro st'
  have _ := h3
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h6; exact h6.elim
  rw [hb] at h6
  simp only
  intro ⟨_, _, hm, _, hnone, hsome⟩
  obtain ⟨_, _, _, _, _, hun, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 h8
  by_cases hx :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  swap
  · rw [hun hx] at hsome; simp_all
  have htl := viewTr_local_at pcall0 cparams crypto codec st tr qy view id hx
  rw [hb] at htl
  simp only at htl
  subst htl
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h7
  have hvi :=
      view_valid_interrupt pcall0 cparams crypto codec st tr q view h1 h2 id
      c l hb h8 h5 h4
  rcases hk : (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
    g | ⟨d', ck, lk⟩
  · rw [hk] at hx; exact hx.elim
  obtain ⟨_, hck⟩ := viewTr_ctx pcall0 cparams crypto codec st tr q view id c l
      hb h8 d' ck lk hk
  subst hck
  rw [hloc hx] at hsome ⊢
  obtain ⟨hus, hv1, _⟩ :=
    nextNodeLocal_vproof_new pcall0 crypto (JoinProgram.codecAt codec view) _ _
    id _ d' _ lk hk (by simpa using hnone) hsome
  simp only [viewCtx] at hus hv1
  rw [hv1]
  exact unsealImpl_reqs q view c.unseal_ _ hus

theorem new_send_proof_is_filtered {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : MultiviewContextStep pcall0 codec st tr)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h6 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h7 : qy.isSome = true)
    (h8 : view > 0) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ _ ctx _ =>
      ∀ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
        ((Dafny.IMap.get st.extra view h).send.isNone = true ∧
         (Dafny.IMap.get st'.extra view h').send.isSome = true ∧
         (Dafny.IMap.get st'.extra view h').send.get!.2.isSome = true ∧
         (LogMultiviewImplementation.decodeEntryProof
           (Dafny.IMap.get st'.extra view h').send.get!.2.get!).isSome = true)
        →
        (let sd := (Dafny.IMap.get st'.extra view h').send.get!
         AbstractLogMultiview.ValidContextReqsAt (sd.1,
               (LogMultiviewImplementation.decodeEntryProof sd.2.get!).get!.2)
             ctx.unseal_)
    | .global _ => False := by
  intro st'
  have _ := h3
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h6; exact h6.elim
  rw [hb] at h6
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h7
  simp only
  intro hm h' ⟨hnone, hs, hp, hd⟩
  rcases stepState_view_cases pcall0 cparams crypto codec st tr (some q) view
      hm h' with e | e
  · rw [show Dafny.IMap.get st'.extra view h' = _ from e] at hs; simp_all
  rw [show Dafny.IMap.get st'.extra view h' = _ from e] at hs hp hd ⊢
  simp only [(nextExtra_send _ _ _ _ _).1] at hs hp hd ⊢
  have htrk : stepTrk pcall0 cparams crypto codec st tr (some q) view =
      viewTr pcall0 cparams crypto codec st tr (some q) view := rfl
  rw [htrk] at hs hp hd ⊢
  generalize hstk :
      (⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view hm,
      ProofBuilder.nodesOverNat st.nodes view⟩ : AbstractLogView.State P) =
        stk at hs hp hd ⊢
  have hse : stk.extra = Dafny.IMap.get st.extra view hm := by rw [← hstk]
  have hold' : stk.extra.send.isSome = false := by rw [hse]; simpa using hnone
  unfold AbstractLogView.nextSend at hs hp hd ⊢
  simp only [hold', Bool.false_eq_true, ↓reduceIte] at hs hp hd ⊢
  split_ifs at hs hp hd ⊢ with hh hmal
  · have hh' := hh
    rw [AbstractLogView.honestSendTransitionOk_old] at hh'
    rcases hk :
        (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
      g | ⟨d', ck, lk⟩
    · rw [hk] at hh'; exact absurd hh' id
    rw [hk] at hh'
    try rw [hk] at hd
    obtain ⟨_, _, _, _, _, _, hsend, _⟩ := hh'
    obtain ⟨_, hck⟩ :=
        viewTr_ctx pcall0 cparams crypto codec st tr q view dest c l
        hb h6 d' ck lk hk
    subst hck
    simp only [viewCtx] at hsend hd ⊢
    have hok := (view_interrupt_ok_nonzero_aux pcall0 cparams crypto codec st
      tr (some q) view h1 h2 h8 (by rw [hb]; exact h6) rfl h5 h4) q rfl
    rw [hb] at hok
    simp only at hok
    rcases hint :
        LogMultiviewImplementation.interruptImpl codec q view c () with
      ⟨num, val, pay, oc⟩ | ⟨_, _, _⟩ | _
    · simp only [hint] at hok hd ⊢
      simp only [Option.get!_some] at hd ⊢
      have hr :=
          (unsealImpl_reqs q view c.unseal_ pay (by rw [hok.1]; rfl)).2 ⟨h8, hd⟩
      rw [hok.1] at hr
      exact hr
    · simp [hint] at hsend
    · simp [hint] at hsend
  · split at hp
    · simp at hp
    · have hn : stk.extra.send = none := by simpa using hold'
      rw [hn] at hp; exact absurd hp (by decide)
  · simp [hold'] at hs

theorem nextExtra_evalues {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (st : AbstractLogView.State Pr) (tr : AbstractLogView.Transition Pr Nonce) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec st tr).evalues =
      (match tr.base with
       | .local_ _ ctx _ =>
         st.extra.evalues ∪
           {p
               | p ∈ tr.abs.evalues ∧ AbstractLogView.ValidContextValueAt p ctx.unseal_}
       | .global _ => st.extra.evalues) := rfl

theorem new_value_proof_is_filtered {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View)
    (p : ViewValue × ViewProof)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : MultiviewContextStep pcall0 codec st tr)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h6 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h7 : qy.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let kctx := ProofBuilder.overNatContext0
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce)
    let vx := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
    let brtr :=
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec vx.ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := tr.abs }
    let rtr0 := ProofBuilder.wrapTransition crypto codec
      ({ iter := [], kctx := kctx } : JoinProgram.MapContext
        View LogViewAPI.Context) st rtr.base
    let trk := JoinNetwork.transitionAt codec
      ({ base := rtr0, abs := rtr.abs } :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P)) view
    match trk.base with
    | .local_ _ ctxk _ =>
      ∀ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
        p ∈ (Dafny.IMap.get st'.extra view h').evalues ∧
        p ∉ (Dafny.IMap.get st.extra view h).evalues
        →
        AbstractLogView.ValidContextValueAt p ctxk.unseal_
    | .global _ => True := by
  intro st' kctx vx brtr rtr rtr0 trk
  have _ := h3
  have htrk : trk = stepTrk pcall0 cparams crypto codec st tr qy view := rfl
  rw [htrk]
  rcases hk : (stepTrk pcall0 cparams crypto codec st tr qy view).base with
    g | ⟨d, ck, lk⟩
  · trivial
  simp only
  intro h h' ⟨hin, hnot⟩
  obtain ⟨c0, l0, htb, _⟩ :=
      stepTrk_interrupt pcall0 cparams crypto codec st tr qy view d ck lk hk
  rw [htb] at h6
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h7
  rcases stepState_view_cases pcall0 cparams crypto codec st tr (some q) view
      h h' with e | e
  · rw [show Dafny.IMap.get st'.extra view h' = _ from e]
        at hin; exact absurd hin hnot
  rw [show Dafny.IMap.get st'.extra view h' = _ from e, nextExtra_evalues]
      at hin
  rw [hk] at hin
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hin
  rcases hin with hin | hin
  · exact absurd hin hnot
  · exact hin.2

theorem view_vc_proof_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    id < st.nodes.length ∧ st.nodes[id]!.isSome = true
    →
    (id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true) ∧
    (Dafny.IMap.Mem st.nodes[id]!.get! view ∧
      Dafny.IMap.Mem st'.nodes[id]!.get! view →
      ((st.nodes[id]!.get! view).get!.vcproof.isSome = true →
        (st'.nodes[id]!.get! view).get!.vcproof =
          (st.nodes[id]!.get! view).get!.vcproof) ∧
      (¬
        (match tr.base with | .local_ dest _ _ => id =
                             dest | .global _ => False) →
        (st'.nodes[id]!.get! view).get! = (st.nodes[id]!.get! view).get!)) := by
  intro st' hh
  obtain ⟨_, hl, hs, _, _, hun, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 hh
  refine ⟨⟨hl, hs⟩, fun _ => ⟨fun hv => ?_, fun hn => ?_⟩⟩
  · by_cases hx :
        (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => dest = id | .global _ => False)
    · rw [hloc hx]
      rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
          view).base with g | ⟨d, c, l⟩
      · rw [hk] at hx; exact hx.elim
      rw [nextNodeLocal_vcproof _ _ _ _ _ _ _ d c l hk]
      exact voteProofNext_keep _ _ hv
    · rw [hun hx]
  · exact hun (fun hx => hn
        (viewTr_local_at pcall0 cparams crypto codec st tr qy view id hx))

theorem voteProofNext_new {Private Nonce : Type} (node : AbstractLogView.Node)
    (trk : AbstractLogView.Transition Private Nonce)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : trk.base = .local_ d c l)
    (hvi : AbstractLogView.ValidContextInterrupt trk)
    (hn : node.vcproof.isSome = false)
    (hs : (AbstractLogView.voteProofNext node trk).isSome = true) :
    (c.unseal_ (AbstractLogView.voteProofNext node trk).get!.1 ()).isSome =
      true := by
  unfold AbstractLogView.ValidContextInterrupt at hvi
  rw [hb] at hvi
  simp only at hvi
  unfold AbstractLogView.voteProofNext at hs ⊢
  rw [hb] at hs ⊢
  simp only at hs ⊢
  unfold AbstractLogView.voteProofWake at hs ⊢
  rw [hb] at hs ⊢
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  generalize c.interrupt () = ctrl at hvi hs ⊢
  cases l with
  | interrupt =>
    have hvi' := hvi trivial
    rcases ctrl with ⟨num, val, pay, oc⟩ | ⟨pay, val, oc⟩ | _
    · simp only at hvi' ⊢; simp [hvi'.1]
    · simp only at hvi' ⊢; simpa using hvi'.2
    · simp only [and_false, or_self, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true] at hs ⊢
      split_ifs at hs ⊢ with hc
      · exact hc.2.1
      · simp [hn] at hs
  | _ =>
    simp only [false_and, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
        at hs ⊢
    split_ifs at hs ⊢ with hc
    · exact hc.2.1
    · simp [hn] at hs

theorem new_vc_proof_is_filtered {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : MultiviewContextStep pcall0 codec st tr)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h6 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h7 : qy.isSome = true)
    (h8 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ _ ctx _ =>
      (id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
       Dafny.IMap.Mem st.nodes[id]!.get! view ∧
         Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
       (st.nodes[id]!.get! view).get!.vcproof.isNone = true ∧
       (st'.nodes[id]!.get! view).get!.vcproof.isSome = true)
      →
      (let pf := (st'.nodes[id]!.get! view).get!.vcproof.get!.1
       (view = 0 → AbstractLogMultiview.ValidContextProofAt pf ctx.unseal_) ∧
       (view > 0 ∧ (LogMultiviewImplementation.decodeEntryProof pf).isSome =
         true → AbstractLogMultiview.ValidContextProofAt
           (LogMultiviewImplementation.decodeEntryProof pf).get!.2 ctx.unseal_))
    | .global _ => False := by
  intro st'
  have _ := h3
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h6; exact h6.elim
  rw [hb] at h6
  simp only
  intro ⟨_, _, hm, _, hnone, hsome⟩
  obtain ⟨_, _, _, _, _, hun, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 h8
  by_cases hx :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  swap
  · rw [hun hx] at hsome; simp_all
  have htl := viewTr_local_at pcall0 cparams crypto codec st tr qy view id hx
  rw [hb] at htl
  simp only at htl
  subst htl
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h7
  have hvi :=
      view_valid_interrupt pcall0 cparams crypto codec st tr q view h1 h2 id
      c l hb h8 h5 h4
  rcases hk : (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
    g | ⟨d', ck, lk⟩
  · rw [hk] at hx; exact hx.elim
  obtain ⟨_, hck⟩ := viewTr_ctx pcall0 cparams crypto codec st tr q view id c l
      hb h8 d' ck lk hk
  subst hck
  rw [hloc hx] at hsome ⊢
  rw [nextNodeLocal_vcproof _ _ _ _ _ _ _ d' _ lk hk] at hsome ⊢
  have hus := voteProofNext_new _ _ d' _ lk hk hvi (by simpa using hnone) hsome
  simp only [viewCtx] at hus
  have hr := unsealImpl_reqs q view c.unseal_ _ hus
  refine ⟨fun hz => ?_, fun hp => ?_⟩
  · obtain ⟨e, hsv⟩ := hr.1 hz
    simp only [AbstractLogMultiview.ValidContextProofAt]
    rw [e]; simpa using hsv
  · obtain ⟨e, hsv⟩ := hr.2 hp
    simp only [AbstractLogMultiview.ValidContextProofAt]
    rw [e]; simpa using hsv

theorem step_honest_back {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (hh : id < (stepState pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.isSome =
        true) : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hl : id < st.nodes.length := by rw [← hlen]; exact hh.1
  exact ⟨hl, by rw [← hsome id hl]; exact hh.2⟩

theorem stepNode_mem {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (hh : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    Dafny.IMap.Mem st.nodes[id]!.get! view ∧ Dafny.IMap.Mem
      (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
      view := by
  obtain ⟨_, _, _, a, b, _, _⟩ :=
      view_node_step pcall0 cparams crypto codec st tr qy id view h1 hh
  exact ⟨a, b⟩

theorem proofs_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (q : ViewProof) (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    (HeldProofAt st q → HeldProofAt st' q) ∧
    ((match tr.base with | .local_ _ _ _ => False | .global _ => True) →
      (HeldProofAt st' q → HeldProofAt st q)) ∧
    (match tr.base with
     | .local_ _ ctx _ =>
       MultiviewContextStep pcall0 codec st tr ∧ HeldProofAt st' q ∧
           ¬ HeldProofAt st q
       → AbstractLogMultiview.ValidContextProofAt q ctx.unseal_
     | .global _ => True) := by
  intro st'
  have _ := h2
  have _ := h3
  have hfz :=
      fun id view hh => view_vc_proof_frozen pcall0 cparams crypto codec st tr
      qy id view h1 hh
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨id, hl, hs, hm, hv, he⟩ | ⟨id, view, hpos, hl, hs, hm, hv, he⟩)
    · obtain ⟨⟨hl', hs'⟩, hf⟩ := hfz id 0 ⟨hl, hs⟩
      have hm' :=
          (stepNode_mem pcall0 cparams crypto codec st tr qy id 0 h1 ⟨hl, hs⟩).2
      have e := (hf ⟨hm, hm'⟩).1 hv
      exact .inl ⟨id, hl', hs', hm', by rw [e]; exact hv, by rw [e]; exact he⟩
    · obtain ⟨⟨hl', hs'⟩, hf⟩ := hfz id view ⟨hl, hs⟩
      have hm' := (stepNode_mem pcall0 cparams crypto codec st tr qy id
          view h1 ⟨hl, hs⟩).2
      have e := (hf ⟨hm, hm'⟩).1 hv
      exact .inr ⟨id, view, hpos, hl', hs',
          hm', by rw [e]; exact hv, by rw [e]; exact he⟩
  · intro hg hh'
    have e := (stepState_nodes_cases pcall0 cparams crypto codec st tr qy).1 hg
    unfold HeldProofAt at hh' ⊢
    rw [show st'.nodes = st.nodes from e] at hh'
    exact hh'
  · rcases hb : tr.base with g | ⟨dest, c, l⟩
    · trivial
    simp only
    rintro ⟨hmv, hh', hnot⟩
    have key : ∀ (id : NodeID) (view : View),
        id < st'.nodes.length → st'.nodes[id]!.isSome = true →
        Dafny.IMap.Mem st'.nodes[id]!.get! view →
        (st'.nodes[id]!.get! view).get!.vcproof.isSome = true →
        ((st.nodes[id]!.get! view).get!.vcproof.isSome = true →
          (st'.nodes[id]!.get! view).get!.vcproof =
            (st.nodes[id]!.get! view).get!.vcproof →
          False) →
        let pf := (st'.nodes[id]!.get! view).get!.vcproof.get!.1
        (view = 0 → AbstractLogMultiview.ValidContextProofAt pf c.unseal_) ∧
        (view > 0 ∧ (LogMultiviewImplementation.decodeEntryProof pf).isSome =
          true → AbstractLogMultiview.ValidContextProofAt
            (LogMultiviewImplementation.decodeEntryProof pf).get!.2
              c.unseal_) := by
      intro id view hl' hs' hm' hv' hnew
      obtain ⟨hl, hs⟩ :=
          step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩
      have hm := (stepNode_mem pcall0 cparams crypto codec st tr qy id
          view h1 ⟨hl, hs⟩).1
      obtain ⟨_, hf⟩ := hfz id view ⟨hl, hs⟩
      have hvn : (st.nodes[id]!.get! view).get!.vcproof.isNone = true := by
        cases hx : (st.nodes[id]!.get! view).get!.vcproof with
        | none => rfl
        | some _ =>
          exact absurd ((hf ⟨hm, hm'⟩).1 (by rw [hx]; rfl))
              (hnew (by rw [hx]; rfl))
      by_cases hid : id = dest
      · subst hid
        have hqs : qy.isSome = true := h4.1.1 (by rw [hb]; exact ⟨hl, hs⟩)
        have hn :=
          new_vc_proof_is_filtered pcall0 cparams crypto codec st tr qy id
          view h1 h2 h3 hmv h4 (by rw [hb]; exact ⟨hl, hs⟩) hqs ⟨hl, hs⟩
        rw [hb] at hn
        exact hn ⟨hl', hs', hm, hm', hvn, hv'⟩
      · have e := (hf ⟨hm, hm'⟩).2 (by rw [hb]; exact hid)
        rw [e] at hv'
        simp only [Option.isNone_iff_eq_none] at hvn
        rw [hvn] at hv'; simp at hv'
    rcases hh' with ⟨id, hl', hs', hm', hv', he⟩
                     | ⟨id, view, hpos, hl', hs', hm', hv', he⟩
    · have := (key id 0 hl' hs' hm' hv' (fun hv e => hnot (.inl ⟨id,
        (step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩).1,
        (step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩).2,
        (stepNode_mem pcall0 cparams crypto codec st tr qy id 0 h1
          (step_honest_back pcall0 cparams crypto codec st tr qy id
              ⟨hl', hs'⟩)).1,
        hv, by rw [← e]; exact he⟩))).1 rfl
      rw [he] at this; exact this
    · have :=
        (key id view hl' hs' hm' hv' (fun hv e => hnot (.inr ⟨id, view, hpos,
        (step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩).1,
        (step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩).2,
        (stepNode_mem pcall0 cparams crypto codec st tr qy id view h1
          (step_honest_back pcall0 cparams crypto codec st tr qy id
              ⟨hl', hs'⟩)).1,
        hv, by rw [← e]; exact he⟩))).2 ⟨hpos, by rw [he]; rfl⟩
      rw [he] at this; exact this

theorem viewTr_local_or_noop {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l) :
    (∃ d' c' l', (viewTr pcall0 cparams crypto codec st tr qy view).base =
        .local_ d' c' l') ∨
    (viewTr pcall0 cparams crypto codec st tr qy view).base =
      .global .noop := by
  simp only [viewTr, JoinNetwork.transitionAt, hb,
      ProofBuilder.restrictTransition]
  unfold ProofBuilder.wrapTransition
  simp only
  refine (fun T (hT : ∃ C, T = EnumeratedNetwork.Transition.local_ dest C l) =>
    (?_ : (∃ d' c' l', (JoinNetwork.baseTransitionAt codec T view) =
      .local_ d' c' l') ∨
      JoinNetwork.baseTransitionAt codec T view = .global .noop)) _ ?_
  · obtain ⟨C, rfl⟩ := hT
    cases l with
    | timeout t => exact .inl ⟨_, _, _, rfl⟩
    | interrupt => simp only [JoinNetwork.baseTransitionAt]; split_ifs <;> simp
    | message cr src msg ps =>
      simp only [JoinNetwork.baseTransitionAt]; split <;>
          (try split_ifs) <;> simp
  · split_ifs <;> cases l <;> exact ⟨_, rfl⟩

theorem evalues_grow {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) : (Dafny.IMap.get st.extra view h).evalues ⊆
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          view h').evalues := by
  rcases stepState_view_cases pcall0 cparams crypto codec st tr qy view
      h h' with e | e
  · rw [e]
  · rw [e, nextExtra_evalues]
    split
    · exact Set.subset_union_left
    · exact le_refl _

theorem global_view_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      view h').send = (Dafny.IMap.get st.extra view h).send ∧
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      view h').evalues = (Dafny.IMap.get st.extra view h).evalues := by
  rcases stepState_view_cases pcall0 cparams crypto codec st tr qy view
      h h' with e | e
  · rw [e]; exact ⟨rfl, rfl⟩
  have hk : (stepTrk pcall0 cparams crypto codec st tr qy view).base =
      .global g := by
    have := (viewTr_shape pcall0 cparams crypto codec st tr qy view).1
    rw [hb] at this; exact this
  rw [e, (nextExtra_send _ _ _ _ _).1, nextExtra_evalues, hk]
  refine ⟨?_, rfl⟩
  unfold AbstractLogView.nextSend AbstractLogView.HonestSendTransitionOk
    AbstractLogView.MaliciousSendTransitionOk
  rw [hk]
  split_ifs <;> rfl

theorem byz_dest_view_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hn : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true))
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h' = Dafny.IMap.get st.extra view h := by
  obtain ⟨h0, h0', hfz, hc, _⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy view h1
  rcases hc with e | e
  · exact e
  rcases viewTr_local_or_noop pcall0 cparams crypto codec st tr qy view
      dest c l hb with
    ⟨d', c', l', hk⟩ | hk
  · rw [e]
    rw [AbstractLogView.nextBase_old]
    have hd := (viewTr_shape pcall0 cparams crypto codec st tr qy view).2.1
    rw [hb, hk] at hd
    simp only at hd
    subst hd
    have hcond : ¬ (d' < (viewSt st view h0).nodes.length ∧
        (viewSt st view h0).nodes[d']!.isSome = true) := by
      intro ⟨a, b⟩
      apply hn
      have hlen := (nodesOverNat_honest st h1.2.1 view d').1
      simp only [viewSt] at a b
      rw [hlen] at a
      exact
          ⟨a, by rw [(nodesOverNat_honest st h1.2.1 view d').2 a] at b; exact b⟩
    rw [hk]
    simp only [hcond, not_false_eq_true, ↓reduceIte]
    rfl
  · exact hfz (by rw [hk]; trivial)

theorem reqs_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (r : ViewValue × ViewProof)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    (HeldRequestAt (M1 := M1) (M2 := M2) st r → HeldRequestAt (M1 := M1)
        (M2 := M2) st' r) ∧
    ((match tr.base with | .local_ _ _ _ => False | .global _ => True) →
      (HeldRequestAt (M1 := M1) (M2 := M2) st' r → HeldRequestAt (M1 := M1)
          (M2 := M2) st r)) ∧
    (match tr.base with
     | .local_ _ ctx _ =>
       MultiviewContextStep pcall0 codec st tr ∧
         HeldRequestAt (M1 := M1) (M2 := M2) st' r ∧
         ¬ HeldRequestAt (M1 := M1) (M2 := M2) st r
       → AbstractLogMultiview.ValidContextReqsAt r ctx.unseal_
     | .global _ => True) := by
  intro st'
  have hmem' : ∀ v, Dafny.IMap.Mem st'.extra v :=
    fun v => (stepState_extra_mem pcall0 cparams crypto codec st tr qy v).2
      (h1.1 v)
  have hfz :=
      fun id view hh => view_node_proof_frozen pcall0 cparams crypto codec st tr
      qy id view h1 hh
  have hsend :
      ∀ v (h : Dafny.IMap.Mem st.extra v) (h' : Dafny.IMap.Mem st'.extra v),
      (Dafny.IMap.get st.extra v h).send.isSome = true →
      (Dafny.IMap.get st'.extra v h').send =
        (Dafny.IMap.get st.extra v h).send :=
    fun v h h' =>
      (view_step_frozen pcall0 cparams crypto codec st tr qy v h h').2.1
  refine ⟨?_, ?_, ?_⟩
  ·
    rintro (⟨id, view, hpos, hl, hs, hm, hv, hd, he⟩
        | ⟨view, hpos, h, hs, hp, hd, he⟩ |
      ⟨view, p, hpos, h, hin, hd, he⟩
                                                        | ⟨h, hin⟩ | ⟨id, hl, hs, hm, hv, he1, he2⟩)
    · obtain ⟨⟨hl', hs'⟩, hf⟩ := hfz id view ⟨hl, hs⟩
      have hm' := (stepNode_mem pcall0 cparams crypto codec st tr qy id
          view h1 ⟨hl, hs⟩).2
      have e := (hf ⟨hm, hm'⟩).1 hv
      exact .inl ⟨id, view, hpos, hl', hs', hm', by rw [e]; exact hv, by rw [e];
                                                                          exact
                                                                          hd,
        by rw [e]; exact he⟩
    · have e := hsend view h (hmem' view) hs
      exact .inr (.inl ⟨view, hpos, hmem' view, by rw [e]; exact hs, by rw [e];
                                                                         exact
                                                                         hp,
        by rw [e]; exact hd, by rw [e]; exact he⟩)
    · exact .inr (.inr (.inl ⟨view, p, hpos, hmem' view,
        evalues_grow pcall0 cparams crypto codec st tr qy view h
          (hmem' view) hin, hd, he⟩))
    · exact .inr (.inr (.inr (.inl ⟨hmem' 0,
        evalues_grow pcall0 cparams crypto codec st tr qy 0 h (hmem' 0) hin⟩)))
    · obtain ⟨⟨hl', hs'⟩, hf⟩ := hfz id 0 ⟨hl, hs⟩
      have hm' :=
          (stepNode_mem pcall0 cparams crypto codec st tr qy id 0 h1 ⟨hl, hs⟩).2
      have e := (hf ⟨hm, hm'⟩).1 hv
      exact .inr (.inr (.inr (.inr ⟨id, hl', hs', hm', by rw [e]; exact hv, by rw [e]; exact he1,
        by rw [e]; exact he2⟩)))
  ·
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    swap
    · intro hf; exact hf.elim
    intro _
    have en := (stepState_nodes_cases pcall0 cparams crypto codec st tr qy).1
        (by rw [hb]; trivial)
    rintro (⟨id, view, hpos, hl, hs, hm, hv, hd, he⟩
        | ⟨view, hpos, h, hs, hp, hd, he⟩ |
      ⟨view, p, hpos, h, hin, hd, he⟩
                                                        | ⟨h, hin⟩ | ⟨id, hl, hs, hm, hv, he1, he2⟩)
    · rw [show st'.nodes = st.nodes from en] at hl hs hm hv hd he
      exact .inl ⟨id, view, hpos, hl, hs, hm, hv, hd, he⟩
    · have e :=
          (global_view_frozen pcall0 cparams crypto codec st tr qy g hb view
          (h1.1 view) h).1
      rw [e] at hs hp hd he
      exact .inr (.inl ⟨view, hpos, h1.1 view, hs, hp, hd, he⟩)
    · have e :=
          (global_view_frozen pcall0 cparams crypto codec st tr qy g hb view
          (h1.1 view) h).2
      rw [e] at hin
      exact .inr (.inr (.inl ⟨view, p, hpos, h1.1 view, hin, hd, he⟩))
    · have e := (global_view_frozen pcall0 cparams crypto codec st tr qy g hb
          0 (h1.1 0) h).2
      rw [e] at hin
      exact .inr (.inr (.inr (.inl ⟨h1.1 0, hin⟩)))
    · rw [show st'.nodes = st.nodes from en] at hl hs hm hv he1 he2
      exact .inr (.inr (.inr (.inr ⟨id, hl, hs, hm, hv, he1, he2⟩)))
  ·
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · trivial
    simp only
    rintro ⟨hmv, hh', hnot⟩
    by_cases hdh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    swap
    ·
      exfalso
      apply hnot
      have hbz :=
        fun v => byz_dest_view_frozen pcall0 cparams crypto codec st tr
        qy h1 dest c l hb hdh v (h1.1 v) (hmem' v)
      have hnd : ∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true → ¬
            (match tr.base with | .local_ dest _ _ =>
                                   id = dest | .global _ => False) := by
        intro id hh hx; rw [hb] at hx; simp only at hx; subst hx; exact hdh hh
      rcases hh' with ⟨id, view, hpos, hl', hs', hm', hv', hd, he⟩
                       | ⟨view, hpos, h, hs, hp, hd, he⟩ |
        ⟨view, p, hpos, h, hin, hd, he⟩
            | ⟨h, hin⟩ | ⟨id, hl', hs', hm', hv', he1, he2⟩
      · obtain ⟨hl, hs⟩ :=
            step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩
        have hm := (stepNode_mem pcall0 cparams crypto codec st tr qy id
            view h1 ⟨hl, hs⟩).1
        have e := ((hfz id view ⟨hl, hs⟩).2 ⟨hm, hm'⟩).2 (hnd id ⟨hl, hs⟩)
        rw [e] at hv' hd he
        exact .inl ⟨id, view, hpos, hl, hs, hm, hv', hd, he⟩
      · rw [show Dafny.IMap.get st'.extra view h = _ from hbz view]
            at hs hp hd he
        exact .inr (.inl ⟨view, hpos, h1.1 view, hs, hp, hd, he⟩)
      · rw [show Dafny.IMap.get st'.extra view h = _ from hbz view] at hin
        exact .inr (.inr (.inl ⟨view, p, hpos, h1.1 view, hin, hd, he⟩))
      · rw [show Dafny.IMap.get st'.extra 0 h = _ from hbz 0] at hin
        exact .inr (.inr (.inr (.inl ⟨h1.1 0, hin⟩)))
      · obtain ⟨hl, hs⟩ :=
            step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hl', hs'⟩
        have hm := (stepNode_mem pcall0 cparams crypto codec st tr qy id
            0 h1 ⟨hl, hs⟩).1
        have e := ((hfz id 0 ⟨hl, hs⟩).2 ⟨hm, hm'⟩).2 (hnd id ⟨hl, hs⟩)
        rw [e] at hv' he1 he2
        exact .inr (.inr (.inr (.inr ⟨id, hl, hs, hm, hv', he1, he2⟩)))
    have hqs : qy.isSome = true := h4.1.1 (by rw [hb]; exact hdh)
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
    have nodeNew : ∀ (id : NodeID) (view : View),
        id < st'.nodes.length → st'.nodes[id]!.isSome = true →
        Dafny.IMap.Mem st'.nodes[id]!.get! view →
        (st'.nodes[id]!.get! view).get!.vproof.isSome = true →
        ((st.nodes[id]!.get! view).get!.vproof.isSome = true →
          (st'.nodes[id]!.get! view).get!.vproof =
            (st.nodes[id]!.get! view).get!.vproof →
          False) →
        (let vp := (st'.nodes[id]!.get! view).get!.vproof.get!
         (view = 0 → AbstractLogMultiview.ValidContextReqsAt
             (vp.2.1, vp.1) c.unseal_) ∧
         (view > 0 ∧ (LogMultiviewImplementation.decodeEntryProof vp.1).isSome =
           true → AbstractLogMultiview.ValidContextReqsAt
             (vp.2.1, (LogMultiviewImplementation.decodeEntryProof vp.1).get!.2)
               c.unseal_)) := by
      intro id view hl' hs' hm' hv' hnew
      obtain ⟨hl, hs⟩ := step_honest_back pcall0 cparams crypto codec st tr
          (some q) id ⟨hl', hs'⟩
      have hm := (stepNode_mem pcall0 cparams crypto codec st tr (some q) id
          view h1 ⟨hl, hs⟩).1
      obtain ⟨_, hf⟩ := hfz id view ⟨hl, hs⟩
      have hvn : (st.nodes[id]!.get! view).get!.vproof.isNone = true := by
        cases hx : (st.nodes[id]!.get! view).get!.vproof with
        | none => rfl
        | some _ =>
          exact absurd ((hf ⟨hm, hm'⟩).1 (by rw [hx]; rfl))
              (hnew (by rw [hx]; rfl))
      have hn :=
        new_node_proof_is_filtered pcall0 cparams crypto codec st tr (some q)
        id view h1 h2 h3 hmv h4 (by rw [hb]; exact hdh) rfl ⟨hl, hs⟩
      rw [hb] at hn
      exact hn ⟨hl', hs', hm, hm', hvn, hv'⟩
    have valNew : ∀ (view : View) (p : ViewValue × ViewProof),
        p ∈ (Dafny.IMap.get st'.extra view (hmem' view)).evalues →
        p ∉ (Dafny.IMap.get st.extra view (h1.1 view)).evalues →
        AbstractLogView.ValidContextValueAt p
          (LogMultiviewImplementation.unsealImpl q view c.unseal_) := by
      intro view p hin hnin
      have hn :=
        new_value_proof_is_filtered pcall0 cparams crypto codec st tr (some q)
        view p h1 h2 h3 hmv h4 (by rw [hb]; exact hdh) rfl
      simp only at hn
      have htrk : stepTrk pcall0 cparams crypto codec st tr (some q) view =
          viewTr pcall0 cparams crypto codec st tr (some q) view := rfl
      rcases viewTr_local_or_noop pcall0 cparams crypto codec st tr (some q)
          view dest c l hb with
        ⟨d', ck, lk, hk⟩ | hk
      · have hk' :
            (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
            .local_ d' ck lk := hk
        unfold viewTr at hk'
        rw [hk'] at hn
        have hv := hn (h1.1 view) (hmem' view) ⟨hin, hnin⟩
        obtain ⟨_, hck⟩ :=
          viewTr_ctx pcall0 cparams crypto codec st tr q view dest c l hb hdh
          d' ck lk hk
        subst hck
        exact hv
      · obtain ⟨_, _, hfz', _, _⟩ :=
            view_extra_step pcall0 cparams crypto codec st tr (some q) view h1
        have e := hfz' (by rw [hk]; trivial)
        exact absurd (by rw [← e]; exact hin) hnin
    rcases hh' with ⟨id, view, hpos, hl', hs', hm', hv', hd, he⟩
                     | ⟨view, hpos, h, hs, hp, hd, he⟩ |
      ⟨view, p, hpos, h, hin, hd, he⟩
          | ⟨h, hin⟩ | ⟨id, hl', hs', hm', hv', he1, he2⟩
    · have hh := step_honest_back pcall0 cparams crypto codec st tr
          (some q) id ⟨hl', hs'⟩
      have hm := (stepNode_mem pcall0 cparams crypto codec st tr (some q)
          id view h1 hh).1
      have := (nodeNew id view hl' hs' hm' hv'
        (fun hv e => hnot (.inl ⟨id, view, hpos, hh.1,
        hh.2, hm, hv, by rw [← e]; exact hd, by rw [← e]; exact he⟩))).2
          ⟨hpos, by rw [hd]; rfl⟩
      rw [hd, he] at this; exact this
    · by_cases hold :
          (Dafny.IMap.get st.extra view (h1.1 view)).send.isSome = true
      · exfalso
        have e := hsend view (h1.1 view) h hold
        rw [e] at hs hp hd he
        exact hnot (.inr (.inl ⟨view, hpos, h1.1 view, hs, hp, hd, he⟩))
      have hn := new_send_proof_is_filtered pcall0 cparams crypto codec st tr
        (some q) view h1 h2 h3 hmv h4 (by rw [hb]; exact hdh) rfl hpos
      rw [hb] at hn
      have := hn (h1.1 view) h ⟨by simpa using hold, hs, hp, by rw [hd]; rfl⟩
      simp only at this
      rw [hd, he] at this; exact this
    · have hnin : p ∉ (Dafny.IMap.get st.extra view (h1.1 view)).evalues :=
        fun hx =>
          hnot (.inr (.inr (.inl ⟨view, p, hpos, h1.1 view, hx, hd, he⟩)))
      obtain ⟨hus, hu1⟩ := valNew view p hin hnin
      have hr :=
          (unsealImpl_reqs q view c.unseal_ p.2 hus).2 ⟨hpos, by rw [hd]; rfl⟩
      rw [hu1, hd, he] at hr
      exact hr
    · have hnin : r ∉ (Dafny.IMap.get st.extra 0 (h1.1 0)).evalues :=
        fun hx => hnot (.inr (.inr (.inr (.inl ⟨h1.1 0, hx⟩))))
      obtain ⟨hus, hu1⟩ := valNew 0 r hin hnin
      have hr := (unsealImpl_reqs q 0 c.unseal_ r.2 hus).1 rfl
      rw [hu1] at hr
      exact hr
    · have hh := step_honest_back pcall0 cparams crypto codec st tr
          (some q) id ⟨hl', hs'⟩
      have hm :=
          (stepNode_mem pcall0 cparams crypto codec st tr (some q) id 0 h1 hh).1
      have := (nodeNew id 0 hl' hs' hm' hv'
        (fun hv e => hnot (.inr (.inr (.inr (.inr ⟨id, hh.1,
        hh.2, hm, hv, by rw [← e]; exact he1, by rw [← e]; exact he2⟩)))))).1
          rfl
      rw [he1, he2] at this; exact this

theorem value_proof_certified_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View)
    (p : ViewValue × ViewProof)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : AllProofsCertified pcall0 codec st)
    (h5 : MultiviewContextStep pcall0 codec st tr)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    ValueProofCertifiedAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy) view p := by
  intro h' hin
  have hm := h1.1 view
  by_cases hold : p ∈ (Dafny.IMap.get st.extra view hm).evalues
  · exact proof_value_pinned_step pcall0 cparams crypto codec st tr
      qy h1 h3 view _ _ (h4.2.2 view p hm hold)
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · have e := (global_view_frozen pcall0 cparams crypto codec st tr qy g
        hb view hm h').2
    rw [e] at hin; exact absurd hin hold
  by_cases hdh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  swap
  · have e :=
        byz_dest_view_frozen pcall0 cparams crypto codec st tr qy h1 dest c l
        hb hdh view hm h'
    rw [e] at hin; exact absurd hin hold
  have hqs : qy.isSome = true := h6.1.1 (by rw [hb]; exact hdh)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hqv := h6.2 q rfl
  rw [hb] at hqv
  have hval : AbstractLogView.ValidContextValueAt p
      (LogMultiviewImplementation.unsealImpl q view c.unseal_) := by
    have hn :=
      new_value_proof_is_filtered pcall0 cparams crypto codec st tr (some q)
      view p h1 h2 h3 h5 h6 (by rw [hb]; exact hdh) rfl
    simp only at hn
    rcases viewTr_local_or_noop pcall0 cparams crypto codec st tr (some q) view
        dest c l hb with
      ⟨d', ck, lk, hk⟩ | hk
    · have hk' : (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
          .local_ d' ck lk := hk
      unfold viewTr at hk'
      rw [hk'] at hn
      have hv := hn hm h' ⟨hin, hold⟩
      obtain ⟨_, hck⟩ :=
        viewTr_ctx pcall0 cparams crypto codec st tr q view dest c l hb hdh
        d' ck lk hk
      subst hck
      exact hv
    · obtain ⟨_, _, hfz', _, _⟩ :=
          view_extra_step pcall0 cparams crypto codec st tr (some q) view h1
      have e := hfz' (by rw [hk]; trivial)
      exact absurd (by rw [← e]; exact hin) hold
  intro hpos
  obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
      ⟨view - 1, (Nat.sub_add_cancel hpos).symm⟩
  obtain ⟨hs, hv1⟩ := hval
  have pin :=
      unseal_nonzero_pinned pcall0 cparams crypto codec st dest _ q h1 hqv w
      c.unseal_ p.2 hs
  rw [hv1] at pin
  exact proof_value_pinned_step pcall0 cparams crypto codec st tr (some q) h1 h3
      (w + 1) _ _ pin hpos

theorem proofs_certified_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : AllProofsCertified pcall0 codec st)
    (h5 : MultiviewContextStep pcall0 codec st tr)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    AllProofsCertified pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy) :=
  ⟨fun id view => node_proof_certified_step pcall0 cparams crypto codec
      st tr qy id view h1 h2 h3 h4 h5 h6,
    fun view => send_proof_certified_step pcall0 cparams crypto codec st tr qy
      view h1 h2 h3 h4 h5 h6,
    fun view p => value_proof_certified_step pcall0 cparams crypto codec
      st tr qy view p h1 h2 h3 h4 h5 h6⟩

theorem node_reading_same (node node' : Node)
    (h1 : ∀ view : View, NodeHasValueCert node view ↔
        NodeHasValueCert node' view) :
    (interpretNodeAt node').committed = (interpretNodeAt node).committed := by
  show decide (NodeCommitted node') = decide (NodeCommitted node)
  exact decide_eq_decide.mpr
    ⟨fun ⟨v, hv⟩ => ⟨v, (h1 v).2 hv⟩, fun ⟨v, hv⟩ => ⟨v, (h1 v).1 hv⟩⟩

theorem held_commit_nonnull {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (view : View) (h1 : InvarAt st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy) :
    let node := st.nodes[id]!.get!
    (node view).get!.vcommit.isSome = true →
      (node view).get!.vcommit.get!.isSome = true := by
  intro node hs
  have hw := h1.1 view
  have hq :=
      queryValid_at_view pcall0 cparams crypto codec st id evt qy h5 view hw
  have hget := region_nodesOverNat_get st.nodes id view h4.2 (h1.2.1 id view h4)
  have hlen := (nodesOverNat_honest st h1.2.1 view id).1
  have ha : id < (ProofBuilder.nodesOverNat st.nodes view).length := by
    rw [hlen]; exact h4.1
  have hb : (ProofBuilder.nodesOverNat st.nodes view)[id]!.isSome =
      true := by rw [hget]; rfl
  have hheld := hq.2.1 _ (honestNode_iff_get!.2 ⟨ha, hb, rfl⟩)
  have hget' : (viewSt st view hw).nodes[id]!.get! = (node view).get! := by
    show (ProofBuilder.nodesOverNat st.nodes view)[id]!.get! = _
    rw [hget]; rfl
  rw [hget'] at hheld
  exact (hheld hs).1

theorem multiview_commit_dispatch {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (unseal_ : LogMultiviewAPI.UnsealQ) (h1 : InvarAt st)
 (h3 : AllProofsCertified pcall0 codec st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy)
    (h6 : match evt with | .message _ _ => True | _ => False) :
    match evt with
    | .message msg sigs =>
      let ac :=
          interpretCommit pcall0 codec unseal_ (interpretPrivate st) id msg sigs
      (ac.isSome = true → (codec.dec msg).isSome = true) ∧
      (∀ ov, codec.dec msg = some ov →
        let view := ov.1
        ∃ h : Dafny.IMap.Mem st.extra view,
          let vres := (pcall0 (JoinProgram.codecAt codec view)).commit
            (LogMultiviewImplementation.unsealImpl qy view unseal_)
            (Dafny.IMap.get st.extra view h).priv id msg sigs
          ac = (if vres.isSome = true then some vres.get!.2.2 else none)) ∧
      (ac.isSome = true ∧ ac.get!.isSome = true →
        ∃ r, r ∈ interpretReqs (M1 := M1) (M2 := M2) st ∧ r.1 = ac.get!)
    | _ => False := by
  have hsu : ∀ v, stateUnseal pcall0 codec st.extra v unseal_ =
      LogMultiviewImplementation.unsealImpl qy v unseal_ := fun v =>
    funext fun pf => RuntimeLibrary.FutureOption.ext <| funext fun u => by
      cases u; exact stateUnseal_is_impl pcall0 cparams crypto codec st id evt
          qy v unseal_ pf h1 h4 h5
  revert h5 h6
  cases evt with
  | timeout t => intro _ h; exact h.elim
  | interrupt => intro _ h; exact h.elim
  | message msg sigs =>
  intro h5 _
  simp only
  cases hd : codec.dec msg with
  | none =>
    refine ⟨fun h => by simp [interpretCommit, hd] at h, fun ov hov => by simp at hov,
      fun ⟨h, _⟩ => by simp [interpretCommit, hd] at h⟩
  | some ov =>
  have hm := h1.1 ov.1
  have hac :
      interpretCommit pcall0 codec unseal_ (interpretPrivate st) id msg sigs =
      (if ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
          (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
          (Dafny.IMap.get st.extra ov.1 hm).priv id msg sigs).isSome = true
       then some ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
          (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
          (Dafny.IMap.get st.extra ov.1 hm).priv id msg sigs).get!.2.2
       else none) := by
    simp only [interpretCommit, hd, interpretPrivate, hm, not_true_eq_false,
        ↓reduceDIte, hsu]
  refine ⟨fun _ => rfl, fun ov' hov' => ?_, ?_⟩
  · cases hov'
    exact ⟨hm, hac⟩
  · rintro ⟨ha, hb⟩
    rw [hac] at ha hb ⊢
    generalize hres : (pcall0 (JoinProgram.codecAt codec ov.1)).commit
      (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
      (Dafny.IMap.get st.extra ov.1 hm).priv id msg sigs = res at ha hb ⊢
    cases res with
    | none => simp at ha
    | some r =>
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some] at hb ⊢
    have hq :=
        queryValid_at_view pcall0 cparams crypto codec st id _ qy h5 ov.1 hm
    have hget :=
        region_nodesOverNat_get st.nodes id ov.1 h4.2 (h1.2.1 id ov.1 h4)
    have hlen := (nodesOverNat_honest st h1.2.1 ov.1 id).1
    have ha' : id < (ProofBuilder.nodesOverNat st.nodes ov.1).length := by
      rw [hlen]; exact h4.1
    have hb' : (ProofBuilder.nodesOverNat st.nodes ov.1)[id]!.isSome =
        true := by rw [hget]; rfl
    have hnc := hq.1 (honestNode_iff_guard.2 ⟨ha', hb'⟩)
        (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
    have hev :
        JoinProgram.eventFor ov.1 codec.dec (Runtime.Event.message msg sigs) =
        .message msg sigs := by
      simp [JoinProgram.eventFor, hd]
    rw [hev] at hnc
    obtain ⟨hfwd, hconv⟩ := hnc
    simp only at hfwd hconv
    have hres' : (pcall0 (JoinProgram.codecAt codec ov.1)).commit
        (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
        (viewSt st ov.1 hm).extra.priv id msg sigs = some r := hres
    rw [hres'] at hconv
    obtain ⟨hns, hnv⟩ := hconv rfl
    obtain ⟨_, _, pf, hpf⟩ := hfwd hns
    rw [hnv] at hpf
    simp only [Option.get!_some] at hpf
    obtain ⟨rpf, hr⟩ :=
      viewValue_is_request_q pcall0 cparams crypto codec st id _ qy ov.1
      (r.2.2, pf) h1 h3 h4 h5 hm hpf hb
    exact ⟨_, hr, rfl⟩

theorem nextNodeLocal_commit_facts {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ d c l)
    (hnn : node.vcommit.isSome = true → node.vcommit.get!.isSome = true) :
    let node' := AbstractLogView.nextNodeLocal (pcall codec) crypto codec
      stk trk id node
    (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto trk.base = .message msg sigs →
      let res := (pcall codec).commit c.unseal_ stk.extra.priv d msg sigs
      node'.vcommit = (if res.isSome = true ∧ res.get!.2.2.isSome = true ∧
          (node.vcommit.isNone = true ∨ res.get!.1 < node.ventry.get!)
        then some res.get!.2.2 else node.vcommit)) ∧
    ((∀ msg sigs, EnumeratedNetwork.transitionEvent crypto trk.base ≠ .message msg sigs) →
      node'.vcommit = node.vcommit) ∧
    (node.vcommit.isSome = true ∧ node.vcommit.get!.isSome = true →
      node'.vcommit.isSome = true ∧ node'.vcommit.get!.isSome = true) ∧
    (node'.ccert.isSome = true ∧ node'.ccert.get!.isSome = true →
      (node.ccert.isSome = true ∧ node.ccert.get!.isSome = true) ∨
      (node'.vcommit.isSome = true ∧ node'.vcommit.get!.isSome = true)) := by
  intro node'
  have ev : node'.vcommit =
      (AbstractLogView.commitFields (pcall codec) crypto codec stk
      trk node).2.1 := by
    show (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
        node).vcommit = _
    unfold AbstractLogView.nextNodeLocal; rw [hloc]
  have ec : node'.ccert =
      (AbstractLogView.commitFields (pcall codec) crypto codec stk
      trk node).1 := by
    show (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
        node).ccert = _
    unfold AbstractLogView.nextNodeLocal; rw [hloc]
  have ev2 :
      (AbstractLogView.commitFields (pcall codec) crypto codec stk trk
        node).2.1 =
      (match EnumeratedNetwork.transitionEvent crypto trk.base with
       | .message msg sigs =>
         if ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).isSome ∧
             ((pcall codec).commit c.unseal_ stk.extra.priv d msg
                 sigs).get!.2.2.isSome ∧
             (node.vcommit.isNone ∨ ((pcall codec).commit c.unseal_
               stk.extra.priv d msg sigs).get!.1 < node.ventry.get!)
         then some ((pcall codec).commit c.unseal_ stk.extra.priv d
               msg sigs).get!.2.2
         else node.vcommit
       | _ => node.vcommit) := by
    unfold AbstractLogView.commitFields
    rw [hloc]
    dsimp only
    generalize EnumeratedNetwork.transitionEvent crypto (.local_ d c l) = E
    cases E <;> simp only []
    split_ifs <;> rfl
  have ec2 :
      (AbstractLogView.commitFields (pcall codec) crypto codec stk trk node).1 =
      (if node.ccert.isSome then node.ccert
       else match EnumeratedNetwork.transitionEvent crypto trk.base with
         | .message msg sigs =>
           if ((pcall codec).commit c.unseal_ stk.extra.priv d
               msg sigs).isSome ∧ stk.extra.sentry.isSome ∧
               ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).get!.1
                 = stk.extra.sentry.get! ∧
               stk.extra.send.isSome ∧
               ((pcall codec).commit c.unseal_ stk.extra.priv d
                 msg sigs).get!.2.2 = stk.extra.send.get!.1
           then some stk.extra.send.get!.1
           else none
         | _ => none) := by
    unfold AbstractLogView.commitFields
    rw [hloc]
    dsimp only
    cases l <;> rfl
  rw [ev2] at ev
  rw [ec2] at ec
  clear ev2 ec2
  generalize EnumeratedNetwork.transitionEvent crypto trk.base = E at ev ec ⊢
  refine ⟨fun msg sigs hE => ?_, fun hE => ?_, fun hv => ?_, fun hcc => ?_⟩
  · subst hE; rw [ev]
  · rw [ev]; cases E with
    | message msg sigs => exact absurd rfl (hE msg sigs)
    | _ => rfl
  · rw [ev]
    cases E with
    | message msg sigs =>
      dsimp only
      split_ifs with h
      · simp [h.2.1]
      · exact hv
    | _ => exact hv
  · rw [ec] at hcc
    by_cases hn : node.ccert.isSome = true
    · rw [iteT hn] at hcc; exact .inl hcc
    rw [iteF hn] at hcc
    right
    rw [ev]
    cases E with
    | message msg sigs =>
      dsimp only at hcc ⊢
      by_cases h :
          ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).isSome ∧
          stk.extra.sentry.isSome ∧
          ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).get!.1
            = stk.extra.sentry.get! ∧
          stk.extra.send.isSome ∧
          ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).get!.2.2
            = stk.extra.send.get!.1
      · rw [iteT h] at hcc
        have h2 : ((pcall codec).commit c.unseal_ stk.extra.priv d msg
            sigs).get!.2.2.isSome := by rw [h.2.2.2.2]; simpa using hcc.2
        split_ifs with hset
        · exact ⟨rfl, h2⟩
        · have hs : node.vcommit.isSome = true := by
            by_contra hx
            exact hset ⟨h.1, h2, Or.inl (by simpa using hx)⟩
          exact ⟨hs, hnn hs⟩
      · rw [iteF h] at hcc; simp at hcc
    | _ => simp at hcc

theorem view_commit_step_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h7 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h8 : match tr.base with | .local_ dest _ _ => id =
                              dest | .global _ => False)
    (h9 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let vx := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
    let brtr :=
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec vx.ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := tr.abs }
    let node := st.nodes[id]!.get!
    let node' := (vx.node' crypto codec pcall0) st rtr id node
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let atview : Prop :=
      match evt with
      | .message msg _ => ∃ ov, codec.dec msg = some ov ∧ ov.1 = view
      | _ => False
    qy.isSome = true ∧
    Dafny.IMap.Mem node view ∧ Dafny.IMap.Mem node' view ∧
    ∃ h : Dafny.IMap.Mem st.extra view,
      (match tr.base with
       | .local_ _ ctx _ =>
         let unseal_ := ctx.unseal_
         atview →
           ∀ q : Query, qy = some q →
             match evt with
             | .message msg sigs =>
               let res := (pcall0 (JoinProgram.codecAt codec view)).commit
                 (LogMultiviewImplementation.unsealImpl q view unseal_)
                 (Dafny.IMap.get st.extra view h).priv id msg sigs
               (node' view).get!.vcommit =
                 (if res.isSome = true ∧ res.get!.2.2.isSome = true ∧
                     ((node view).get!.vcommit.isNone = true ∨
                       res.get!.1 < (node view).get!.ventry.get!)
                  then some res.get!.2.2 else (node view).get!.vcommit)
             | _ => True
       | .global _ => False) ∧
      (¬ atview → (node' view).get!.vcommit = (node view).get!.vcommit) ∧
      ((node view).get!.vcommit.isSome = true ∧
        (node view).get!.vcommit.get!.isSome = true
        → (node' view).get!.vcommit.isSome = true ∧
          (node' view).get!.vcommit.get!.isSome = true) ∧
      ((node' view).get!.ccert.isSome = true ∧
        (node' view).get!.ccert.get!.isSome = true
        → ((node view).get!.ccert.isSome = true ∧
          (node view).get!.ccert.get!.isSome = true) ∨
          ((node' view).get!.vcommit.isSome = true ∧
           (node' view).get!.vcommit.get!.isSome = true)) := by
  intro vx brtr rtr node node' evt atview
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h8; exact h8.elim
  rw [hb] at h8
  have h8' : id = dest := h8
  subst h8'
  have hqs : qy.isSome = true := h7.1.mp (by rw [hb]; exact h9)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hm := h1.1 view
  have hnm : Dafny.IMap.Mem node view := h1.2.1 id view h9
  obtain ⟨hm', hk⟩ :=
      view_node_key_get pcall0 cparams crypto codec st tr (some q) id
      node view hm hnm
  have hev : evt = EnumeratedNetwork.transitionEvent crypto (.local_ id c l) := by
    show EnumeratedNetwork.transitionEvent crypto tr.base = _; rw [hb]
  refine ⟨rfl, hnm, hm', hm, ?_⟩
  have hnoop : (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      .global .noop → (node' view).get! = (node view).get! := by
    intro hk0; rw [hk, hk0]
  have hloc :
      ∀ kl, (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      .local_ id (viewCtx codec q c view) kl →
      (node' view).get! =
        AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec view))
        crypto (JoinProgram.codecAt codec view) (viewSt st view hm)
          (viewTr pcall0 cparams crypto codec st tr (some q) view) id
        (node view).get! := by
    intro kl hk0
    rw [hk, hk0]
    simp only [AbstractLogView.nextNode, hk0, ↓reduceIte]
  have hfacts := fun kl
      (hk0 : (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      .local_ id (viewCtx codec q c view) kl) =>
    nextNodeLocal_commit_facts pcall0 crypto (JoinProgram.codecAt codec view)
      (viewSt st view hm)
      (viewTr pcall0 cparams crypto codec st tr (some q) view) id
        (node view).get! id
      (viewCtx codec q c view) kl hk0
      (held_commit_nonnull pcall0 cparams crypto codec st id _ q view h1 h9
        (by have := h7.2 q rfl; rw [hb] at this; exact this))
  have hsh := (viewTr_shape pcall0 cparams crypto codec st tr (some q) view).2.2
  rw [hb] at hsh
  have hsh' := hsh h9 q rfl
  have keep : (node' view).get!.vcommit = (node view).get!.vcommit ∧
      ((node' view).get!.ccert.isSome = true ∧
        (node' view).get!.ccert.get!.isSome = true →
        ((node view).get!.ccert.isSome = true ∧
            (node view).get!.ccert.get!.isSome = true) ∨
        ((node' view).get!.vcommit.isSome = true ∧
         (node' view).get!.vcommit.get!.isSome = true)) →
      ¬ atview →
      (match EnumeratedNetwork.Transition.local_ id c l with
       | .local_ _ ctx _ =>
         let unseal_ := ctx.unseal_
         atview →
           ∀ q' : Query, some q = some q' →
             match (generalizing := false) evt with
             | .message msg sigs =>
               let res := (pcall0 (JoinProgram.codecAt codec view)).commit
                 (LogMultiviewImplementation.unsealImpl q' view unseal_)
                 (Dafny.IMap.get st.extra view hm).priv id msg sigs
               (node' view).get!.vcommit =
                 (if res.isSome = true ∧ res.get!.2.2.isSome = true ∧
                     ((node view).get!.vcommit.isNone = true ∨
                       res.get!.1 < (node view).get!.ventry.get!)
                  then some res.get!.2.2 else (node view).get!.vcommit)
             | _ => True
       | .global _ => False) ∧
      (¬ atview → (node' view).get!.vcommit = (node view).get!.vcommit) ∧
      ((node view).get!.vcommit.isSome = true ∧
        (node view).get!.vcommit.get!.isSome = true
        → (node' view).get!.vcommit.isSome = true ∧
          (node' view).get!.vcommit.get!.isSome = true) ∧
      ((node' view).get!.ccert.isSome = true ∧
        (node' view).get!.ccert.get!.isSome = true
        → ((node view).get!.ccert.isSome = true ∧
          (node view).get!.ccert.get!.isSome = true) ∨
          ((node' view).get!.vcommit.isSome = true ∧
           (node' view).get!.vcommit.get!.isSome = true)) := by
    intro ⟨hv, hcc⟩ hat
    exact
        ⟨fun h => absurd h hat, fun _ => hv, fun x => by rw [hv]; exact x, hcc⟩
  have hnotmsg :
      ∀ kl, (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      .local_ id (viewCtx codec q c view) kl →
        (∀ cr src msg ps, kl ≠ .message cr src msg ps) →
      ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (viewTr pcall0 cparams crypto codec st tr (some q) view).base ≠
          .message msg sigs := by
    intro kl hk0 hkl msg sigs
    rw [hk0]
    cases kl with
    | message cr src m ps => exact absurd rfl (hkl cr src m ps)
    | _ => simp [EnumeratedNetwork.transitionEvent]
  have localKeep :
      ∀ kl, (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      .local_ id (viewCtx codec q c view) kl →
        (∀ cr src msg ps, kl ≠ .message cr src msg ps) →
      (node' view).get!.vcommit = (node view).get!.vcommit ∧
      ((node' view).get!.ccert.isSome = true ∧
        (node' view).get!.ccert.get!.isSome = true →
        ((node view).get!.ccert.isSome = true ∧
            (node view).get!.ccert.get!.isSome = true) ∨
        ((node' view).get!.vcommit.isSome = true ∧
         (node' view).get!.vcommit.get!.isSome = true)) := by
    intro kl hk0 hkl
    obtain ⟨_, hb2, _, hd2⟩ := hfacts kl hk0
    rw [hloc kl hk0]
    exact ⟨hb2 (hnotmsg kl hk0 hkl), hd2⟩
  have noopKeep :
      (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      .global .noop → (node' view).get!.vcommit = (node view).get!.vcommit ∧
      ((node' view).get!.ccert.isSome = true ∧
        (node' view).get!.ccert.get!.isSome = true →
        ((node view).get!.ccert.isSome = true ∧
            (node view).get!.ccert.get!.isSome = true) ∨
        ((node' view).get!.vcommit.isSome = true ∧
         (node' view).get!.vcommit.get!.isSome = true)) := by
    intro hk0
    rw [hnoop hk0]
    exact ⟨rfl, .inl⟩
  cases l with
  | interrupt =>
    have hat : ¬ atview := by
      show ¬ (match (generalizing := false)
          evt with | .message msg _ => _ | _ => False)
      rw [hev]; simp [EnumeratedNetwork.transitionEvent]
    by_cases hz : view = 0
    · exact keep (localKeep _ (hsh'.1 hz) (fun _ _ _ _ h => by cases h)) hat
    · exact keep (noopKeep (hsh'.2 (Nat.pos_of_ne_zero hz))) hat
  | timeout t =>
    have hat : ¬ atview := by
      show ¬ (match (generalizing := false)
          evt with | .message msg _ => _ | _ => False)
      rw [hev]; simp [EnumeratedNetwork.transitionEvent]
    exact keep (localKeep _ hsh' (fun _ _ _ _ h => by cases h)) hat
  | message cr src msg ps =>
    obtain ⟨hA, hB, hC⟩ := hsh'
    have hevm : evt = .message msg (EnumeratedNetwork.signMessages crypto ps src) := by
      rw [hev]; rfl
    have hatv : atview ↔ ∃ ov, codec.dec msg = some ov ∧ ov.1 = view := by
      show (match (generalizing := false)
          evt with | .message msg _ => _ | _ => False) ↔ _
      rw [hevm]
    by_cases hat : ∃ ov, codec.dec msg = some ov ∧ ov.1 = view
    · obtain ⟨ov, hd, hv⟩ := hat
      have hk0 := hA ov hd hv
      obtain ⟨ha2, _, hc2, hd2⟩ := hfacts _ hk0
      have hn := hloc _ hk0
      refine ⟨?_, fun h => absurd (hatv.2 ⟨ov, hd, hv⟩) h, ?_, ?_⟩
      · intro _ q' hq'
        cases hq'
        show (match (generalizing := false) evt with
          | .message msg sigs =>
            (node' view).get!.vcommit =
              (if ((pcall0 (JoinProgram.codecAt codec view)).commit
                  (LogMultiviewImplementation.unsealImpl q view c.unseal_)
                  (Dafny.IMap.get st.extra view hm).priv id msg sigs).isSome =
                    true ∧
                ((pcall0 (JoinProgram.codecAt codec view)).commit
                  (LogMultiviewImplementation.unsealImpl q view c.unseal_)
                  (Dafny.IMap.get st.extra view hm).priv id msg
                    sigs).get!.2.2.isSome = true ∧
                ((node view).get!.vcommit.isNone = true ∨
                  ((pcall0 (JoinProgram.codecAt codec view)).commit
                  (LogMultiviewImplementation.unsealImpl q view c.unseal_)
                  (Dafny.IMap.get st.extra view hm).priv id msg sigs).get!.1 <
                    (node view).get!.ventry.get!)
               then some ((pcall0 (JoinProgram.codecAt codec view)).commit
                  (LogMultiviewImplementation.unsealImpl q view c.unseal_)
                  (Dafny.IMap.get st.extra view hm).priv id msg sigs).get!.2.2
               else (node view).get!.vcommit)
          | _ => True)
        rw [hevm]
        dsimp only
        rw [hn]
        have e :=
            ha2 msg (EnumeratedNetwork.signMessages crypto ps src) (by rw [hk0]; rfl)
        rw [e]
        rfl
      · intro x; rw [hn]; exact hc2 x
      · intro x; rw [hn] at x ⊢; exact hd2 x
    · have hat' : ¬ atview := fun h => hat (hatv.1 h)
      cases hd : codec.dec msg with
      | none =>
        refine keep (noopKeep (hC ?_)) hat'
        rintro ⟨ov, h, _⟩; rw [hd] at h; cases h
      | some ov =>
        by_cases hv2 : ov.1 + 1 = view
        · exact keep (localKeep _ (hB ov hd hv2) (fun _ _ _ _ h => by cases h))
              hat'
        · refine keep (noopKeep (hC ?_)) hat'
          rintro ⟨ov', h, h'⟩
          rw [hd] at h; cases h
          rcases h' with h' | h'
          · exact hat ⟨ov, hd, h'⟩
          · exact hv2 h'

theorem node_certificate_stable {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h5 : match tr.base with | .local_ dest _ _ => id =
                              dest | .global _ => False)
    (h6 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hAP : AllProofsCertified pcall0 codec st) :
    let vx1 := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
    let brtr :=
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec vx1.ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := tr.abs }
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    let node := st.nodes[id]!.get!
    let node' := (vx1.node' crypto codec pcall0) st rtr id node
    let apcall := interpretPrivateCall pcall0 codec
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    (interpretNodeAt node').committed =
      (match tr.base with
       | .local_ _ ctx _ =>
         ((interpretNodeAt node).committed ||
           decide (AbstractLogMultiview.CommitReceiveTransitionOk codec apcall
             ast.extra id evt ctx.unseal_))
       | .global _ => (interpretNodeAt node).committed) := by
  intro vx1 brtr rtr ast node node' apcall evt
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h5; exact h5.elim
  rw [hb] at h5
  have h5' : id = dest := h5
  subst h5'
  have hqs : qy.isSome = true := h4.1.mp (by rw [hb]; exact h6)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hqv := h4.2 q rfl
  rw [hb] at hqv
  have hvcs :=
    fun v => view_commit_step_at pcall0 cparams crypto codec st tr (some q)
    id v h1 h4 (by rw [hb]) h6
  have hev : evt = EnumeratedNetwork.transitionEvent crypto (.local_ id c l) := by
    show EnumeratedNetwork.transitionEvent crypto tr.base = _; rw [hb]
  have hmem : ∀ v, Dafny.IMap.Mem node v ∧ Dafny.IMap.Mem node' v :=
    fun v => ⟨(hvcs v).2.1, (hvcs v).2.2.1⟩
  have same : (∀ v, (node' v).get!.vcommit = (node v).get!.vcommit) →
      (interpretNodeAt node').committed = (interpretNodeAt node).committed := by
    intro hk
    apply node_reading_same
    intro v
    simp only [NodeHasValueCert, hk v, (hmem v).1, (hmem v).2, true_and]
  have keepAt : ∀ v, ¬ (match (generalizing := false) evt with
      | .message msg _ => ∃ ov, codec.dec msg = some ov ∧ ov.1 = v
      | _ => False) → (node' v).get!.vcommit = (node v).get!.vcommit := by
    intro v hn
    obtain ⟨_, _, _, _, _, hB, _, _⟩ := hvcs v
    exact hB hn
  have notCR : ∀ e : Event, evt = e →
      ¬ AbstractLogMultiview.CommitReceiveTransitionOk codec apcall ast.extra id
        e c.unseal_ →
      (∀ v, (node' v).get!.vcommit = (node v).get!.vcommit) →
      (interpretNodeAt node').committed =
        ((interpretNodeAt node).committed ||
          decide (AbstractLogMultiview.CommitReceiveTransitionOk codec apcall
            ast.extra id e c.unseal_)) := by
    intro e _ hn hk
    rw [decide_eq_false hn, Bool.or_false]
    exact same hk
  dsimp only
  cases l with
  | interrupt =>
    have he : evt = .interrupt := by rw [hev]; rfl
    refine notCR _ rfl (by rw [he]; exact fun h => h)
      (fun v => keepAt v (by rw [he]; exact fun h => h))
  | timeout t =>
    have he : evt = .timeout t := by rw [hev]; rfl
    refine notCR _ rfl (by rw [he]; exact fun h => h)
      (fun v => keepAt v (by rw [he]; exact fun h => h))
  | message cr src msg ps =>
  have hqv' :
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
          codec pcall0) st id
      (.message msg (EnumeratedNetwork.signMessages crypto ps src)) q := hqv
  have hdisp := multiview_commit_dispatch pcall0 cparams crypto codec st id
    (.message msg (EnumeratedNetwork.signMessages crypto ps src)) q c.unseal_ h1 hAP
      h6 hqv' trivial
  have he : evt =
      .message msg (EnumeratedNetwork.signMessages crypto ps src) := by rw [hev]; rfl
  rw [he] at keepAt notCR
  rw [he]
  obtain ⟨hac1, hac2, hac3⟩ := hdisp
  set sigs := EnumeratedNetwork.signMessages crypto ps src with hsigs
  have hcr :
      AbstractLogMultiview.CommitReceiveTransitionOk codec apcall ast.extra id
      (.message msg sigs) c.unseal_ ↔
      ((interpretCommit pcall0 codec c.unseal_ (interpretPrivate st) id msg
       sigs).isSome = true ∧
       (interpretCommit pcall0 codec c.unseal_ (interpretPrivate st) id msg
           sigs).get!.isSome = true ∧
       ∃ r, r ∈ interpretReqs (M1 := M1) (M2 := M2) st ∧ r.1 =
           (interpretCommit pcall0 codec c.unseal_ (interpretPrivate st) id
             msg sigs).get!) :=
    Iff.rfl
  cases hd : codec.dec msg with
  | none =>
    have hn : (interpretCommit pcall0 codec c.unseal_ (interpretPrivate st) id
        msg sigs).isSome = false := by
      cases hx :
          (interpretCommit pcall0 codec c.unseal_ (interpretPrivate st) id
          msg sigs).isSome
      · rfl
      · have := hac1 hx; rw [hd] at this; cases this
    refine notCR _ rfl
      (fun h => by rw [hcr, hn] at h; exact absurd h.1 (by simp))
      (fun v => keepAt v ?_)
    rintro ⟨ov, h, _⟩; rw [hd] at h; cases h
  | some ov =>
  obtain ⟨hk, hac⟩ := hac2 ov hd
  generalize hres : (pcall0 (JoinProgram.codecAt codec ov.1)).commit
    (LogMultiviewImplementation.unsealImpl q ov.1 c.unseal_)
    (Dafny.IMap.get st.extra ov.1 hk).priv id msg sigs = vres at hac
  have hother : ∀ v, v ≠ ov.1 → (node' v).get!.vcommit =
      (node v).get!.vcommit := by
    intro v hv
    apply keepAt v
    rintro ⟨ov', h, h'⟩
    rw [hd] at h; cases h
    exact hv h'.symm
  obtain ⟨_, _, _, hk', hA, _, _, _⟩ := hvcs ov.1
  rw [hb] at hA
  have hA' := hA ⟨ov, hd, rfl⟩ q rfl
  have hnode' : node' =
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
          crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          LogMultiviewImplementation.context crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
            (some q)
          (.local_ id c (.message cr src msg ps)),
        abs := tr.abs } id st.nodes[id]!.get! := by
    show ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
      crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          LogMultiviewImplementation.context crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
            (some q) tr.base,
        abs := tr.abs } id st.nodes[id]!.get! = _
    rw [hb]
  rw [← hnode'] at hA'
  have hA'' : (node' ov.1).get!.vcommit =
      (if vres.isSome = true ∧ vres.get!.2.2.isSome = true ∧
          ((node ov.1).get!.vcommit.isNone = true ∨
            vres.get!.1 < (node ov.1).get!.ventry.get!)
       then some vres.get!.2.2 else (node ov.1).get!.vcommit) := by
    rw [← hres]; exact hA'
  clear hA hA'
  by_cases hv : vres.isSome = true ∧ vres.get!.2.2.isSome = true
  swap
  ·
    rw [iteF (fun h => hv ⟨h.1, h.2.1⟩)] at hA''
    refine notCR _ rfl ?_ (fun v => ?_)
    · rw [hcr]
      rintro ⟨a, b, _⟩
      rw [hac] at a b
      apply hv
      cases vres with
      | none => simp at a
      | some x => simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
                   at b; exact ⟨rfl, b⟩
    · by_cases hvk : v = ov.1
      · subst hvk; exact hA''
      · exact hother v hvk
  ·
    obtain ⟨hv1, hv2⟩ := hv
    have hacV : interpretCommit pcall0 codec c.unseal_
        (interpretPrivate st) id msg sigs =
        some vres.get!.2.2 := by rw [hac, iteT hv1]
    obtain ⟨rv, hrv, hrv1⟩ := hac3 ⟨by rw [hacV]; rfl, by rw [hacV]; exact hv2⟩
    rw [hacV] at hrv1
    simp only [Option.get!_some] at hrv1
    have hfire :
        AbstractLogMultiview.CommitReceiveTransitionOk codec apcall ast.extra id
          (.message msg sigs) c.unseal_ := by
      rw [hcr, hacV]; exact ⟨rfl, hv2, rv, hrv, hrv1⟩
    have hcv' : NodeHasValueCert node' ov.1 := by
      refine ⟨(hmem ov.1).2, ?_⟩
      by_cases hlow : (node ov.1).get!.vcommit.isNone = true ∨
          vres.get!.1 < (node ov.1).get!.ventry.get!
      · rw [hA'', iteT ⟨hv1, hv2, hlow⟩]; exact ⟨rfl, hv2⟩
      · rw [hA'', iteF (fun h => hlow h.2.2)]
        have hps : (node ov.1).get!.vcommit.isSome = true := by
          by_contra hx; exact hlow (Or.inl (by simpa using hx))
        exact ⟨hps, held_commit_nonnull pcall0 cparams crypto codec st id _ q
          ov.1 h1 h6 hqv hps⟩
    rw [decide_eq_true hfire, Bool.or_true]
    exact decide_eq_true ⟨ov.1, hcv'⟩

theorem stepNode_is_vertex_node {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (hl : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hh : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get! =
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
        crypto codec pcall0) st
        { base := ProofBuilder.restrictTransition
            LogMultiviewImplementation.context crypto codec
              (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
                qy
              tr.base,
          abs := tr.abs } id st.nodes[id]!.get! := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hh.2
  rw [(stepState_nodes_cases pcall0 cparams crypto codec st tr qy).2 hl,
    nextNodes_some   _ _ _ id n hn, hn]
  rfl

theorem certs_linked_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h8 : AllCertsLinked st) :
    NodeCertLinkedAt (stepState pcall0 cparams crypto codec st tr qy) id
      view := by
  intro ⟨hid', hs', hm', hcc⟩
  obtain ⟨hid, hs⟩ :=
      step_honest_back pcall0 cparams crypto codec st tr qy id ⟨hid', hs'⟩
  have hpre := h8 id view
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · have e := (stepState_nodes_cases pcall0 cparams crypto codec st tr qy).1
        (by rw [hb]; trivial)
    rw [e] at hm' hcc ⊢
    exact hpre ⟨hid, hs, hm', hcc⟩
  by_cases hd : id = dest
  · subst hd
    have hn := stepNode_is_vertex_node pcall0 cparams crypto codec st tr qy id
      (by rw [hb]; trivial) ⟨hid, hs⟩
    obtain ⟨_, hnm, _, _, _, _, hkeep, hfresh⟩ :=
      view_commit_step_at pcall0 cparams crypto codec st
      tr qy id view h1 h6 (by rw [hb]) ⟨hid, hs⟩
    rw [hn] at hcc ⊢
    rcases hfresh hcc with hold | hnew
    · exact hkeep (hpre ⟨hid, hs, hnm, hold⟩)
    · exact hnew
  · obtain ⟨_, _, _, hnm, _, hun, _⟩ :=
      view_node_step pcall0 cparams crypto codec st tr qy id view h1 ⟨hid, hs⟩
    have hx :
        ¬ (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => dest = id | .global _ => False) := by
      intro hx
      have := viewTr_local_at pcall0 cparams crypto codec st tr qy view id hx
      rw [hb] at this
      exact hd this
    have e := hun hx
    rw [e] at hcc ⊢
    exact hpre ⟨hid, hs, hnm, hcc⟩

end LogMultiviewRestriction
