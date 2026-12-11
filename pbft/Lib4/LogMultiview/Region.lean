import Lib4.LogMultiview.ViewJoin

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

def MultiviewContextStep {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P)
    (tr : Transition P Nonce) : Prop :=
  let ast := ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
    interpretNode st
  let atr : AbstractLogMultiview.Transition (Private P) Nonce :=
    { base := tr.base,
      abs := { priv := interpretPrivate st,
               vproof := none, vcproof := none,
               reqs := ∅, proofs := ∅ } }
  match tr.base with
  | .local_ dest ctx _ =>
    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    → AbstractLogMultiview.ValidContextNodes ast.nodes ctx.unseal_ ∧
      AbstractLogMultiview.ValidContextExtra ast.extra ctx.unseal_ ∧
      AbstractLogMultiview.ValidContextInterrupt atr ∧
      AbstractLogMultiview.ValidContextRequest ctx
  | .global _ => True

theorem viewValue_is_request_q {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (view : View)
    (p : ViewValue × ViewProof)
    (h1 : InvarAt st) (h2 : AllProofsCertified pcall0 codec st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy)
    (h6 : Dafny.IMap.Mem st.extra view)
    (h7 : p ∈ (Dafny.IMap.get st.extra view h6).evalues)
    (h8 : p.1.isSome = true) :
    ∃ rpf : ViewProof, HeldRequestAt (M1 := M1) (M2 := M2) st (p.1, rpf) := by
  have _ := h4
  induction view using Nat.strong_induction_on generalizing p with
  | _ view ih =>
  rcases Nat.eq_zero_or_pos view with hz | hpos
  · subst hz
    exact ⟨p.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, h7⟩)))⟩
  cases hd : LogMultiviewImplementation.decodeEntryProof p.2 with
  | some d =>
    refine ⟨d.2, Or.inr (Or.inr (Or.inl ⟨view, p, hpos, h6, h7, ?_, rfl⟩))⟩
    simp only [hd, bareProof, Option.isSome_some, ↓reduceIte, Option.get!_some]
  | none =>
    have hpin := h2.2.2 view p h6 h7 hpos
    simp only at hpin
    obtain ⟨hs, hbare⟩ := hpin
    have hb := hbare hd
    generalize hpc :
        viewProofCheck pcall0 codec st.extra (view - 1) p.2 = pc at hs hb
    cases pc with
    | none => simp at hs
    | some oc =>
    cases oc with
    | none =>
      have := hb.1 rfl
      cases hp1 : p.1 <;> simp_all
    | some cert =>
    have hq : viewCertValue pcall0 codec st.extra (view - 1) cert = some p.1 :=
        hb.2 rfl
    have hw := h1.1 (view - 1)
    simp only [viewCertValue, hw, dite_true,
      AbstractLogView.privateCertificateValue,
      AbstractLogView.privateCertificateValueHelper] at hq
    obtain ⟨u, hu, hpu⟩ : ∃ u, u < view ∧
        (pcall0 (JoinProgram.codecAt codec u)).pcertx
          (Dafny.IMap.get st.extra u (h1.1 u)).priv cert = some p.1 := by
      split at hq
      next hcv =>
        refine ⟨view - 1, by omega, ?_⟩
        exact hq
      · simp only [earlierCertProxy] at hq
        split at hq
        · simp at hq
        next hc =>
          refine ⟨cert.view, ?_, hq⟩
          have := (not_or.mp hc).1
          exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le this) (Nat.sub_le _ _)
    have hv := queryValid_at_view pcall0 cparams crypto codec st id evt
        qy h5 u (h1.1 u)
    have hsec := hv.2.2.2.2.2.2.2.1 cert
    simp only [viewSt] at hsec
    rw [hpu] at hsec
    obtain ⟨pf2, hpf2⟩ := hsec rfl
    exact ih u hu (p.1, pf2) (h1.1 u) hpf2 h8

theorem multiviewContextStep_local {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h : MultiviewContextStep pcall0 codec st tr) :
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    AbstractLogMultiview.ValidContextNodes ast.nodes c.unseal_ ∧
    AbstractLogMultiview.ValidContextExtra
      (interpretExtra pcall0 codec st) c.unseal_ ∧
    AbstractLogMultiview.ValidContextInterrupt
      ({ base := .local_ dest c l,
         abs := { priv := interpretPrivate st,
                  vproof := none, vcproof := none,
                  reqs := ∅, proofs := ∅ } } : AbstractLogMultiview.Transition
                    (Private P) Nonce) ∧
    AbstractLogMultiview.ValidContextRequest c := by
  intro ast
  simp only [MultiviewContextStep, hb] at h
  have hn : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
    refine ⟨?_, ?_⟩
    · simp only [ast, ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec]; exact hh.1
    · simp only [ast, ProofBuilder.semiInterpretStateExtra]
      rw [semiInterpretNodes_is_some _ _ _ _ hh.1]; exact hh.2
  obtain ⟨a, b, i, d⟩ := h hn
  exact ⟨a, b, i, d⟩

theorem multiviewContextStep_of_honest {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P)
    (tr : Transition P Nonce)
    (abs : AbstractLogMultiview.ExtraTransition (Private P))
    (h : AbstractLogMultiview.HonestContextStep
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
        interpretNode st) ({ base := tr.base, abs := abs } :
        AbstractLogMultiview.Transition (Private P) Nonce)) :
    MultiviewContextStep pcall0 codec st tr := by
  unfold MultiviewContextStep
  unfold AbstractLogMultiview.HonestContextStep
    AbstractLogMultiview.ContextStep at h
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · trivial
  · simp only [hb] at h
    intro _ _ hd
    obtain ⟨a, b, i, r⟩ := h (honestNode_iff_guard.2 hd)
    refine ⟨a, b, ?_, r⟩
    revert i
    unfold AbstractLogMultiview.ValidContextInterrupt
    simp only
    exact id

theorem heldRequest_unseals {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h : MultiviewContextStep pcall0 codec st tr) (r : ViewValue × ViewProof)
    (hr : HeldRequestAt (M1 := M1) (M2 := M2) st r) :
    c.unseal_ r.2 () = some r.1 ∧ r.1.isSome = true := by
  have hx :=
      (multiviewContextStep_local pcall0 codec st tr dest c l hb hh h).2.1
  exact hx.1 r hr

theorem send_in_values_q {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy)
    (w : View) (h : Dafny.IMap.Mem st.extra w) :
    AbstractLogView.SendValueInValues (Dafny.IMap.get st.extra w h) := by
  have hv := queryValid_at_view pcall0 cparams crypto codec st id evt qy hq w h
  exact hv.2.2.2.2.2.2.2.2.1

theorem region_nodesOverNat_get (nodes : List (Option Node)) (id : Nat)
    (view : View) (hs : nodes[id]!.isSome = true)
    (hm : Dafny.IMap.Mem nodes[id]!.get! view) :
    (ProofBuilder.nodesOverNat nodes view)[id]! =
      some ((nodes[id]!.get! view).get!) := by
  rw [nodesOverNat_bang]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn] at hm ⊢
  simp only [Option.get!_some] at hm ⊢
  simp only [hm, ↓reduceDIte, Dafny.IMap.get_eq n view hm, Option.get!_some]

theorem unsealImplZero_of_some (u : LogMultiviewAPI.UnsealQ) (pf : ViewProof)
    (v : ViewValue) (h : u pf () = some v) (hv : v.isSome = true) :
    LogMultiviewImplementation.unsealImplZero u pf () = some (v, none) := by
  simp [LogMultiviewImplementation.unsealImplZero, h, hv]

theorem unsealImplZero_inv (u : LogMultiviewAPI.UnsealQ) (pf : ViewProof)
    (h : (LogMultiviewImplementation.unsealImplZero u pf ()).isSome = true) :
    ∃ v : ViewValue, u pf () = some v ∧ v.isSome = true ∧
      LogMultiviewImplementation.unsealImplZero u pf () = some (v, none) := by
  simp only [LogMultiviewImplementation.unsealImplZero] at h ⊢
  cases hu : u pf () with
  | none => simp [hu] at h
  | some v =>
    cases v with
    | none => simp [hu] at h
    | some a => exact ⟨some a, rfl, rfl, by simp⟩

theorem viewContext_base_zero {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : Dafny.IMap.Mem st.extra 0) (h3
      :
      ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ dest c l) (hq : qy = some q)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (hmv : MultiviewContextStep pcall0 codec st tr) :
    AbstractLogView.ValidContextNodesBase (ProofBuilder.nodesOverNat st.nodes 0)
      (LogMultiviewImplementation.unsealImpl q 0 c.unseal_) ∧
    AbstractLogView.ValidContextExtra (Dafny.IMap.get st.extra 0 h2)
      (LogMultiviewImplementation.unsealImpl q 0 c.unseal_) := by
  subst hq
  have hz : LogMultiviewImplementation.unsealImpl q 0 c.unseal_ =
      LogMultiviewImplementation.unsealImplZero c.unseal_ := by
    simp [LogMultiviewImplementation.unsealImpl]
  rw [hz]
  have hqv := h3.2 q rfl
  rw [hb] at hqv
  have hreq : ∀ r, HeldRequestAt (M1 := M1) (M2 := M2) st r →
      LogMultiviewImplementation.unsealImplZero c.unseal_ r.2 () =
        some (r.1, none) := by
    intro r hr
    obtain ⟨e, hs⟩ :=
        heldRequest_unseals pcall0 codec st tr dest c l hb hh hmv r hr
    exact unsealImplZero_of_some _ _ _ e hs
  have hvals : AbstractLogView.ValidContextValues (Dafny.IMap.get st.extra 0 h2)
      (LogMultiviewImplementation.unsealImplZero c.unseal_) := by
    intro p hp
    have e := hreq p (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hp⟩))))
    simp only [AbstractLogView.ValidContextValueAt, e, Option.isSome_some,
      Option.get!_some, and_self]
  refine ⟨?_, ?_, hvals⟩
  ·
    rw [AbstractLogView.validContextNodesBase_iff]
    intro id ⟨hid, hsome⟩ hvp
    have hlen := (nodesOverNat_honest st h1.2.1 0 id).1
    rw [hlen] at hid
    have hs : st.nodes[id]!.isSome = true := by
      rw [← (nodesOverNat_honest st h1.2.1 0 id).2 hid]; exact hsome
    have hm := h1.2.1 id 0 ⟨hid, hs⟩
    rw [region_nodesOverNat_get st.nodes id 0 hs hm, Option.get!_some] at hvp ⊢
    have e := hreq ((st.nodes[id]!.get! 0).get!.vproof.get!.2.1,
      (st.nodes[id]!.get! 0).get!.vproof.get!.1)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨id, hid, hs, hm, hvp, rfl, rfl⟩))))
    simp only at e
    simp only [e, Option.isSome_some, Option.get!_some, and_self]
  ·
    intro hsend
    have hin :=
        (send_in_values_q pcall0 cparams crypto codec st dest _ q hqv 0 h2).2
        hsend
    exact hvals _ hin

theorem decodeEntryProof_bare (pf : ViewProof) (d : ViewProof × ViewProof)
    (hd : LogMultiviewImplementation.decodeEntryProof pf = some d) :
    LogMultiviewImplementation.decodeEntryProof pf =
      some (bareProof pf, d.2) := by
  simp [bareProof, hd]

theorem unseal_nonzero_of_pinned {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (q : Query) (h1 : InvarAt st)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt q)
    (w : View) (u : LogMultiviewAPI.UnsealQ)
    (val : ViewValue) (pf : ViewProof)
    (hp : ProofValuePinnedAt pcall0 codec st.extra (w + 1) val pf)
    (hr : ∀ d, LogMultiviewImplementation.decodeEntryProof pf = some d →
      u d.2 () = some val ∧ val.isSome = true) :
    (LogMultiviewImplementation.unsealImpl q (w + 1) u pf ()).isSome = true ∧
    (LogMultiviewImplementation.unsealImpl q (w + 1) u pf ()).get!.1 = val := by
  have hp' := hp (Nat.succ_pos w)
  simp only [Nat.add_sub_cancel] at hp'
  obtain ⟨hpc, hbare⟩ := hp'
  have hrc := received_check_view_check_q pcall0 cparams crypto codec st id
      evt q w pf h1 hq
  simp only at hrc
  obtain ⟨hiff, hrc⟩ := hrc
  simp only [LogMultiviewImplementation.unsealImpl,
    Nat.succ_ne_zero, ↓reduceIte,
    LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
    LogMultiviewImplementation.unsealImplHelper]
  cases hd : LogMultiviewImplementation.decodeEntryProof pf with
  | some d =>
    have hbp : bareProof pf = d.1 := by simp [bareProof, hd]
    rw [hbp] at hiff
    obtain ⟨hu, hv⟩ := hr d hd
    have hadm : ((q.fn w).checkReceivedNewViewMessage
        (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q
            (w + 1)) d.1 ()).isSome
        = true := by rw [← hiff]; exact hpc
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, hadm, hu,
        hv, Bool.and_self]
    simp
  | none =>
    have hbp : bareProof pf = pf := by simp [bareProof, hd]
    rw [hbp] at hiff hrc
    obtain ⟨hb1, hb2⟩ := hbare hd
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    generalize (q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
        pf () = vres
      at hiff hrc ⊢
    generalize viewProofCheck pcall0 codec st.extra w pf =
        pc at hiff hrc hpc hb1 hb2
    rcases pc with _ | (_ | cert)
    · simp at hpc
    · have hn := (hrc rfl).1 rfl
      have hvn := hb1 rfl
      rcases vres with _ | (_ | x)
      · simp at hiff
      · cases val with
        | none => simp [LogMultiviewImplementation.unsealHelper2]
        | some _ => simp at hvn
      · simp at hn
    · obtain ⟨hvs, _, hv1⟩ := (hrc rfl).2 rfl
      have hq2 := hb2 rfl
      rcases vres with _ | (_ | ⟨v, c⟩)
      · simp at hiff
      · simp at hvs
      · simp only [Option.get!_some] at hv1 hq2
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hv1
        rw [hq2] at hv1
        simp only [LogMultiviewImplementation.unsealHelper2, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, Option.get!_some,
            Option.isSome_some, true_and]
        exact Option.some_inj.mp hv1

theorem viewContext_base_nonzero {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h4 : AllProofsCertified pcall0 codec st)
    (h5 : Dafny.IMap.Mem st.extra view) (h6 : view > 0)
    (h8 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ dest c l) (hq : qy = some q)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (hmv : MultiviewContextStep pcall0 codec st tr) :
    AbstractLogView.ValidContextNodesBase
      (ProofBuilder.nodesOverNat st.nodes view)
      (LogMultiviewImplementation.unsealImpl q view c.unseal_) ∧
    AbstractLogView.ValidContextExtra (Dafny.IMap.get st.extra view h5)
      (LogMultiviewImplementation.unsealImpl q view c.unseal_) := by
  subst hq
  obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 := ⟨view - 1, by unfold View at *; omega⟩
  have hqv := h8.2 q rfl
  rw [hb] at hqv
  have hpin : ∀ (val : ViewValue) (pf : ViewProof),
      ProofValuePinnedAt pcall0 codec st.extra (w + 1) val pf →
      (∀ d, LogMultiviewImplementation.decodeEntryProof pf = some d →
        HeldRequestAt (M1 := M1) (M2 := M2) st (val, d.2)) →
      (LogMultiviewImplementation.unsealImpl q (w + 1) c.unseal_ pf ()).isSome =
        true ∧
      (LogMultiviewImplementation.unsealImpl q (w + 1) c.unseal_ pf ()).get!.1 =
        val := by
    intro val pf hp hr
    exact unseal_nonzero_of_pinned pcall0 cparams crypto codec st dest _ q h1
      hqv w c.unseal_ val pf
      hp (fun d hd => heldRequest_unseals pcall0 codec st tr dest c l hb hh
          hmv _ (hr d hd))
  have hvals :
      AbstractLogView.ValidContextValues (Dafny.IMap.get st.extra (w + 1) h5)
      (LogMultiviewImplementation.unsealImpl q (w + 1) c.unseal_) := by
    intro p hp
    exact hpin p.1 p.2 (h4.2.2 (w + 1) p h5 hp)
      (fun d hd => Or.inr (Or.inr (Or.inl ⟨w + 1, p, Nat.succ_pos w, h5, hp,
        decodeEntryProof_bare p.2 d hd, rfl⟩)))
  refine ⟨?_, ?_, hvals⟩
  ·
    rw [AbstractLogView.validContextNodesBase_iff]
    intro id ⟨hid, hsome⟩ hvp
    have hlen := (nodesOverNat_honest st h1.2.1 (w + 1) id).1
    rw [hlen] at hid
    have hs : st.nodes[id]!.isSome = true := by
      rw [← (nodesOverNat_honest st h1.2.1 (w + 1) id).2 hid]; exact hsome
    have hm := h1.2.1 id (w + 1) ⟨hid, hs⟩
    rw [region_nodesOverNat_get st.nodes id (w + 1) hs hm, Option.get!_some]
        at hvp ⊢
    exact hpin _ _ (h4.1 id (w + 1) ⟨hid, hs, hm, hvp, Nat.succ_pos w⟩)
      (fun d hd => Or.inl ⟨id, w + 1, Nat.succ_pos w, hid, hs, hm, hvp,
        decodeEntryProof_bare _ d hd, rfl⟩)
  ·
    intro ⟨hs1, hs2⟩
    exact hpin _ _ (fun _ => h4.2.1 (w + 1) h5 ⟨hs1, hs2, Nat.succ_pos w⟩)
      (fun d hd => Or.inr (Or.inl ⟨w + 1, Nat.succ_pos w, h5, hs1, hs2,
        decodeEntryProof_bare _ d hd, rfl⟩))

theorem unseal_nonzero_admits_of (q : Query) (w : View)
    (u : LogMultiviewAPI.UnsealQ) (pf : ViewProof)
    (hadm : ((q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
      (bareProof pf) ()).isSome = true)
    (hr : ∀ d, LogMultiviewImplementation.decodeEntryProof pf = some d →
      (u d.2 ()).isSome = true ∧ (u d.2 ()).get!.isSome = true) :
    (LogMultiviewImplementation.unsealImpl q (w + 1) u pf ()).isSome =
      true := by
  simp only [LogMultiviewImplementation.unsealImpl,
    Nat.succ_ne_zero, ↓reduceIte,
    LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
    LogMultiviewImplementation.unsealImplHelper]
  cases hd : LogMultiviewImplementation.decodeEntryProof pf with
  | some d =>
    have hbp : bareProof pf = d.1 := by simp [bareProof, hd]
    rw [hbp] at hadm
    obtain ⟨a, b⟩ := hr d hd
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, hadm, a,
        b, Bool.and_self]
  | none =>
    have hbp : bareProof pf = pf := by simp [bareProof, hd]
    rw [hbp] at hadm
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    generalize (q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
        pf () = vres
      at hadm ⊢
    cases vres with
    | none => simp at hadm
    | some x => simp [LogMultiviewImplementation.unsealHelper2]

theorem view_valid_local_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)
    (h4 : AllProofsCertified pcall0 codec st) (h6 : CertInvar pcall0 codec st)
    (h7 : MultiviewContextStep pcall0 codec st tr)
    (h8 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h9 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    let trk := viewTr pcall0 cparams crypto codec st tr qy view
    let codeck := JoinProgram.codecAt codec view
    ∃ h : Dafny.IMap.Mem st.extra view,
      (match trk.base with
       | .local_ _ ctx _ =>
         let stk := viewSt st view h
         AbstractLogView.ValidContextExtra stk.extra ctx.unseal_ ∧
         AbstractLogView.ValidContextNodes (pcall0 codeck) stk.extra.priv
           stk.nodes ctx.unseal_
           ctx.checkEarlierPrepareCertificate stk.extra.params.view
       | .global _ => True) := by
  intro trk codeck
  refine ⟨h1.1 view, ?_⟩
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h8; exact h8.elim
  rw [hb] at h8
  have hqs : qy.isSome = true := h9.1.mp (by rw [hb]; exact h8)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hqv := h9.2 q rfl
  rw [hb] at hqv
  have hcs' : AbstractLogView.ValidContextNodesBase
        (ProofBuilder.nodesOverNat st.nodes view)
        (LogMultiviewImplementation.unsealImpl q view c.unseal_) ∧
      AbstractLogView.ValidContextExtra
        (Dafny.IMap.get st.extra view (h1.1 view))
        (LogMultiviewImplementation.unsealImpl q view c.unseal_) := by
    rcases Nat.eq_zero_or_pos view with hz | hpos
    · subst hz
      exact viewContext_base_zero pcall0 cparams crypto codec st tr (some q)
        h1 (h1.1 0) h9 dest c l q hb rfl h8 h7
    · exact viewContext_base_nonzero pcall0 cparams crypto codec st tr
        (some q) view h1 h4 (h1.1 view) hpos h9 dest c l q hb rfl h8 h7
  show (match (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
    | .local_ _ ctx _ =>
      let stk := viewSt st view (h1.1 view)
      AbstractLogView.ValidContextExtra stk.extra ctx.unseal_ ∧
      AbstractLogView.ValidContextNodes (pcall0 codeck) stk.extra.priv
        stk.nodes ctx.unseal_
        ctx.checkEarlierPrepareCertificate stk.extra.params.view
    | .global _ => True)
  rcases hk : (viewTr pcall0 cparams crypto codec st tr (some q) view).base with
    g | ⟨d', c', l'⟩
  · trivial
  obtain ⟨hbase, hext⟩ := hcs'
  obtain ⟨_, hc⟩ := viewTr_ctx pcall0 cparams crypto codec st tr q view dest c l
      hb h8 d' c' l' hk
  subst hc
  have hpv : (Dafny.IMap.get st.extra view (h1.1 view)).params.view = view :=
      h1.2.2.1 view _
  have hx :=
      (multiviewContextStep_local pcall0 codec st tr dest c l hb h8 h7).2.1
  simp only [viewSt, viewCtx, hpv]
  refine ⟨hext, ?_⟩
  rw [AbstractLogView.validContextNodes_iff]
  intro id ⟨hid, hsome⟩
  have hlen := (nodesOverNat_honest st h1.2.1 view id).1
  rw [hlen] at hid
  have hs : st.nodes[id]!.isSome = true := by
    rw [← (nodesOverNat_honest st h1.2.1 view id).2 hid]; exact hsome
  have hm := h1.2.1 id view ⟨hid, hs⟩
  have hget := region_nodesOverNat_get st.nodes id view hs hm
  refine ⟨?_, ?_, ?_⟩
  ·
    intro hvp
    have := (AbstractLogView.validContextNodesBase_iff _ _).1 hbase id
      ⟨by rw [hlen]; exact hid, hsome⟩ hvp
    exact this
  ·
    rw [hget, Option.get!_some]
    intro hvc
    have hck := h6.2.1 id view ⟨hid, hs, hm, hvc⟩
    simp only at hck
    rcases Nat.eq_zero_or_pos view with hz | hpos
    · subst hz
      have hp := hx.2 _ (Or.inl ⟨id, hid, hs, hm, hvc, rfl⟩)
      obtain ⟨a, b⟩ := hp
      obtain ⟨v, ev⟩ := Option.isSome_iff_exists.mp a
      rw [ev, Option.get!_some] at b
      simp only [LogMultiviewImplementation.unsealImpl, ↓reduceIte,
        unsealImplZero_of_some c.unseal_ _ v ev b, Option.isSome_some]
    · obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
        ⟨view - 1, by unfold View at *; omega⟩
      have hpc := (hck.2 hpos).1
      simp only [Nat.add_sub_cancel] at hpc
      have hrc :=
        (received_check_view_check_q pcall0 cparams crypto codec st dest _ q w
        (st.nodes[id]!.get! (w + 1)).get!.vcproof.get!.1 h1 hqv).1
      apply unseal_nonzero_admits_of q w c.unseal_ _ (by rw [← hrc]; exact hpc)
      intro d hd
      exact hx.2 _ (Or.inr ⟨id, w + 1, hpos, hid, hs, hm, hvc,
        decodeEntryProof_bare _ d hd⟩)
  ·
    rw [hget, Option.get!_some]
    intro hvc
    have hacc := h6.2.2 id view ⟨hid, hs, hm, hvc⟩ (h1.1 view)
    simp only [AbstractLogView.checkCertificate]
    split
    next he =>
      simp only [he, ↓reduceIte] at hacc
      exact hacc
    next he =>
      simp only [he, ↓reduceIte] at hacc
      rw [earlier_check_proxy_at_q pcall0 cparams crypto codec st dest
          _ q view h1 hqv]
      exact hacc.2

theorem dormantView_no_votes {P : Type} (st : State P) (view : View)
    (h1 : InvarAt st) (h2 : TimingInvar st) (h3 : DormantView st.nodes view) :
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      Dafny.IMap.Mem st.nodes[id]!.get! view ∧
      ¬ (st.nodes[id]!.get! view).get!.vcsent = true ∧
      (st.nodes[id]!.get! view).get!.vcproof.isNone = true ∧
      (st.nodes[id]!.get! view).get!.vccert.isNone = true) ∧
    ¬ AbstractLogView.ExistsViewChangeSent
      (ProofBuilder.nodesOverNat st.nodes view) := by
  have hnode : ∀ id : NodeID, id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → Dafny.IMap.Mem st.nodes[id]!.get! view ∧
      ¬ (st.nodes[id]!.get! view).get!.vcsent = true ∧
      (st.nodes[id]!.get! view).get!.vcproof.isNone = true ∧
      (st.nodes[id]!.get! view).get!.vccert.isNone = true := by
    intro id hid
    have hm := h1.2.1 id view hid
    have hp := h3 view (le_refl _) id ⟨hid.1, hid.2, hm⟩
    have hs : ¬ (st.nodes[id]!.get! view).get!.vcsent = true := by
      intro hs
      have := h2.2.1 id view ⟨hid.1, hid.2, hm, hs⟩
      rw [Option.isNone_iff_eq_none] at hp; rw [hp] at this; simp at this
    refine ⟨hm, hs, hp, ?_⟩
    by_contra hc
    have hc' : (st.nodes[id]!.get! view).get!.vccert.isSome = true := by
      rw [Option.isNone_iff_eq_none] at hc
      exact Option.isSome_iff_ne_none.mpr hc
    exact hs (h2.2.2.1 id view ⟨hid.1, hid.2, hm, hc'⟩)
  refine ⟨hnode, fun hex => ?_⟩
  obtain ⟨k, hk, hks, _, hkv⟩ := exists_voteAt st view hex
  exact (hnode k ⟨hk, hks⟩).2.1 hkv

theorem dormantView_monotone {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    DormantView st'.nodes view → DormantView st.nodes view := by
  intro st' hd v hv id ⟨hid, hs, hm⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  by_contra hc
  have hc' : (st.nodes[id]!.get! v).get!.vcproof.isSome = true := by
    rw [Option.isNone_iff_eq_none] at hc
    exact Option.isSome_iff_ne_none.mpr hc
  have e := (node_view_step_facts pcall0 cparams crypto codec st tr qy id v h1
      ⟨hid, hs⟩).2.1 hc'
  have hs' : st'.nodes[id]!.isSome = true := by rw [hsome id hid]; exact hs
  have hl' : id < st'.nodes.length := by rw [hlen]; exact hid
  have := hd v hv id ⟨hl', hs', hI'.2.1 id v ⟨hl', hs'⟩⟩
  rw [e, Option.isNone_iff_eq_none] at this
  rw [this] at hc'; simp at hc'

theorem pickFirstDormantView_spec (nodes : List (Option Node)) (view : View)
    (bound : View) (h1 : DormantView nodes bound) (h2 : view ≤ bound) :
    let res := pickFirstDormantView nodes view bound
    view ≤ res ∧ res ≤ bound ∧
    DormantView nodes res ∧
    (∀ u : View, view ≤ u ∧ u < res → ¬ DormantView nodes u) := by
  intro res
  induction hk : bound - view generalizing view with
  | zero =>
    have hvb : view = bound := Nat.le_antisymm h2 (Nat.le_of_sub_eq_zero hk)
    have hr : res = view := by
      simp only [res]; rw [pickFirstDormantView]; simp [hvb]
    rw [hr]
    exact
        ⟨le_refl _, h2, hvb ▸ h1, fun u hu => absurd hu.2 (Nat.not_lt.mpr hu.1)⟩
  | succ k ih =>
    have hlt : view < bound :=
        Nat.lt_of_sub_pos (by rw [hk]; exact Nat.succ_pos k)
    have hnb : ¬ view ≥ bound := Nat.not_le.mpr hlt
    by_cases hd : DormantView nodes view
    · have hr : res = view := by
        simp only [res]; rw [pickFirstDormantView]; simp [hnb, hd]
      rw [hr]
      exact ⟨le_refl _, h2, hd, fun u hu => absurd hu.2 (Nat.not_lt.mpr hu.1)⟩
    · have hr : res = pickFirstDormantView nodes (view + 1) bound := by
        simp only [res]; rw [pickFirstDormantView]; simp [hnb, hd]
      obtain ⟨a, b, c, d⟩ := ih (view + 1) hlt (by unfold View at *; omega)
      rw [hr]
      refine ⟨Nat.le_trans (Nat.le_succ _) a, b, c, fun u ⟨hu1, hu2⟩ => ?_⟩
      rcases Nat.eq_or_lt_of_le hu1 with e | e
      · rw [← e]; exact hd
      · exact d u ⟨e, hu2⟩

theorem firstDormantView_spec {P : Type} (st : State P)
    (h1 : ExistsDormantView st.nodes) :
    let d := firstDormantView st
    DormantView st.nodes d ∧
    (∀ u : View, u < d → ¬ DormantView st.nodes u) := by
  intro d
  have hb : DormantView st.nodes (anyDormantView st.nodes) := by
    simp only [anyDormantView, h1, dite_true]
    exact Classical.choose_spec h1
  obtain ⟨_, _, hdd, hleast⟩ :=
    pickFirstDormantView_spec st.nodes 0 (anyDormantView st.nodes) hb
    (Nat.zero_le _)
  exact ⟨hdd, fun u hu => hleast u ⟨Nat.zero_le _, hu⟩⟩

theorem firstDormantView_unique {P : Type} (st : State P) (d : View)
    (h1 : ExistsDormantView st.nodes) (h2 : DormantView st.nodes d)
    (h3 : ∀ u : View, u < d → ¬ DormantView st.nodes u) :
    firstDormantView st = d := by
  obtain ⟨hf, hfl⟩ := firstDormantView_spec st h1
  rcases Nat.lt_trichotomy (firstDormantView st) d with e | e | e
  · exact absurd hf (h3 _ e)
  · exact e
  · exact absurd h2 (hfl _ e)

theorem majority_has_vote {P : Type} (st : State P) (view : View)
    (h : AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.nodesOverNat st.nodes view)) :
    AbstractLogView.ExistsViewChangeSent
      (ProofBuilder.nodesOverNat st.nodes view) := by
  unfold AbstractLogView.MajorityViewChangeSent Quorum.majority at h
  unfold AbstractLogView.ExistsViewChangeSent
  simp only [decide_eq_true_eq] at h
  omega

theorem node_step_cases {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let node := (st.nodes[id]!.get! view).get!
    let node' :=
      ((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
        view).get!
    node' = node ∨
    ((match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => id = dest | .global _ => False) ∧
     node' =
       AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec view))
       crypto (JoinProgram.codecAt codec view) (viewSt st view (h1.1 view))
         (viewTr pcall0 cparams crypto codec st tr qy view) id node ∧
     id < (viewSt st view (h1.1 view)).nodes.length ∧
     (viewSt st view (h1.1 view)).nodes[id]! = some node) := by
  intro node node'
  obtain ⟨h, _, _, hm, _, hne, heq⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
  by_cases hk :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  · right
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hid.2
    have hnv : Dafny.IMap.Mem n view := by rw [hn] at hm; exact hm
    refine ⟨?_, heq hk, by simp [viewSt, ProofBuilder.nodesOverNat, hid.1], ?_⟩
    · revert hk; rcases
          (viewTr pcall0 cparams crypto codec st tr qy view).base with
        g | ⟨d', _, _⟩
      · intro hk; exact hk.elim
      · intro hk; exact hk.symm
    · simp only [viewSt, node]
      rw [nodesOverNat_bang, hn]
      simp only [hnv, dite_true, Option.get!_some]
      rw [Dafny.IMap.get_eq n view hnv]; rfl
  · exact .inl (hne hk)

theorem timing_node_step_facts_aux {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    ∃ h : Dafny.IMap.Mem st.extra view, Dafny.IMap.Mem st.nodes[id]!.get! view ∧
        Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
      let node := (st.nodes[id]!.get! view).get!
      let node' := (st'.nodes[id]!.get! view).get!
      (node.vcproof.isSome = true → node'.vcproof = node.vcproof ∧
        node'.start = node.start) ∧
      (node.vcsent = true → node'.vcsent = true) ∧
      (node'.vcsent = true ∧ ¬ node.vcsent = true →
        (match tr.base with | .local_ dest _ _ => id =
                             dest | .global _ => False) ∧
        ((node.vcproof.isSome = true ∧ node.start + viewDuration st
         view h < st.time) ∨ AbstractLogView.ExistsViewChangeSent
           (ProofBuilder.nodesOverNat st.nodes view))) ∧
      node'.time ≥ node.time ∧
      (node.vcproof.isNone = true ∧ node'.vcproof.isSome = true →
        node'.start = node'.time) := by
  intro st'
  obtain ⟨h, hl', hs', hm, hm', _, _⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 h3
  refine ⟨hl', hs', h1.1 view, hm, hm', ?_⟩
  simp only
  rcases node_step_cases pcall0 cparams crypto codec st tr qy id view h1
      h3 with e | ⟨hk, e, hlen, hstk⟩
  · rw [e]
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun x => x, fun ⟨a, b⟩ => absurd a b,
        le_refl _, fun ⟨a, b⟩ => ?_⟩
    rw [Option.isNone_iff_eq_none] at a; rw [a] at b; simp at b
  · obtain ⟨hT, _, hP, _, hF5, hS, _, _, _, _, _⟩ :=
      view_node_local_facts pcall0 crypto
      (JoinProgram.codecAt codec view) (viewSt st view (h1.1 view))
      (viewTr pcall0 cparams crypto codec st tr qy view) id _ hk ⟨hlen, hstk⟩
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    ·
      have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy view).1
      rw [hb] at hg; rw [hg] at hk; exact hk.elim
    · have hst := timing_node_step_local pcall0 cparams crypto codec st tr qy h1
        h2 dest c l hb id view h3
      unfold TimingNodeStepAt at hst
      obtain ⟨_, _, _, _, _, hf⟩ := hst
      rw [e] at hf ⊢
      exact ⟨hP, hS, fun hh => hf hh, hT, hF5⟩

theorem next_firstDormantView {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : TimingInvar st) (h3 : ExistsDormantView st.nodes)
    (h4 : ChangeInvar (stepState pcall0 cparams crypto codec st tr qy)) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let d := firstDormantView st
    ExistsDormantView st'.nodes ∧
    DormantView st'.nodes (d + 1) ∧
    (firstDormantView st' = d ∨ firstDormantView st' = d + 1) ∧
    (firstDormantView st' = d + 1 ↔ ¬ DormantView st'.nodes d) := by
  intro st' d
  obtain ⟨hdd, hleast⟩ := firstDormantView_spec st h3
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  have hon : ∀ id, id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true →
      id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    rintro id ⟨a, b⟩
    rw [hlen] at a
    exact ⟨a, by rw [← hsome id a]; exact b⟩
  have hnone : ∀ id w, id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → w ≥ d →
      (st.nodes[id]!.get! w).get!.vcproof.isNone = true :=
    fun id w hid hw => hdd w hw id ⟨hid.1, hid.2, h1.2.1 id w hid⟩
  have hnovote : ∀ id w, id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → w ≥ d →
      ¬ (st.nodes[id]!.get! w).get!.vcsent = true := by
    intro id w hid hw hv
    have := h2.2.1 id w ⟨hid.1, hid.2, h1.2.1 id w hid, hv⟩
    have hn := hnone id w hid hw
    rw [Option.isNone_iff_eq_none] at hn; rw [hn] at this; simp at this
  have hstart : ∀ id u, id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true →
      u ≥ d + 1 → (st'.nodes[id]!.get! u).get!.vcproof.isNone = true := by
    intro id u hid' hu
    by_contra hc
    have hc' : (st'.nodes[id]!.get! u).get!.vcproof.isSome = true := by
      rw [Option.isNone_iff_eq_none] at hc
      exact Option.isSome_iff_ne_none.mpr hc
    obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, (Nat.sub_add_cancel
      (Nat.le_trans (Nat.le_add_left 1 d) hu)).symm⟩
    have hw : w ≥ d := Nat.le_of_succ_le_succ hu
    have hmaj := h4.2 id w ⟨hid'.1, hid'.2, hI'.2.1 id (w + 1) hid', hc'⟩
    obtain ⟨j, hj, hjs, _, hjv⟩ :=
        exists_voteAt st' w (majority_has_vote st' w hmaj)
    have hjd := hon j ⟨hj, hjs⟩
    obtain ⟨_, _, _, _, _, _, _, hfresh, _, _⟩ :=
      timing_node_step_facts_aux pcall0 cparams crypto codec st tr
        qy j w h1 h2 hjd
    rcases (hfresh ⟨hjv, hnovote j w hjd hw⟩).2 with ⟨hp, _⟩ | hex
    · have hn := hnone j w hjd hw
      rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hp; simp at hp
    · obtain ⟨k, hk, hks, _, hkv⟩ := exists_voteAt st w hex
      exact hnovote k w ⟨hk, hks⟩ hw hkv
  have hd1 : DormantView st'.nodes (d + 1) :=
      fun u hu id ⟨hid, hs, _⟩ => hstart id u ⟨hid, hs⟩ hu
  have hex' : ExistsDormantView st'.nodes := ⟨d + 1, hd1⟩
  have hbelow : ∀ u, u < d → ¬ DormantView st'.nodes u := fun u hu hdu =>
    hleast u hu
        (dormantView_monotone pcall0 cparams crypto codec st tr qy u h1 hdu)
  refine ⟨hex', hd1, ?_, ?_⟩
  · by_cases hD : DormantView st'.nodes d
    · exact .inl (firstDormantView_unique st' d hex' hD hbelow)
    · refine .inr (firstDormantView_unique st' (d + 1) hex' hd1 fun u hu => ?_)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with e | e
      · exact hbelow u e
      · rw [e]; exact hD
  · constructor
    · intro e hD
      have := firstDormantView_unique st' d hex' hD hbelow
      rw [this] at e; exact Nat.succ_ne_self d e.symm
    · intro hD
      refine firstDormantView_unique st' (d + 1) hex' hd1 fun u hu => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with e | e
      · exact hbelow u e
      · rw [e]; exact hD

theorem timing_node_step_facts {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    ∃ h : Dafny.IMap.Mem st.extra view, Dafny.IMap.Mem st.nodes[id]!.get! view ∧
        Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
      let node := (st.nodes[id]!.get! view).get!
      let node' := (st'.nodes[id]!.get! view).get!
      (node.vcproof.isSome = true → node'.vcproof = node.vcproof ∧
        node'.start = node.start) ∧
      (node.vcsent = true → node'.vcsent = true) ∧
      (node'.vcsent = true ∧ ¬ node.vcsent = true →
        (match tr.base with | .local_ dest _ _ => id =
                             dest | .global _ => False) ∧
        ((node.vcproof.isSome = true ∧ node.start + viewDuration st
         view h < st.time) ∨ AbstractLogView.ExistsViewChangeSent
           (ProofBuilder.nodesOverNat st.nodes view))) ∧
      node'.time ≥ node.time ∧
      (node.vcproof.isNone = true ∧ node'.vcproof.isSome = true →
        node'.start = node'.time) :=
  timing_node_step_facts_aux pcall0 cparams crypto codec st tr qy
    id view h1 h2 h3

theorem timersSafe_no_votes {P : Type} (st : State P) (view : View)
    (h1 : InvarAt st) (h2 : TimingInvar st) (h3 : Dafny.IMap.Mem st.extra view)
    (h4 : TimersSafe st view h3) :
    ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      Dafny.IMap.Mem st.nodes[id]!.get! view ∧
        ¬ (st.nodes[id]!.get! view).get!.vcsent = true := by
  intro id hid
  have hm := h1.2.1 id view hid
  refine ⟨hm, fun hs => ?_⟩
  obtain ⟨j, hj, hjs, hjm, hjp, hjt⟩ :=
      h2.2.2.2.1 id view h3 ⟨hid.1, hid.2, hm, hs⟩
  have := h4 j ⟨hj, hjs, hjm⟩
  rw [iteT hjp] at this
  exact absurd hjt (Nat.not_lt.mpr this)

theorem pending_timersSafe {P : Type} (st : State P) (cview : View)
    (h1 : InvarAt st) (h2 : TimingInvar st) (h3 : Pending st cview) :
    (∃ h : Dafny.IMap.Mem st.extra cview, TimersSafe st cview h) ∧
    AbstractLogView.NodesSynchronized st.time st.delay
      (ProofBuilder.nodesOverNat st.nodes cview) := by
  obtain ⟨_, hc, hp, _, _, _, _, _, _, _, hvd, hdel, hsb⟩ := h3
  have hdl := (h2.2.2.2.2 (cview - 1) hp hvd).1
  unfold AbstractLogView.DelayOk AbstractLogView.delayLowerBound
    AbstractLogView.synchronizationTolerance at hdel
  refine ⟨⟨hc, fun id ⟨hid, hs, hm⟩ => ?_⟩,
    fun id => (AbstractLogView.nodeSynchronizedAt_iff _ _ _ _).2
      fun ⟨hid, hs⟩ => ?_⟩
  · have hb := hsb id ⟨hid, hs, hm⟩
    unfold startSlack at hb
    split_ifs at hb ⊢ <;> (unfold Time at *; omega)
  · have hid' :
        id < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hid
    have hs' : st.nodes[id]!.isSome = true := by
      rw [← (nodesOverNat_honest st h1.2.1 cview id).2 hid']; exact hs
    have hm := h1.2.1 id cview ⟨hid', hs'⟩
    have hb := hsb id ⟨hid', hs', hm⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs'
    have hnv : Dafny.IMap.Mem n cview := by rw [hn] at hm; exact hm
    have hk : (ProofBuilder.nodesOverNat st.nodes cview)[id]! =
        some ((st.nodes[id]!.get! cview).get!) := by
      rw [nodesOverNat_bang, hn]
      simp only [hnv, dite_true, Option.get!_some]
      rw [Dafny.IMap.get_eq n cview hnv]; rfl
    rw [hk, Option.get!_some]
    unfold startSlack at hb
    unfold AbstractLogView.synchronizationTolerance
    split_ifs at hb ⊢ <;> (unfold Time at *; omega)

theorem timersSafe_local_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : Dafny.IMap.Mem st.extra view)
    (h5 : TimersSafe st view h4) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∃ h' : Dafny.IMap.Mem st'.extra view, TimersSafe st' view h' := by
  intro st'
  have h' :=
      (stepState_extra_mem pcall0 cparams crypto codec st tr qy view).2 h4
  refine ⟨h', fun id ⟨hl', hs', hm'⟩ => ?_⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    rw [hlen] at hl'; exact ⟨hl', by rw [← hsome id hl']; exact hs'⟩
  have htime : st'.time = st.time := by
    rcases stepState_time pcall0 cparams crypto codec st tr
        qy with e | ⟨e, _, _⟩
    · exact e
    · rw [e] at h3; exact h3.elim
  have hdur := viewDuration_step pcall0 cparams crypto codec st tr qy view h4 h'
  obtain ⟨_, _, _, _, _, hP, _, _, hT, hF⟩ :=
    timing_node_step_facts pcall0 cparams crypto codec st tr qy
      id view h1 h2 hid
  have hold := h5 id ⟨hid.1, hid.2, h1.2.1 id view hid⟩
  show if _ then _ else _
  rw [htime, hdur]
  by_cases hp : ((st.nodes[id]!.get! view).get!).vcproof.isSome = true
  · obtain ⟨e1, e2⟩ := hP hp
    rw [iteT hp] at hold
    rw [iteT (by rw [e1]; exact hp), e2]
    exact hold
  · rw [iteF hp] at hold
    by_cases hp' : ((st'.nodes[id]!.get! view).get!).vcproof.isSome = true
    · rw [iteT hp', hF ⟨by simpa using hp, hp'⟩]
      exact Nat.le_trans hold (Nat.add_le_add_right hT _)
    · rw [iteF hp']
      exact Nat.le_trans hold (Nat.add_le_add_right hT _)

theorem timersSafe_no_fresh_votes {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : Dafny.IMap.Mem st.extra view) (h4 : TimersSafe st view h3) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∀ id : NodeID, id < st'.nodes.length ∧
      st'.nodes[id]!.isSome = true → Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
      ¬ (st'.nodes[id]!.get! view).get!.vcsent = true := by
  intro st' id ⟨hl', hs'⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    rw [hlen] at hl'; exact ⟨hl', by rw [← hsome id hl']; exact hs'⟩
  obtain ⟨_, _, _, _, hm', _, _, hfresh, _, _⟩ :=
    timing_node_step_facts pcall0 cparams crypto codec st tr qy
      id view h1 h2 hid
  have hnv := timersSafe_no_votes st view h1 h2 h3 h4
  refine ⟨hm', fun hs => ?_⟩
  rcases (hfresh ⟨hs, (hnv id hid).2⟩).2 with ⟨hp, ht⟩ | hex
  · have := h4 id ⟨hid.1, hid.2, h1.2.1 id view hid⟩
    rw [iteT hp] at this
    exact absurd ht (Nat.not_lt.mpr this)
  · obtain ⟨k, hk, hks, _, hkv⟩ := exists_voteAt st view hex
    exact (hnv k ⟨hk, hks⟩).2 hkv

theorem timersSafe_dormant_stable {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : ExistsDormantView st.nodes)
    (h4 : ChangeInvar (stepState pcall0 cparams crypto codec st tr qy))
    (h5 : Dafny.IMap.Mem st.extra cview) (h6 : TimersSafe st cview h5)
    (h7 : firstDormantView st = cview + 1) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ExistsDormantView st'.nodes ∧
    firstDormantView st' = cview + 1 ∧
    DormantView st'.nodes (cview + 1) := by
  intro st'
  obtain ⟨hex', hd1, _, hiff⟩ :=
    next_firstDormantView pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  rw [h7] at hd1 hiff
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  have hnv := timersSafe_no_fresh_votes pcall0 cparams crypto codec st tr qy
      cview h1 h2 h5 h6
  have hD : DormantView st'.nodes (cview + 1) := by
    intro u hu id ⟨hid, hs, hm⟩
    rcases Nat.lt_or_eq_of_le hu with e | e
    · exact hd1 u e id ⟨hid, hs, hm⟩
    · subst e
      by_contra hc
      have hc' :
          (st'.nodes[id]!.get! (cview + 1)).get!.vcproof.isSome = true := by
        rw [Option.isNone_iff_eq_none] at hc
        exact Option.isSome_iff_ne_none.mpr hc
      have hmaj := h4.2 id cview ⟨hid, hs, hm, hc'⟩
      obtain ⟨j, hj, hjs, _, hjv⟩ :=
          exists_voteAt st' cview (majority_has_vote st' cview hmaj)
      exact (hnv j ⟨hj, hjs⟩).2 hjv
  refine ⟨hex', ?_, hD⟩
  rcases (next_firstDormantView pcall0 cparams crypto codec st tr qy h1 h2 h3
      h4).2.2.1 with e | e
  · rw [h7] at e; exact e
  · rw [h7] at e
    exact absurd hD (hiff.1 e)

theorem interruptImpl_sendOf_request {M1 M2 : Type} (codec : Codec.Bytes
        (View × LogMultiviewImplementation.Message2 M1 M2))
    (q : Query) (w : View) (ctx : LogMultiviewAPI.Context)
    (hr : (ctx.request ()).isSome = true)
    (h : match LogMultiviewImplementation.interruptImpl codec q
        (w + 1) ctx () with
      | .send _ _ _ _ => True | .wake _ _ _ => True | .noop => False) :
    ∃ val pay ocert, LogMultiviewImplementation.interruptImpl codec q
      (w + 1) ctx () = .send ((q.fn (w + 1)).nextUnused ()) val pay ocert := by
  revert h
  unfold LogMultiviewImplementation.interruptImpl
  have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
  simp only [hne, ↓reduceIte, hr]
  split_ifs
  · intro h; exact h.elim
  · intro _; exact ⟨_, _, _, rfl⟩
  · intro _; exact ⟨_, _, _, rfl⟩

theorem leader_receive_proposes {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st) (h2 : AllCertsPinned st) (h3 : cview ≥ 1)
    (h4 : Dafny.IMap.Mem st.extra cview)
    (h5 : let leader := viewLeader st cview h4
          let pview : View := cview - 1
          leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true ∧
          Dafny.IMap.Mem st.nodes[leader]!.get! pview ∧
          (Dafny.IMap.get st.extra cview h4).send.isNone = true ∧
          ¬ (st.nodes[leader]!.get! pview).get!.nvrecv = true)
    (h6 : let st' := stepState pcall0 cparams crypto codec st tr qy
          let leader := viewLeader st cview h4
          let pview : View := cview - 1
          leader < st'.nodes.length ∧ st'.nodes[leader]!.isSome = true ∧
          Dafny.IMap.Mem st'.nodes[leader]!.get! pview ∧
          (st'.nodes[leader]!.get! pview).get!.nvrecv = true)
    (h7 : match tr.base with
          | .local_ dest ctx _ =>
            dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
                (ctx.request ()).isSome = true
          | .global _ => True)
    (h8 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∃ h' : Dafny.IMap.Mem st'.extra cview,
        (Dafny.IMap.get st'.extra cview h').send.isSome = true := by
  intro st'
  simp only at h5 h6
  obtain ⟨hl, hls, _, hsend, hnv⟩ := h5
  obtain ⟨_, _, _, hnv'⟩ := h6
  obtain ⟨w, rfl⟩ : ∃ w, cview = w + 1 :=
      ⟨cview - 1, (Nat.sub_add_cancel h3).symm⟩
  simp only [Nat.add_sub_cancel] at hnv hnv'
  obtain ⟨ctxw, created, src, msg, presigs, htw, hnvr⟩ :=
    node_view_nvrecv pcall0 cparams crypto codec st tr qy
      (viewLeader st (w + 1) h4) w h1 ⟨hl, hls⟩ hnv hnv'
  have hsh := (viewTr_shape pcall0 cparams crypto codec st tr qy w).2.1
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy w).1
    rw [hb] at hg; rw [hg] at htw; cases htw
  · rw [hb, htw] at hsh
    have hdl : dest = viewLeader st (w + 1) h4 := hsh.symm
    have hdh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
        hdl ▸ ⟨hl, hls⟩
    have hq : qy.isSome = true := (h8.1).1 (by rw [hb]; exact hdh)
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    have hreq : (c.request ()).isSome = true := by
      have := h7; rw [hb] at this; exact this hdh
    obtain ⟨cr', src', msg', ps', ov, hl', hov, hw, htw'⟩ :=
      viewTr_message pcall0 cparams crypto codec st tr q w dest c l hb hdh
        (by rw [htw]; trivial)
    have h5' :
        match (viewTr pcall0 cparams crypto codec st tr (some q) w).base with
        | .local_ _ _ (.message _ _ _ _) =>
           True | _ => False := by rw [htw]; trivial
    obtain ⟨_, hwk⟩ :=
      new_view_receive_wakes_next pcall0 cparams crypto codec st
      tr (some q) w h1 (by rw [hb]; exact hdh) rfl h8 h5'
    have hwk' := hwk q rfl
    rw [hb] at hwk'
    simp only at hwk'
    rw [htw] at hwk' hnvr
    rw [← hdl] at hnvr
    have hctrl := hwk' hnvr
    obtain ⟨val, pay, ocert, hsendc⟩ :=
        interruptImpl_sendOf_request codec q w c hreq hctrl
    subst hl'
    have hsh1 :=
        (viewTr_shape pcall0 cparams crypto codec st tr (some q) (w + 1)).2.2
    rw [hb] at hsh1
    have ht1 := (hsh1 hdh q rfl).2.1 ov hov (by rw [hw])
    have hstkl : (viewSt st (w + 1) h4).nodes.length = st.nodes.length := by
      simp [viewSt, ProofBuilder.nodesOverNat]
    have hstks : (viewSt st (w + 1) h4).nodes[dest]!.isSome = true := by
      simp only [viewSt]; rw
          [(nodesOverNat_honest st h1.2.1 (w + 1) dest).2 hdh.1]; exact hdh.2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hdh.2
    have hm1 := h1.2.1 dest (w + 1) hdh
    have hnv1 : Dafny.IMap.Mem n (w + 1) := by rw [hn] at hm1; exact hm1
    have hstkn : (viewSt st (w + 1) h4).nodes[dest]!.get! =
        (st.nodes[dest]!.get! (w + 1)).get! := by
      simp only [viewSt]
      rw [nodesOverNat_bang, hn]
      simp only [hnv1, dite_true, Option.get!_some]
      rw [Dafny.IMap.get_eq n (w + 1) hnv1]; rfl
    have hcc : (st.nodes[dest]!.get! (w + 1)).get!.ccert.isNone = true := by
      by_contra hc
      have hc' : (st.nodes[dest]!.get! (w + 1)).get!.ccert.isSome = true := by
        rw [Option.isNone_iff_eq_none] at hc
        exact Option.isSome_iff_ne_none.mpr hc
      have := (h2 dest (w + 1) h4 ⟨hdh.1, hdh.2, hm1, hc'⟩).1
      rw [Option.isNone_iff_eq_none] at hsend; rw [hsend] at this; simp at this
    have hqv := h8.2 q rfl
    rw [hb] at hqv
    have hqw := queryValid_at_view pcall0 cparams crypto codec st dest _
        q hqv (w + 1) h4
    have hnext := hqw.2.2.2.2.2.2.2.2.2.2.1 _ (honestNode_iff_get!.2
      ⟨by rw [hstkl]; exact hdh.1, hstks, rfl⟩) (by rw [hstkn]; exact hcc)
    have hint : (viewCtx codec q c (w + 1)).interrupt () =
        LogMultiviewImplementation.interruptImpl codec q (w + 1) c () := rfl
    have hhon : AbstractLogView.HonestSendTransitionOk (viewSt st (w + 1) h4)
        (viewTr pcall0 cparams crypto codec st tr (some q) (w + 1)) := by
      rw [AbstractLogView.honestSendTransitionOk_old]
      rw [ht1]
      simp only [hint, hsendc]
      refine
          ⟨trivial, by rw [hstkl]; exact hdh.1, hstks, ?_, ?_,
                        hsend, trivial, ?_⟩
      · rw [hdl, hstkl]; rfl
      · exact (leaderOk_projection st h1.2.1 (w + 1) h4 _ rfl rfl).2 ⟨hl, hls⟩
      · exact hnext
    obtain ⟨h0, h0', _, _, hloc⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr (some q) (w + 1) h1
    have e := hloc ⟨by rw [hb]; trivial, by rw [ht1]; simp⟩
    refine ⟨h0', ?_⟩
    rw [e]
    rw [AbstractLogView.nextBase_old]
    rw [ht1]
    have hg : ¬ ¬ (dest < (viewSt st (w + 1) h0).nodes.length ∧
        (viewSt st (w + 1) h0).nodes[dest]!.isSome = true) :=
      fun hn' => hn' ⟨by rw [hstkl]; exact hdh.1, hstks⟩
    simp only [hg, ↓reduceIte]
    rw [(nextExtra_send _ _ _ _ _).1]
    unfold AbstractLogView.nextSend
    have hns : ¬ (viewSt st (w + 1) h0).extra.send.isSome = true := by
      simp only [viewSt]; rw [Option.isNone_iff_eq_none] at hsend; simp [hsend]
    simp only [hns, Bool.false_eq_true, ↓reduceIte, hhon]
    rw [ht1]
    simp only [hint, hsendc]
    rfl

end LogMultiviewRestriction
