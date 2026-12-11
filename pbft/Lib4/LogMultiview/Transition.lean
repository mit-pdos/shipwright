import Lib4.LogMultiview.Countdown

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

theorem viewTr_of_local {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View)
    (hb : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (g : EnumeratedNetwork.GlobalTransition)
    (hg : (viewTr pcall0 cparams crypto codec st tr qy view).base = .global g) :
    g = .noop := by
  have key : ∀ (d : Nat) (c : JoinProgram.MapContext View LogViewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce) (g : EnumeratedNetwork.GlobalTransition),
      JoinNetwork.baseTransitionAt codec (.local_ d c l) view = .global g →
        g = .noop := by
    intro d c l g h
    cases l with
    | timeout time => simp [JoinNetwork.baseTransitionAt] at h
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split_ifs at h <;> (injection h with h; exact h.symm)
    | message created src msg presigs =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split at h
      · split_ifs at h <;> (injection h with h; exact h.symm)
      · split_ifs at h <;> (injection h with h; exact h.symm)
  have htrk : (viewTr pcall0 cparams crypto codec st tr qy view).base =
      JoinNetwork.baseTransitionAt codec
        (ProofBuilder.wrapTransition crypto codec
        ({ iter := [], kctx := ProofBuilder.overNatContext0
            (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
            Nonce) } : Context) st
        (ProofBuilder.restrictTransition LogMultiviewImplementation.context
          crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
            tr.base)) view := rfl
  rw [htrk] at hg
  revert hb hg
  rcases hb : tr.base with g' | ⟨dest, c, l⟩
  · exact False.elim
  intro _
  obtain ⟨d', c', l', hw⟩ : ∃ d' c' l', ProofBuilder.wrapTransition crypto codec
        ({ iter := [], kctx := ProofBuilder.overNatContext0
            (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
            Nonce) } : Context) st
        (ProofBuilder.restrictTransition LogMultiviewImplementation.context
          crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
            (.local_ dest c l)) =
        .local_ d' c' l' := by
    simp only [ProofBuilder.restrictTransition, ProofBuilder.wrapTransition]
    split_ifs <;> cases l <;> exact ⟨_, _, _, rfl⟩
  rw [hw]
  exact key d' c' l' g

theorem byzantine_not_local_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h3 : ¬ (match tr.base with
            | .local_ dest _ _ => dest < st.nodes.length ∧
                st.nodes[dest]!.isSome = true
            | .global _ => False))
    (view : View) (id : NodeID)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    ¬ (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
       | .local_ dest _ _ => dest = id | .global _ => False) := by
  obtain ⟨hs1, hs2, _⟩ := viewTr_shape pcall0 cparams crypto codec st tr qy view
  revert h3 hs1 hs2
  rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with g | ⟨d, c, l⟩ <;>
    rcases tr.base with g' | ⟨dest, ctx, lab⟩
  · intro _ _ _ hk; exact hk
  · intro _ _ _ hk; exact hk
  · intro _ hs1 _ _; simp only at hs1; cases hs1
  · intro h3 _ hs2 hk
    simp only at h3 hs2 hk
    subst hk; subst hs2
    exact h3 hid

theorem byzantine_destination_nodes_stable {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : (match tr.base with | .local_ _ _ _ => True | .global _ => False))
    (h3 : ¬ (match tr.base with
            | .local_ dest _ _ => dest < st.nodes.length ∧
                st.nodes[dest]!.isSome = true
            | .global _ => False)) :
    (stepState pcall0 cparams crypto codec st tr qy).nodes = st.nodes := by
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  apply List.ext_getElem hlen
  intro i hi hi'
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hi']
  by_cases hs : st.nodes[i]!.isSome = true
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hs' :
        (stepState pcall0 cparams crypto codec st tr qy).nodes[i]!.isSome =
        true := by rw [hsome i hi']; exact hs
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    rw [hn, hn']
    congr 1
    funext view
    obtain ⟨_, _, _, hm, hm', hne, _⟩ :=
      view_node_step pcall0 cparams crypto codec st tr qy i view h1 ⟨hi', hs⟩
    have e :=
        hne (byzantine_not_local_at pcall0 cparams crypto codec st tr qy h3
        view i ⟨hi', hs⟩)
    rw [hn] at hm; rw [hn'] at hm'; rw [hn, hn'] at e
    simp only [Option.get!_some] at hm hm' e
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hm'
    rw [hx, hx'] at e ⊢
    simp only [Option.get!_some] at e
    rw [e]
  · have hs' :
        ¬ (stepState pcall0 cparams crypto codec st tr qy).nodes[i]!.isSome =
        true := by rw [hsome i hi']; exact hs
    rcases e : st.nodes[i]! with _ | m
    · rcases e' :
          (stepState pcall0 cparams crypto codec st tr qy).nodes[i]! with _ | m'
      · rfl
      · rw [e'] at hs'; exact absurd rfl hs'
    · rw [e] at hs; exact absurd rfl hs
theorem byzantine_destination_extra_stable {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : (match tr.base with | .local_ _ _ _ => True | .global _ => False))
    (h3 : ¬ (match tr.base with
            | .local_ dest _ _ => dest < st.nodes.length ∧
                st.nodes[dest]!.isSome = true
            | .global _ => False)) :
    (stepState pcall0 cparams crypto codec st tr qy).extra = st.extra ∧
    (let st' := stepState pcall0 cparams crypto codec st tr qy
     interpretExtra pcall0 codec st' = interpretExtra pcall0 codec st) := by
  have hext :
      (stepState pcall0 cparams crypto codec st tr qy).extra = st.extra := by
    funext view
    obtain ⟨h, h', hnoop, hcases, _⟩ :=
        view_extra_step pcall0 cparams crypto codec st tr qy view h1
    suffices e :
        Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        view h' = Dafny.IMap.get st.extra view h by
      rw [Dafny.IMap.get_eq _ view h', Dafny.IMap.get_eq _ view h, e]
    rcases hcases with e | e
    · exact e
    rw [e]
    obtain ⟨_, hs2, _⟩ := viewTr_shape pcall0 cparams crypto codec st tr qy view
    have hof := viewTr_of_local pcall0 cparams crypto codec st tr qy view h2
    revert hnoop hs2 hof h3
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · intro _ hnoop _ hof
      have := hof g rfl
      subst this
      rw [← e]
      exact hnoop trivial
    rw [AbstractLogView.nextBase_old]
    rw [hk]
    rcases hb : tr.base with g' | ⟨dest, ctx, lab⟩
    · rw [hb] at h2; exact h2.elim
    intro h3 _ hs2 _
    simp only at hs2 h3
    subst hs2
    have hd : ¬ (d < (viewSt st view h).nodes.length ∧
        (viewSt st view h).nodes[d]!.isSome = true) :=
      fun hd => h3 ((viewSt_honest_iff st h1 view h d).1 hd)
    simp only [hd, not_false_eq_true, ↓reduceIte]
    rfl
  have hnodes := byzantine_destination_nodes_stable pcall0 cparams crypto codec
      st tr qy h1 h2 h3
  have hst : stepState pcall0 cparams crypto codec st tr qy = st := by
    revert hext hnodes
    unfold stepState ProofBuilder.next
    rcases hb : tr.base with g | ⟨dest, ctx, lab⟩
    · rw [hb] at h2; exact h2.elim
    simp only [ProofBuilder.restrictTransition]
    intro he hn
    simp only [Bool.false_eq_true, false_and, ↓reduceIte] at he hn ⊢
    rw [he, hn]
  refine ⟨hext, ?_⟩
  dsimp only
  rw [hst]

theorem view_step_honest_cases {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h' = Dafny.IMap.get st.extra view h ∨
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h' =
      AbstractLogView.nextExtra (pcall0 (JoinProgram.codecAt codec view)) crypto
        (JoinProgram.codecAt codec view) (viewSt st view h)
        (viewTr pcall0 cparams crypto codec st tr qy view) ∧
     (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ d _ _ => d < st.nodes.length ∧ st.nodes[d]!.isSome = true
      | .global _ => True)) := by
  obtain ⟨h0, h0', _, hcases, _⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy view h1
  rcases hcases with e | e
  · exact .inl e
  have e' :
      Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h' =
      AbstractLogView.nextBase (pcall0 (JoinProgram.codecAt codec view)) crypto
        (JoinProgram.codecAt codec view) (viewSt st view h)
        (viewTr pcall0 cparams crypto codec st tr qy view) := e
  rw [e']
  rw [AbstractLogView.nextBase_old]
  rcases hk :
      (viewTr pcall0 cparams crypto codec st tr qy view).base with g | ⟨d, c, l⟩
  · refine .inr ⟨?_, trivial⟩
    simp
  by_cases hd : d < (viewSt st view h).nodes.length ∧
      (viewSt st view h).nodes[d]!.isSome = true
  · simp only [hd]
    exact .inr ⟨rfl, (viewSt_honest_iff st h1 view h d).1 hd⟩
  · simp only [hd, not_false_eq_true, ↓reduceIte]
    exact .inl rfl

theorem nextExtra_flags_keep {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr)
    (trk : AbstractLogView.Transition Pr Nonce) :
    stk.stable = true → stk.extra.committing = true →
      (AbstractLogView.nextExtra (pcall codec) crypto codec stk
          trk).committing = true := by
  intro hs hcm
  show decide _ = true
  rw [decide_eq_true_eq]
  exact Or.inr (Or.inl ⟨hs, hcm⟩)

theorem view_flags_monotone {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∀ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
      (st.stable = true ∧ (Dafny.IMap.get st.extra view h).committing = true →
        (Dafny.IMap.get st'.extra view h').committing = true)
    := by
  intro st' h h'
  rcases view_step_honest_cases pcall0 cparams crypto codec st tr qy view h1 h
      h' with e | ⟨e, _⟩
  · rw [e]; exact fun ⟨_, hcm⟩ => hcm
  rw [e]
  have hk := nextExtra_flags_keep pcall0 crypto (JoinProgram.codecAt codec view)
    (viewSt st view h) (viewTr pcall0 cparams crypto codec st tr qy view)
  exact fun ⟨hs, hcm⟩ => hk hs hcm
theorem nextNodeLocal_ccert_pinned {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ d c l)
    (hcc : (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
        node).ccert.isSome = true) : (node.ccert.isSome = true ∧
      (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
          node).ccert = node.ccert) ∨ (stk.extra.send.isSome = true ∧
      (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk
        id node).ccert = some stk.extra.send.get!.1) := by
  have e : (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk
      id node).ccert =
      (AbstractLogView.commitFields (pcall codec) crypto codec stk
          trk node).1 := by
    unfold AbstractLogView.nextNodeLocal; rw [hloc]
  rw [e] at hcc ⊢
  unfold AbstractLogView.commitFields at hcc ⊢
  rw [hloc] at hcc ⊢
  dsimp only at hcc ⊢
  by_cases hn : node.ccert.isSome = true
  · left; rw [iteT hn]; exact ⟨hn, rfl⟩
  · right
    rw [iteF hn] at hcc ⊢
    split at hcc
    next msg sigs heq =>
      by_cases hcond :
          ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).isSome =
          true ∧ stk.extra.sentry.isSome = true ∧
          ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).get!.1 =
            stk.extra.sentry.get! ∧
          stk.extra.send.isSome = true ∧
          ((pcall codec).commit c.unseal_ stk.extra.priv d msg sigs).get!.2.2 =
            stk.extra.send.get!.1
      · rw [iteT hcond]; exact ⟨hcond.2.2.2.1, rfl⟩
      · rw [iteF hcond] at hcc; simp at hcc
    · simp at hcc

theorem certs_pinned_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st) (h8 : AllCertsPinned st) :
    NodeCertPinnedAt (stepState pcall0 cparams crypto codec st tr qy) id
      view := by
  intro h' ⟨hid', hs', hm', hcc'⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hid : id < st.nodes.length := by rw [← hlen]; exact hid'
  have hs : st.nodes[id]!.isSome = true := by rw [← hsome id hid]; exact hs'
  obtain ⟨h, _, _, hm, _, hun, hst⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 ⟨hid, hs⟩
  have hpre := h8 id view h
  have hfz :=
      viewZeroSend_frozen pcall0 cparams crypto codec st tr qy view h1 h h'
  by_cases hx :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  · have e := hst hx
    rw [e] at hcc' ⊢
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · rw [hk] at hx; exact hx.elim
    rw [hk] at hx
    have hx' : d = id := hx
    subst hx'
    rcases nextNodeLocal_ccert_pinned pcall0 crypto
      (JoinProgram.codecAt codec view)
      (viewSt st view h) (viewTr pcall0 cparams crypto codec st tr qy view) d
      (st.nodes[d]!.get! view).get! d c l hk hcc' with ⟨hn, e2⟩ | ⟨hsd, e2⟩
    · rw [e2]
      obtain ⟨a, b⟩ := hpre ⟨hid, hs, hm, hn⟩
      rw [hfz a]; exact ⟨a, b⟩
    · rw [e2]
      have hsd' : (Dafny.IMap.get st.extra view h).send.isSome = true := hsd
      rw [hfz hsd']
      exact ⟨hsd', rfl⟩
  · have e := hun hx
    rw [e] at hcc' ⊢
    obtain ⟨a, b⟩ := hpre ⟨hid, hs, hm, hcc'⟩
    rw [hfz a]; exact ⟨a, b⟩

theorem setOf_singleton (xs : List View)
    (h1 : xs.length = 1) : JoinProgram.setOf_ xs = {xs[0]!} := by
  match xs, h1 with
  | [a], _ => simp [JoinProgram.setOf_, Dafny.Seq.set_]

theorem nextExtra_pcerts_cases {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (x : ValueCertificate × ViewValue)
    (hx : x ∈
        (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).pcerts) :
    x ∈ stk.extra.pcerts ∨
    ∃ d c l, trk.base = .local_ d c l ∧
      AbstractLogView.checkCertificate (pcall codec).pcertx
        c.checkEarlierPrepareCertificate
        stk.extra.params.view stk.extra.priv x.1 = some x.2 := by
  unfold AbstractLogView.nextExtra at hx
  dsimp only at hx
  split at hx
  next heq _ =>
    split_ifs at hx with hc
    · rcases hx with hx | hx
      · exact .inl hx
      · right
        refine ⟨_, _, _, heq, ?_⟩
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact (Option.some_get! _ hc.2).symm
    · exact .inl hx
  · exact .inl hx

theorem certs_consistent_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    ViewCertsConsistentAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy) view := by
  intro h'
  have hm := h1.1 view
  have hgrow :=
      cert_value_grows_step pcall0 cparams crypto codec st tr qy view h1
  have hpre : ∀ y ∈ (Dafny.IMap.get st.extra view hm).pcerts,
      viewCertValue pcall0 codec st.extra view y.1 = some y.2 := by
    have := h2 view hm
    simp only [viewCertValue, hm, dite_true]
    exact this
  intro x hx
  have hpost : viewCertValue pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy).extra
      view x.1 = AbstractLogView.privateCertificateValue
        (pcall0 (JoinProgram.codecAt codec view)).pcertx
        (earlierCertProxy pcall0 codec
            (stepState pcall0 cparams crypto codec st tr qy).extra view)
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
            view h').priv view
        x.1 := by
    simp only [viewCertValue, h', dite_true]
  rw [← hpost]
  suffices hs : viewCertValue pcall0 codec st.extra view x.1 = some x.2 by
    exact (hgrow x.1 (by rw [hs]; rfl)).trans hs
  rcases view_step_honest_cases pcall0 cparams crypto codec st tr qy view h1 hm
      h' with e | ⟨e, hd⟩
  · rw [e] at hx; exact hpre x hx
  rw [e] at hx
  rcases nextExtra_pcerts_cases _ _ _ _ _ x hx with hx | ⟨d, c, l, hk, hc⟩
  · exact hpre x hx
  rw [hk] at hd
  obtain ⟨hs1, hs2, _⟩ := viewTr_shape pcall0 cparams crypto codec st tr qy view
  rcases hb : tr.base with g' | ⟨dest, tc, tl⟩
  · rw [hb] at hs1
    have hs1' : (viewTr pcall0 cparams crypto codec st tr qy view).base =
        .global g' := hs1
    rw [hk] at hs1'; cases hs1'
  rw [hb, hk] at hs2
  have hs2' : d = dest := hs2
  subst hs2'
  have hqs : qy.isSome = true := h3.1.mp (by rw [hb]; exact hd)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hqv := h3.2 q rfl
  rw [hb] at hqv
  obtain ⟨_, hc'⟩ :=
      viewTr_ctx pcall0 cparams crypto codec st tr q view d tc tl hb hd d c l hk
  subst hc'
  have hpv : (viewSt st view hm).extra.params.view = view := h1.2.2.1 view hm
  rw [hpv] at hc
  simp only [AbstractLogView.checkCertificate, viewCtx] at hc
  simp
    only [viewCertValue, hm, dite_true, AbstractLogView.privateCertificateValue,
    AbstractLogView.privateCertificateValueHelper]
  split
  next hv =>
    rw [iteT hv] at hc
    exact hc
  next hv =>
    rw [iteF hv] at hc
    rw [← earlier_check_proxy_at_q pcall0 cparams crypto codec st d
        _ q view h1 hqv]
    exact hc

end LogMultiviewRestriction
