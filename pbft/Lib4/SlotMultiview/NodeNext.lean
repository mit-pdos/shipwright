import Lib4.SlotMultiview.Query

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem epoch_step_vproof {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
 :
    match tr.base with
    | .local_ dest ctx l =>
      ∃ (he : Dafny.IMap.Mem st.extra e)
        (hn : Dafny.IMap.Mem st.nodes[dest]!.get! e),
        let n := Dafny.IMap.get st.nodes[dest]!.get! e hn
        let n' := epochNodeNext pcall0 cparams crypto codec st tr qy dest n e he
        let priv := interpretPrivate st
        let checks := ctx.checks
        let msgE : Prop :=
          match l with
          | .message _ _ msg _ =>
            (match codec.dec msg with | some m => m.1 = e | none => False)
          | _ => False
        let propE : Prop := (match l with | .interrupt => True | _ => False) ∧
          (match ctx.interrupt
              () with | .propose _ _ => True | .noop => False) ∧
          e = ctx.epoch
        let ret := RetiresAt st codec tr qy e
        (ret → n'.vproof.isNone = true) ∧
        (n.vproof.isSome = true ∧ ¬ ret → n'.vproof = n.vproof) ∧
        (¬ msgE ∧ ¬ propE ∧ ¬ ret → n'.vproof = n.vproof) ∧
        (propE ∧ n.vproof.isNone = true ∧ ¬ ret →
          match ctx.interrupt () with
          | .propose val pay => n'.vproof = some (pay, val, none)
          | .noop => True) ∧
        (msgE ∧ n'.vproof.isSome = true ∧ n.vproof.isNone = true →
          (privUnsealAt pcall0 codec priv checks e n'.vproof.get!.1).isSome =
            true) ∧
        (msgE ∧ n'.vproof.isSome = true ∧ n.vproof.isNone = true →
          let evt := EnumeratedNetwork.transitionEvent crypto tr.base
          match evt with
          | .message msg sigs =>
            (enteredOf pcall0 codec checks priv dest msg sigs).isSome = true ∧
            (enteredOf pcall0 codec checks priv dest msg sigs).get!.1 = e
          | _ => True)
    | .global _ => True :=
  epoch_step_vproof_early pcall0 cparams crypto codec st tr qy e h1 h2 h3

theorem nodeOf_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : HonestAt st id) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
    let rtr := simRtr pcall0 cparams crypto codec tr qy
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[id]! =
      some ((vx.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!) := by
  simp only [simNext]
  have hb := simRtr_base pcall0 cparams crypto codec tr qy
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    obtain ⟨c, hc⟩ := hb
    rw [ProofBuilderImplementation.abstract_next_local
      (simVertex (P := P) (M := M) (Nonce := Nonce)).Tickp
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).extra'
          crypto codec pcall0)
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
        st _ dest c l hc]
    obtain ⟨hid, hs⟩ := h2
    have hid' : id < (ProofBuilder.nextNodes
        ((simVertex (P := P) (M := M) (Nonce := Nonce)).node'
            crypto codec pcall0)
        st
        (simRtr pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩
            qy)).length := by
      rw [ProofBuilder.nextNodes_spec]; exact hid
    obtain ⟨n, hn⟩ : ∃ n, st.nodes[id] = some n := by
      rw [getElem!_pos st.nodes id hid] at hs
      exact Option.isSome_iff_exists.1 hs
    have hnode :
        st.nodes[id]!.get! = n := by rw [getElem!_pos st.nodes id hid, hn]; rfl
    refine ⟨ProofBuilder.nextNodes_spec _ _ _, ?_⟩
    rw [getElem!_pos _ id hid', ProofBuilderImplementation.nextNodes_at _
        _ _ id hid' hid, hnode]
    simp only [hn]

theorem node_map_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : HonestAt st id) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    HonestAt st' id ∧
    (∀ e : Nat, Dafny.IMap.Mem st'.nodes[id]!.get! e ∧
      Dafny.IMap.Mem st.nodes[id]!.get! e ∧ Dafny.IMap.Mem st.extra e) ∧
    (∀ (e : Nat) (he : Dafny.IMap.Mem st.extra e),
      (st'.nodes[id]!.get! e).get! =
        epochNodeNext pcall0 cparams crypto codec st tr qy id
          (st.nodes[id]!.get! e).get! e he) :=
  node_map_next_early pcall0 cparams crypto codec st tr qy id h1 h2 h3

theorem transition_node_other {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : HonestAt st id ∧
      (match tr.base with | .local_ dest _ _ => id ≠
                           dest | .global _ => False)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    HonestAt st' id ∧
    interpretNodeAt st'.nodes[id]!.get! =
      AbstractSlotMultiview.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) id
          (interpretNodeAt st.nodes[id]!.get!) := by
  obtain ⟨hon', hmem, hget⟩ :=
      node_map_next pcall0 cparams crypto codec st tr qy id h1 h3 h4.1
  refine ⟨hon', ?_⟩
  have hne :
      match tr.base with | .local_ dest _ _ =>
                            id ≠ dest | .global _ => True := by
    obtain ⟨-, h⟩ := h4
    revert h
    cases tr.base with
    | local_ _ _ _ => exact fun h => h
    | global _ => intro _; trivial
  have heq : (simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get! =
      st.nodes[id]!.get! := by
    funext e
    obtain ⟨m', m, me⟩ := hmem e
    have h1' := hget e me
    obtain ⟨_, _, ho⟩ :=
        epoch_step_other_node pcall0 cparams crypto codec st tr qy id
        e h1 h2 h4.1 hne
    rw [opt_some_get_bang m', h1', ← Dafny.IMap.get_eq_get! _ _ m, ho,
        Dafny.IMap.get_eq_get!, ← opt_some_get_bang m]
  rw [heq]
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    have hid : id ≠ dest := hne
    simp only [AbstractSlotMultiview.nextNode, aTr, hid, ↓reduceIte]

theorem vproofOf_least (node : Node) (r : Nat) (hr : EnteredAt node r)
    (hmin : ∀ j, j < r → ¬ EnteredAt node j) :
    vproofOf node = some (r, (node r).get!.vproof.get!.1) := by
  obtain ⟨i1, i2⟩ := vproofOf_is node
  have hs : (vproofOf node).isSome = true := i1.2 ⟨r, hr⟩
  obtain ⟨a, b, c⟩ := i2 hs
  have her : (vproofOf node).get!.1 = r := by
    rcases Nat.lt_trichotomy (vproofOf node).get!.1 r with h | h | h
    · exact absurd a (hmin _ h)
    · exact h
    · exact absurd hr (c _ h)
  rw [opt_some_get_bang hs]
  congr 1
  rw [← her, ← b]

theorem vproofOf_none_of (node : Node) (h : ∀ w, ¬ EnteredAt node w) :
    vproofOf node = none := by
  cases hv : vproofOf node with
  | none => rfl
  | some p =>
    have := ((vproofOf_is node).1.1 (by rw [hv]; rfl))
    obtain ⟨w, hw⟩ := this
    exact absurd hw (h w)

theorem vproofOf_step (node node' : Node) (E : Nat)
    (h1 : ∀ e, EnteredAt node e → EnteredAt node' e ∧
      (node' e).get!.vproof = (node e).get!.vproof)
    (h2 : ∀ e, EnteredAt node' e → ¬ EnteredAt node e → e = E) :
    (EnteredAt node' E ∧ ¬ EnteredAt node E ∧
        ((vproofOf node).isNone = true ∨ E < (vproofOf node).get!.1) →
      vproofOf node' = some (E, (node' E).get!.vproof.get!.1)) ∧
    (¬ (EnteredAt node' E ∧ ¬ EnteredAt node E ∧
        ((vproofOf node).isNone = true ∨ E < (vproofOf node).get!.1)) →
      vproofOf node' = vproofOf node) := by
  obtain ⟨i1, i2⟩ := vproofOf_is node
  constructor
  · rintro ⟨hE', hE, hc⟩
    apply vproofOf_least node' E hE'
    intro j hj hj'
    by_cases hjn : EnteredAt node j
    · have hs : (vproofOf node).isSome = true := i1.2 ⟨j, hjn⟩
      obtain ⟨-, -, c⟩ := i2 hs
      rcases hc with hc | hc
      · exact is_some_is_none ⟨hs, hc⟩
      · have : ¬ j < (vproofOf node).get!.1 := fun h => c j h hjn
        omega
    · have := h2 j hj' hjn
      omega
  · intro hnc
    by_cases hs : (vproofOf node).isSome = true
    · obtain ⟨a, b, c⟩ := i2 hs
      set r := (vproofOf node).get!.1 with hr
      obtain ⟨a', b'⟩ := h1 r a
      rw [vproofOf_least node' r a' ?_, opt_some_get_bang hs]
      · congr 1
        rw [b', ← b]
      · intro j hj hj'
        by_cases hjn : EnteredAt node j
        · exact c j hj hjn
        · have := h2 j hj' hjn
          subst this
          exact hnc ⟨hj', hjn, Or.inr hj⟩
    · have hn : (vproofOf node) = none := by simpa using hs
      rw [hn]
      apply vproofOf_none_of
      intro w hw
      by_cases hwn : EnteredAt node w
      · exact hs (i1.2 ⟨w, hwn⟩)
      · have := h2 w hw hwn
        subst this
        exact hnc ⟨hw, hwn, Or.inl (by rw [hn]; rfl)⟩

theorem enteredAt_iff (node : Node) (e : Nat) (hm : Dafny.IMap.Mem node e) :
    EnteredAt node e ↔ (node e).get!.vproof.isSome = true :=
  ⟨fun ⟨h, hv⟩ => by rwa [Dafny.IMap.get_eq_get!]
                      at hv, fun hv => ⟨hm, by rwa [Dafny.IMap.get_eq_get!]⟩⟩

theorem next_vproof_keep (old cand : Option (Nat × ViewProof))
    (h : cand = none ∨ cand = old) :
    (if cand.isSome = true ∧ (old.isNone = true ∨ cand.get!.1 < old.get!.1) then
      cand else old) = old := by
  rcases h with h | h
  · subst h; simp
  · subst h
    split_ifs with hc
    · rfl
    · rfl

theorem destVproof_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h5 : ¬ RetiringStep st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      HonestAt st' dest ∧
      vproofOf st'.nodes[dest]!.get! = AbstractSlotMultiview.nextNodeViewProof
          (interpretPrivateCall pcall0 codec)
          (interpretPrivate st) (interpretNodeAt st.nodes[dest]!.get!)
          (aTr pcall0 cparams crypto codec st tr qy)
            (EnumeratedNetwork.transitionEvent crypto tr.base)
    | .global _ => True := by
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have hd : HonestAt st dest := h3
    obtain ⟨hon', hmem, hget⟩ :=
      node_map_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy dest h1 trivial hd
    refine ⟨hon', ?_⟩
    have hent : ∀ e, EnteredAt st.nodes[dest]!.get! e ↔
        (st.nodes[dest]!.get! e).get!.vproof.isSome = true :=
      fun e => enteredAt_iff _ e (hmem e).2.1
    have hent' : ∀ e, EnteredAt
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get! e ↔
        ((simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).nodes[dest]!.get! e).get!.vproof.isSome = true :=
      fun e => enteredAt_iff _ e (hmem e).1
    have hdv : destVproof
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
        ⟨.local_ dest ctx l, abs⟩ = vproofOf
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get! := by simp only [destVproof, hon', ↓reduceIte]
    have hN' : ∀ e,
        ((simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get!
        e).get! = epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy dest
          (st.nodes[dest]!.get! e).get! e (h1.1 e) := fun e => hget e (h1.1 e)
    have hV := fun e => epoch_step_vproof pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3
    have hnr : ∀ e, ¬ RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e :=
        fun e h => h5 h.2
    set node := st.nodes[dest]!.get! with hnode
    set node' :=
      (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.get!
      with hnode'
    have hkeep : ∀ e, (node' e).get!.vproof = (node e).get!.vproof →
        (EnteredAt node e ↔ EnteredAt node' e) := by
      intro e h
      rw [hent, hent', h]
    have hpers : ∀ e, EnteredAt node e → EnteredAt node' e ∧
        (node' e).get!.vproof = (node e).get!.vproof := by
      intro e h
      obtain ⟨he, hn, -, v1, -⟩ := hV e
      have hv : (node' e).get!.vproof = (node e).get!.vproof := by
        rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
        exact v1 ⟨by rw [Dafny.IMap.get_eq_get!]; exact (hent e).1 h, hnr e⟩
      exact ⟨(hkeep e hv).1 h, hv⟩
    cases l with
    | timeout t =>
      have hsame : ∀ e, (node' e).get!.vproof = (node e).get!.vproof := by
        intro e
        obtain ⟨he, hn, -, -, v2, -⟩ := hV e
        rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
        exact v2 ⟨fun h => h, fun h => h.1, hnr e⟩
      have hst := (vproofOf_step node node' 0 hpers
        (fun e h h' => absurd ((hkeep e (hsame e)).2 h) h')).2
        (fun ⟨a, b, _⟩ => b ((hkeep 0 (hsame 0)).2 a))
      rw [hst]
      simp [AbstractSlotMultiview.nextNodeViewProof, aTr, interpretNodeAt]
    | message c s msg presigs =>
      cases hdec : codec.dec msg with
      | none =>
        have hsame : ∀ e, (node' e).get!.vproof = (node e).get!.vproof := by
          intro e
          obtain ⟨he, hn, -, -, v2, -⟩ := hV e
          rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
          exact v2 ⟨fun h => by simp only [hdec] at h, fun h => h.1, hnr e⟩
        have hst := (vproofOf_step node node' 0 hpers
          (fun e h h' => absurd ((hkeep e (hsame e)).2 h) h')).2
          (fun ⟨a, b, _⟩ => b ((hkeep 0 (hsame 0)).2 a))
        rw [hst]
        simp [AbstractSlotMultiview.nextNodeViewProof, aTr, interpretNodeAt,
          interpretPrivateCall,
          privateEntered, enteredOf, hdec, EnumeratedNetwork.transitionEvent]
      | some m =>
        have hsame : ∀ e, e ≠ m.1 →
            (node' e).get!.vproof = (node e).get!.vproof := by
          intro e hne
          obtain ⟨he, hn, -, -, v2, -⟩ := hV e
          rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
          exact v2 ⟨fun h => by
              simp only [hdec] at h; exact hne h.symm, fun h => h.1, hnr e⟩
        have hnew : ∀ e, EnteredAt node' e → ¬ EnteredAt node e → e = m.1 := by
          intro e h h'
          by_contra hne
          exact h' ((hkeep e (hsame e hne)).2 h)
        have hst := vproofOf_step node node' m.1 hpers hnew
        have hav : (aTr pcall0 cparams crypto codec st
            ⟨.local_ dest ctx (.message c s msg presigs), abs⟩
            qy).abs.vproof = vproofOf node' := hdv
        unfold AbstractSlotMultiview.nextNodeViewProof
        simp only [aTr, EnumeratedNetwork.transitionEvent]
        simp only [aTr] at hav
        simp only [hav]
        by_cases hc : EnteredAt node' m.1 ∧ ¬ EnteredAt node m.1 ∧
            ((vproofOf node).isNone = true ∨ m.1 < (vproofOf node).get!.1)
        · rw [hst.1 hc]
          obtain ⟨he, hn, -, -, -, -, v4, v5⟩ := hV m.1
          have hn1 : epochNodeNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy dest
              (Dafny.IMap.get node m.1 hn) m.1 he = (node' m.1).get! := by
            rw [hN' m.1, ← Dafny.IMap.get_eq_get! _ _ hn]
          rw [hn1] at v4 v5
          have hs' : (node' m.1).get!.vproof.isSome = true := (hent' _).1 hc.1
          have hn0 : (Dafny.IMap.get node m.1 hn).vproof.isNone = true := by
            have := (not_congr (hent m.1)).1 hc.2.1
            rw [Dafny.IMap.get_eq_get!]
            revert this
            cases (node m.1).get!.vproof <;> simp
          have hmsg : (match codec.dec
              msg with | some m' => m'.1 = m.1 | none => False) := by rw [hdec]
          have hU : ((interpretPrivateCall pcall0 codec).unseal_
              (interpretPrivate st) ctx.checks m.1
              (node' m.1).get!.vproof.get!.1).isSome = true :=
                v4 ⟨hmsg, hs', hn0⟩
          have hEn : ((interpretPrivateCall pcall0 codec).entered ctx.checks
              (interpretPrivate st) dest
              msg (EnumeratedNetwork.signMessages crypto presigs s)).isSome = true := by
            have := v5 ⟨hmsg, hs', hn0⟩
            simp only [EnumeratedNetwork.transitionEvent] at this
            show
              (enteredOf pcall0 codec ctx.checks (interpretPrivate st) dest msg
              (EnumeratedNetwork.signMessages crypto presigs s)).isSome = true
            exact this.1
          simp only [Option.isSome_some, Option.get!_some, hU, hEn, and_self,
              ↓reduceIte, true_and]
          split_ifs with hh
          · rfl
          · exact absurd hc.2.2 hh
        · rw [hst.2 hc]
          have key :
              ∀ (b : Prop) [Decidable b], (if b then vproofOf node else none) =
              none ∨ (if b then vproofOf node else none) = vproofOf node := by
            intro b _
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          exact (next_vproof_keep _ _ (key _)).symm
    | interrupt =>
      cases hi : ctx.interrupt () with
      | noop =>
        have hsame : ∀ e, (node' e).get!.vproof = (node e).get!.vproof := by
          intro e
          obtain ⟨he, hn, -, -, v2, -⟩ := hV e
          rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
          exact v2 ⟨fun h => h, fun h => by rw [hi] at h; exact h.2.1, hnr e⟩
        have hst := (vproofOf_step node node' 0 hpers
          (fun e h h' => absurd ((hkeep e (hsame e)).2 h) h')).2
          (fun ⟨a, b, _⟩ => b ((hkeep 0 (hsame 0)).2 a))
        rw [hst]
        simp [AbstractSlotMultiview.nextNodeViewProof, aTr, interpretNodeAt, hi]
      | propose val pay =>
        have hsame : ∀ e, e ≠ ctx.epoch →
            (node' e).get!.vproof = (node e).get!.vproof := by
          intro e hne
          obtain ⟨he, hn, -, -, v2, -⟩ := hV e
          rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
          exact v2 ⟨fun h => h, fun h => hne h.2.2, hnr e⟩
        have hnew : ∀ e, EnteredAt node' e → ¬ EnteredAt node e →
            e = ctx.epoch := by
          intro e h h'
          by_contra hne
          exact h' ((hkeep e (hsame e hne)).2 h)
        have hE : ¬ EnteredAt node ctx.epoch →
            (node' ctx.epoch).get!.vproof = some (pay, val, none) := by
          intro hn0
          obtain ⟨he, hn, -, -, -, v3, -⟩ := hV ctx.epoch
          rw [hN' ctx.epoch, ← Dafny.IMap.get_eq_get! _ _ hn]
          have := v3 ⟨⟨trivial, by rw [hi]; trivial, rfl⟩, by
            rw [Dafny.IMap.get_eq_get!]
            have := (not_congr (hent ctx.epoch)).1 hn0
            revert this
            cases (node ctx.epoch).get!.vproof <;> simp, hnr _⟩
          rw [hi] at this
          exact this
        have hst := vproofOf_step node node' ctx.epoch hpers hnew
        by_cases hc : EnteredAt node' ctx.epoch ∧ ¬ EnteredAt node ctx.epoch ∧
            ((vproofOf node).isNone = true ∨ ctx.epoch < (vproofOf node).get!.1)
        · rw [hst.1 hc, hE hc.2.1]
          simp only [AbstractSlotMultiview.nextNodeViewProof, aTr,
            interpretNodeAt, hi, Option.isSome_some, Option.get!_some, true_and]
          split_ifs with hh
          · rfl
          · exact absurd hc.2.2 hh
        · rw [hst.2 hc]
          simp only [AbstractSlotMultiview.nextNodeViewProof, aTr,
            interpretNodeAt, hi, Option.isSome_some, Option.get!_some, true_and]
          split_ifs with hh
          · exfalso
            by_cases hn0 : EnteredAt node ctx.epoch
            · obtain ⟨i1, i2⟩ := vproofOf_is node
              have hs : (vproofOf node).isSome = true := i1.2 ⟨_, hn0⟩
              obtain ⟨-, -, c⟩ := i2 hs
              rcases hh with hh | hh
              · exact is_some_is_none ⟨hs, hh⟩
              · exact c _ hh hn0
            · exact hc ⟨(hent' _).2 (by rw [hE hn0]; rfl), hn0, hh⟩
          · rfl

theorem ccertOf_none_of (node : Node) (h : ∀ w, ¬ CommittedAt node w) :
    ccertOf node = none := by
  cases hv : ccertOf node with
  | none => rfl
  | some p =>
    obtain ⟨w, hw⟩ := (ccertOf_is node).1.1 (by rw [hv]; rfl)
    exact absurd hw (h w)

theorem committedAt_iff (node : Node) (e : Nat) (hm : Dafny.IMap.Mem node e) :
    CommittedAt node e ↔ (node e).get!.ccert.isSome = true :=
  ⟨fun ⟨h, hv⟩ => by rwa [Dafny.IMap.get_eq_get!]
                      at hv, fun hv => ⟨hm, by rwa [Dafny.IMap.get_eq_get!]⟩⟩

theorem em_imp' {C X Y : Prop} (h1 : C → X) (h2 : ¬ C → Y) : (C ∧ X) ∨
    (¬ C ∧ Y) := by
  by_cases h : C
  · exact Or.inl ⟨h, h1 h⟩
  · exact Or.inr ⟨h, h2 h⟩

theorem commitOf_eq_csend {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M))
    (checks : SlotMultiviewAPI.Checks) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) (m : Message M)
    (hdec : codec.dec msg = some m)
    (h : (commitOf pcall0 codec checks priv id msg sigs).isSome = true) :
    commitOf pcall0 codec checks priv id msg sigs = csend priv m.1 := by
  unfold commitOf at h ⊢
  simp only [hdec] at h ⊢
  split at h
  · split at h
    next h1 h2 =>
      simp only [h1, h2, ↓reduceIte]
      rfl
    · simp at h
  · simp at h

theorem dest_ccert_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy))
    (h6 : ¬ RetiringStep st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let apcall := interpretPrivateCall pcall0 codec
    let priv := interpretPrivate st
    match tr.base with
    | .local_ dest ctx _ =>
      let checks := ctx.checks
      let anode := interpretNodeAt st.nodes[dest]!.get!
      HonestAt st' dest ∧
      ccertOf st'.nodes[dest]!.get! =
        (if anode.ccert.isNone = true ∧
            AbstractSlotMultiview.CommitReceiveTransitionOk codec apcall priv
              dest evt checks then
          some (match evt with
            | .message msg sigs => apcall.commit checks priv dest msg sigs
            | _ => none).get!
        else
          anode.ccert)
    | .global _ => True := by
  dsimp only
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  have hpi := h4
  obtain ⟨ -, hcc, -, -, -, -, -⟩ := h4
  have hg :=
      good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5
  obtain ⟨-, hcc', hag', -, -, -, -⟩ :=
      pi_next pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have hd : HonestAt st dest := h3
    obtain ⟨hon', hmem, hget⟩ :=
      node_map_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy dest h1 trivial hd
    refine ⟨hon', ?_⟩
    have hN' : ∀ e,
        ((simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get!
        e).get! = epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy dest
          (st.nodes[dest]!.get! e).get! e (h1.1 e) := fun e => hget e (h1.1 e)
    have hNH := fun e => epoch_stepNode_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy
      e h1 h2 h3 hg.2.2.2.1 hg.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2
    have hcsn := fun e => csend_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy e h1 hg
    have hnr : ∀ e, ¬ RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e :=
        fun e h => h6 h.2
    set node := st.nodes[dest]!.get! with hnode
    set node' :=
      (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.get!
      with hnode'
    have hcom : ∀ e, CommittedAt node e ↔ (node e).get!.ccert.isSome = true :=
      fun e => committedAt_iff _ e (hmem e).2.1
    have hcom' : ∀ e, CommittedAt node' e ↔
        (node' e).get!.ccert.isSome = true :=
      fun e => committedAt_iff _ e (hmem e).1
    have hkeep : ∀ e, (node e).get!.ccert.isSome = true →
        (node' e).get!.ccert = (node e).get!.ccert := by
      intro e h
      obtain ⟨he, hn, hnode⟩ := hNH e
      obtain ⟨-, -, -, -, -, -, -, -, -, -, q4, q5, -⟩ := hnode
      have q4 := fun c => q4 ⟨c, hnr e⟩
      have q5 := fun c => q5 ⟨c, hnr e⟩
      rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
      rcases em_imp q4 q5 with r | r
      · exfalso
        have := r.1
        rw [Dafny.IMap.get_eq_get!] at this
        exact is_some_is_none ⟨h, this⟩
      · exact r
    by_cases hold : (ccertOf node).isSome = true
    · obtain ⟨e0, hc0, hv0⟩ := (ccertOf_is node).2 hold
      have hc0s := (hcom e0).1 hc0
      have hc0' : CommittedAt node' e0 :=
          (hcom' e0).2 (by rw [hkeep e0 hc0s]; exact hc0s)
      have hs' : (ccertOf node').isSome = true :=
          (ccertOf_is node').1.2 ⟨e0, hc0'⟩
      obtain ⟨e1, hc1, hv1⟩ := (ccertOf_is node').2 hs'
      obtain ⟨hm0, hx0⟩ := hc0
      obtain ⟨hm1, hx1⟩ := hc1
      have c0 := hcc dest e0 hd hm0 hx0
      have c1 := hcc' dest e1 hon' hm1 hx1
      have c0' : csend (interpretPrivate (simNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy)) e0 =
            some (node e0).get!.ccert.get!.2 := by
        rw [(hcsn e0).1 (by rw [c0]; rfl), c0, Dafny.IMap.get_eq_get!]
      have hagr := hag' e0 e1 ⟨by rw [c0']; rfl, by rw [c1]; rfl⟩
      rw [c0', c1, Dafny.IMap.get_eq_get!] at hagr
      have hR : (if (interpretNodeAt node).ccert.isNone = true ∧
          AbstractSlotMultiview.CommitReceiveTransitionOk codec
            (interpretPrivateCall pcall0 codec) (interpretPrivate st) dest
            (EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ dest ctx l)) ctx.checks then
          some (match EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx l) with
            | .message msg sigs => (interpretPrivateCall pcall0 codec).commit
                                    ctx.checks
                (interpretPrivate st) dest msg sigs
            | _ => none).get!
        else (interpretNodeAt node).ccert) = ccertOf node := by
        split_ifs with hh
        · exact (is_some_is_none ⟨hold, hh.1⟩).elim
        · rfl
      rw [hR, opt_some_get_bang hs', opt_some_get_bang hold, hv1, hv0,
          Option.some.inj hagr]
    · have hnone : ccertOf node = none := by simpa using hold
      have hnc : ∀ w, ¬ CommittedAt node w :=
          fun w hw => hold ((ccertOf_is node).1.2 ⟨w, hw⟩)
      have hnc' : ∀ w, (node w).get!.ccert.isSome = false := by
        intro w
        cases hh : (node w).get!.ccert.isSome
        · rfl
        · exact absurd ((hcom w).2 hh) (hnc w)
      by_cases hcrt : AbstractSlotMultiview.CommitReceiveTransitionOk codec
          (interpretPrivateCall pcall0 codec) (interpretPrivate st) dest
          (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx l)) ctx.checks
      · cases l with
        | message c s msg presigs =>
          obtain ⟨hdm, hcm, -⟩ := hcrt
          obtain ⟨m, hdec⟩ := Option.isSome_iff_exists.1 hdm
          have hcm' :
              (commitOf pcall0 codec ctx.checks (interpretPrivate st) dest msg
              (EnumeratedNetwork.signMessages crypto presigs s)).isSome = true := hcm
          have hce :=
              commitOf_eq_csend pcall0 codec ctx.checks (interpretPrivate st)
              dest msg _ m hdec hcm'
          obtain ⟨he, hn, hnode⟩ := hNH m.1
          obtain ⟨-, -, -, -, -, -, -, -, -, -, q4, -⟩ := hnode
          obtain ⟨-, xs, xc, cs, cv, -⟩ := q4 ⟨⟨by simp only [hdec], by
            simp only [EnumeratedNetwork.transitionEvent]; exact hcm'⟩, hnr _⟩
          have hn1 : epochNodeNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy dest
              (Dafny.IMap.get node m.1 hn) m.1 he = (node' m.1).get! := by
            rw [hN' m.1, ← Dafny.IMap.get_eq_get! _ _ hn]
          rw [hn1] at cs cv
          have hother : ∀ w, w ≠ m.1 → (node' w).get!.ccert.isSome = false := by
            intro w hw
            obtain ⟨he', hn', hnode'⟩ := hNH w
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, q5, -⟩ := hnode'
            have := q5 ⟨fun h => hw (by
              have h1 := h.1
              simp only [hdec] at h1
              exact h1.symm), hnr w⟩
            rw [Dafny.IMap.get_eq_get!, ← hN' w] at this
            rw [this, ← Dafny.IMap.get_eq_get! _ _ hn', Dafny.IMap.get_eq_get!]
            exact hnc' w
          have hs' : (ccertOf node').isSome = true :=
              (ccertOf_is node').1.2 ⟨m.1, (hcom' _).2 cs⟩
          obtain ⟨e1, hc1, hv1⟩ := (ccertOf_is node').2 hs'
          have he1 : e1 = m.1 := by
            by_contra hne
            have := (hcom' e1).1 hc1
            rw [hother e1 hne] at this
            exact Bool.false_ne_true this
          subst he1
          rw [opt_some_get_bang hs', hv1, cv]
          simp only [interpretNodeAt, hnone, Option.isNone_none, true_and,
              EnumeratedNetwork.transitionEvent]
          split_ifs with hh
          · show some _ = some
              (commitOf pcall0 codec ctx.checks (interpretPrivate st) dest msg
              (EnumeratedNetwork.signMessages crypto presigs s)).get!
            rw [hce, xc]
            rfl
          · exact absurd ⟨hdm, hcm,
                fun h => by simp [interpretPrivateCall, privateVproof] at h⟩ hh
        | timeout _ => exact hcrt.elim
        | interrupt => exact hcrt.elim
      · have hR : (if (interpretNodeAt node).ccert.isNone = true ∧
            AbstractSlotMultiview.CommitReceiveTransitionOk codec
              (interpretPrivateCall pcall0 codec) (interpretPrivate st) dest
              (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ dest ctx l)) ctx.checks then
            some (match EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ dest ctx l) with
              | .message msg sigs => (interpretPrivateCall pcall0 codec).commit
                                      ctx.checks
                  (interpretPrivate st) dest msg sigs
              | _ => none).get!
          else (interpretNodeAt node).ccert) = none := by
          split_ifs with hh
          · exact absurd hh.2 hcrt
          · exact hnone
        rw [hR]
        apply ccertOf_none_of
        intro w hw
        have hw' := (hcom' w).1 hw
        obtain ⟨he', hn', hnode'⟩ := hNH w
        obtain ⟨-, -, -, -, -, -, -, -, -, -, q4, q5, -⟩ := hnode'
        rcases em_imp' (fun c => q4 ⟨c, hnr w⟩)
            (fun c => q5 ⟨c, hnr w⟩) with ⟨hc, -⟩ | ⟨-, r⟩
        · apply hcrt
          cases l with
          | message c s msg presigs =>
            obtain ⟨hm1, hm2⟩ := hc
            simp only [EnumeratedNetwork.transitionEvent] at hm2
            refine ⟨?_, hm2,
                fun h => by simp [interpretPrivateCall, privateVproof] at h⟩
            cases hdd : codec.dec msg with
            | none => simp only [hdd] at hm1
            | some _ => rfl
          | timeout _ => exact hc.1.elim
          | interrupt => exact hc.1.elim
        · rw [Dafny.IMap.get_eq_get!, ← hN' w] at r
          rw [r, ← Dafny.IMap.get_eq_get! _ _ hn',
              Dafny.IMap.get_eq_get!, hnc' w] at hw'
          exact Bool.false_ne_true hw'

theorem dest_retire_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h5 : RetiringStep st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ l =>
      let node := st.nodes[dest]!.get!
      let all : Prop := match l with | .timeout _ => True | _ => False
      HonestAt st' dest ∧
      let node' := st'.nodes[dest]!.get!
      enteredOfNode node' =
          (if all then ∅ else enteredOfNode node ∩ enteredOfNode node') ∧
      vproofOf node' =
        (if all then none
         else if vproofOf node' = vproofOf node ∨
             ((vproofOf node').isSome = true ∧ (vproofOf node).isSome = true ∧
              (vproofOf node').get!.1 > (vproofOf node).get!.1 ∧
              (vproofOf node').get!.1 ∈ enteredOfNode node ∩
                enteredOfNode node')
           then vproofOf node' else none)
    | .global _ => True := by
  dsimp only
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have hd : HonestAt st dest := h3
    have hqs : qy.isSome = true := hqm.2 h3
    obtain ⟨hon', hmem, hget⟩ :=
      node_map_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy dest h1 trivial hd
    refine ⟨hon', ?_⟩
    have hN' : ∀ e,
        ((simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get!
        e).get! = epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy dest
          (st.nodes[dest]!.get! e).get! e (h1.1 e) := fun e => hget e (h1.1 e)
    have hV := fun e => epoch_step_vproof pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3
    set node := st.nodes[dest]!.get! with hnode
    set node' :=
      (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.get!
      with hnode'
    have hstep : ∀ e, ((node' e).get!.vproof.isSome = true →
          (node' e).get!.vproof = (node e).get!.vproof) ∧
        ((match (generalizing := false)
          l with | .timeout _ => True | _ => False) →
          (node' e).get!.vproof.isNone = true) := by
      intro e
      obtain ⟨he, hn, v0, -, v2, -⟩ := hV e
      rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
      by_cases hr : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e
      · have := v0 hr
        exact ⟨fun h => (is_some_is_none ⟨h, this⟩).elim, fun _ => this⟩
      · have hnm := fun h => hr ⟨Or.inr (Or.inl h), h5⟩
        have hnp := fun h => hr ⟨Or.inr (Or.inr ⟨hqs, h⟩), h5⟩
        have hnt := fun h => hr ⟨Or.inl h, h5⟩
        exact ⟨fun _ => v2 ⟨hnm, hnp, hr⟩, fun h => absurd h hnt⟩
    have hsub : ∀ e, EnteredAt node' e → EnteredAt node e ∧
        (node' e).get!.vproof = (node e).get!.vproof := by
      intro e h
      have h' := (enteredAt_iff node' e (hmem e).1).1 h
      have hv := (hstep e).1 h'
      exact ⟨(enteredAt_iff node e (hmem e).2.1).2 (by rw [← hv]; exact h'), hv⟩
    have hall : (match (generalizing := false)
        l with | .timeout _ => True | _ => False) →
        ∀ e, ¬ EnteredAt node' e := by
      intro ht e h
      have h' := (enteredAt_iff node' e (hmem e).1).1 h
      have := (hstep e).2 ht
      simp_all
    have hE : enteredOfNode node ∩ enteredOfNode node' =
        enteredOfNode node' := by
      ext e
      simp only [enteredOfNode, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨(hsub e h).1, h⟩⟩
    refine ⟨?_, ?_⟩
    · split_ifs with ht
      · ext e
        simp only [enteredOfNode, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
        exact hall ht e
      · exact hE.symm
    · split_ifs with ht hc
      · exact vproofOf_none_of node' (hall ht)
      · rfl
      · by_contra hne
        have hs' : (vproofOf node').isSome = true :=
            Option.isSome_iff_ne_none.2 hne
        apply hc
        by_cases heq : vproofOf node' = vproofOf node
        · exact Or.inl heq
        · right
          obtain ⟨-, i2'⟩ := vproofOf_is node'
          obtain ⟨a', -, c'⟩ := i2' hs'
          obtain ⟨hm, hmv⟩ := hsub _ a'
          obtain ⟨i1, i2⟩ := vproofOf_is node
          have hs : (vproofOf node).isSome = true := i1.2 ⟨_, hm⟩
          obtain ⟨-, -, c⟩ := i2 hs
          refine ⟨hs', hs, ?_, ⟨hm, a'⟩⟩
          rcases Nat.lt_trichotomy (vproofOf node).get!.1
              (vproofOf node').get!.1 with h | h | h
          · exact h
          · exfalso
            apply heq
            rw [vproofOf_least node' _ a' c', vproofOf_least node _ hm
              (fun j hj => c j (by omega)), hmv]
          · exact absurd hm (c _ h)

theorem dest_retire_ccert {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : RetiringStep st tr)
    (h5 : PI st)
    (h6 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ l =>
      let node := st.nodes[dest]!.get!
      let tmo : Prop := match l with | .timeout _ => True | _ => False
      HonestAt st' dest ∧
      let node' := st'.nodes[dest]!.get!
      (tmo → (ccertOf node').isNone = true) ∧
      ((ccertOf node').isSome = true → ccertOf node' = ccertOf node) ∧
      (RetiredOf node → RetiredOf node') ∧
      (tmo ∧ flagsOf node ≠ ∅ → RetiredOf node')
    | .global _ => True := by
  dsimp only
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  have hpi := h5
  obtain ⟨ -, hcc, hag, -, -, -, -⟩ := h5
  have hg :=
      good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h6
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have hd : HonestAt st dest := h3
    obtain ⟨hon', hmem, hget⟩ :=
      node_map_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy dest h1 trivial hd
    refine ⟨hon', ?_⟩
    have hN' : ∀ e,
        ((simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get!
        e).get! = epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy dest
          (st.nodes[dest]!.get! e).get! e (h1.1 e) := fun e => hget e (h1.1 e)
    have hNH := fun e => epoch_stepNode_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy
      e h1 h2 h3 hg.2.2.2.1 hg.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2
    set node := st.nodes[dest]!.get! with hnode
    set node' :=
      (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.get!
      with hnode'
    have hstep : ∀ e, ((node' e).get!.ccert.isSome = true →
          (node' e).get!.ccert = (node e).get!.ccert) ∧
        ((match (generalizing := false)
          l with | .timeout _ => True | _ => False) →
          (node' e).get!.ccert.isNone = true) ∧
        ((node e).get!.retired = true → (node' e).get!.retired = true) ∧
        ((match (generalizing := false)
          l with | .timeout _ => True | _ => False) →
          (node e).get!.cvote.isSome = true →
            (node' e).get!.retired = true) := by
      intro e
      obtain ⟨he, hn, hnode⟩ := hNH e
      obtain ⟨r0, r1, -, -, -, -, -, -, -, -, -, r11, -⟩ := hnode
      rw [hN' e, ← Dafny.IMap.get_eq_get! _ _ hn]
      by_cases hr : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e
      · obtain ⟨-, -, hc, -, -, hret⟩ := r0 hr
        exact ⟨fun h => (is_some_is_none ⟨h, hc⟩).elim, fun _ => hc,
          fun h => hret.2 (Or.inl h), fun _ h => hret.2 (Or.inr (Or.inl h))⟩
      · have hnt := fun h => hr ⟨Or.inl h, h4⟩
        have hcr := r11 ⟨fun hc => hr ⟨Or.inr (Or.inl hc.1), h4⟩, hr⟩
        have hre := r1 hr
        exact ⟨fun _ => hcr, fun h => absurd h hnt, fun h => by rw
                                                                 [hre]; exact h,
          fun h => absurd h hnt⟩
    have hcom := fun e => committedAt_iff node e (hmem e).2.1
    have hcom' := fun e => committedAt_iff node' e (hmem e).1
    refine ⟨fun ht => ?_, fun hs' => ?_, fun ⟨e, he, hr⟩ => ?_,
        fun ⟨ht, hf⟩ => ?_⟩
    · rw [ccertOf_none_of node'
          (fun w hw => is_some_is_none ⟨(hcom' w).1 hw, (hstep w).2.1 ht⟩)]
      rfl
    · obtain ⟨e1, hc1, hv1⟩ := (ccertOf_is node').2 hs'
      have hx1 := (hcom' e1).1 hc1
      have heq1 := (hstep e1).1 hx1
      have hc1n : CommittedAt node e1 := (hcom e1).2 (by rw [← heq1]; exact hx1)
      have hs : (ccertOf node).isSome = true := (ccertOf_is node).1.2 ⟨e1, hc1n⟩
      obtain ⟨e0, hc0, hv0⟩ := (ccertOf_is node).2 hs
      obtain ⟨hm0, hx0⟩ := hc0
      obtain ⟨hm1, hx1'⟩ := hc1n
      have c0 := hcc dest e0 hd hm0 hx0
      have c1 := hcc dest e1 hd hm1 hx1'
      have hagr := hag e0 e1 ⟨by rw [c0]; rfl, by rw [c1]; rfl⟩
      rw [c0, c1] at hagr
      rw [opt_some_get_bang hs', opt_some_get_bang hs, hv1, hv0, heq1,
          ← Dafny.IMap.get_eq_get! _ _ hm1,
        ← Dafny.IMap.get_eq_get! _ _ hm0]
      exact hagr.symm
    · refine ⟨e, (hmem e).1, ?_⟩
      rw [Dafny.IMap.get_eq_get!] at hr ⊢
      exact (hstep e).2.2.1 hr
    · obtain ⟨⟨e, v⟩, hp⟩ := Set.nonempty_iff_ne_empty.2 hf
      obtain ⟨h, hcv⟩ := hp
      refine ⟨e, (hmem e).1, ?_⟩
      rw [Dafny.IMap.get_eq_get!] at hcv ⊢
      exact (hstep e).2.2.2 ht (by rw [hcv]; rfl)

theorem honestContextStep_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h3 : HonestDest st tr) (h : AbstractSlotMultiview.HonestContextStep
      (interpretPrivateCall pcall0 codec) (aState codec st)
      (aTr pcall0 cparams crypto codec st tr qy)) :
    AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
    have hd : HonestAt st dest := h3
    unfold AbstractSlotMultiview.HonestContextStep at h
    apply h
    apply honestNode_iff_guard.2
    refine ⟨by
        rw [show (aState codec st).nodes.length = st.nodes.length from a3]
        exact hd.1, ?_⟩
    rw [show aState codec st = ProofBuilder.semiInterpretStateExtra codec
        interpretExtra interpretNode st from rfl, a4 dest hd.1, hd.2]
    rfl

theorem transition_node_dest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr) (hpi : PI st)
    (hcs : AbstractSlotMultiview.ContextStep
      (interpretPrivateCall pcall0 codec) (aState codec st)
      (aTr pcall0 cparams crypto codec st tr qy)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      HonestAt st' dest ∧
      interpretNodeAt st'.nodes[dest]!.get! =
        AbstractSlotMultiview.nextNode ((interpretPrivateCall pcall0) codec)
          crypto codec
          (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) dest
          (interpretNodeAt st.nodes[dest]!.get!)
    | .global _ => True := by
  dsimp only
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have hd : HonestAt st dest := h3
    obtain ⟨hon', hmem, hget⟩ :=
      node_map_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy dest h1 trivial hd
    refine ⟨hon', ?_⟩
    obtain ⟨-, a1, -, -, a3, a4⟩ := ast_facts codec st
    set node := st.nodes[dest]!.get! with hnode
    set node' :=
      (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.get!
      with hnode'
    have hwf : (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).abs.flags = flagsOf node' := by
      simp only [aTr, interpretTransition, destFlags, hon', ↓reduceIte, hnode']
    have hwr : (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).abs.retired = decide (RetiredOf node') := by
      simp only [aTr, interpretTransition, DestRetired, hnode']
      exact decide_eq_decide.2 ⟨fun h => h.2.2, fun h => ⟨hon'.1, hon'.2, h⟩⟩
    have hwv : (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).abs.vproof = vproofOf node' := by
      simp only [aTr, interpretTransition, destVproof, hon', ↓reduceIte, hnode']
    have hwe : (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).abs.entered = enteredOfNode node' := by
      simp only [aTr, interpretTransition, destEntered, hon',
          ↓reduceIte, hnode']
    have hwc : (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).abs.ccertReset = (ccertOf node').isNone := by
      simp only [aTr, interpretTransition, destCcertReset, hon',
          ↓reduceIte, hnode']
    have hret : AbstractSlotMultiview.Retiring (aState codec st).time
        (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) ↔
        RetiringStep st ⟨.local_ dest ctx l, abs⟩ := by
      have : (aState codec st).time = st.time := a1
      simp only [AbstractSlotMultiview.Retiring, RetiringStep, aTr, this]
      cases l <;> exact Iff.rfl
    rw [show interpretNodeAt node' = AbstractSlotMultiview.Node.mk
         (vproofOf node') (ccertOf node')
      (flagsOf node') (enteredOfNode node') (decide (RetiredOf node')) from rfl]
    have hab :
        (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).base =
        .local_ dest ctx l := rfl
    simp only [AbstractSlotMultiview.nextNode, hab, ↓reduceIte,
        AbstractSlotMultiview.nextNodeLocal]
    have hda : dest < (aState codec st).nodes.length ∧
        (aState codec st).nodes[dest]!.isSome = true := by
      refine
          ⟨by rw
               [show (aState codec st).nodes.length = st.nodes.length from
                 a3]; exact hd.1, ?_⟩
      rw
        [show aState codec st = ProofBuilder.semiInterpretStateExtra
          codec interpretExtra
        interpretNode st from rfl, a4 dest hd.1, hd.2]
      rfl
    have hgood := good_step_is_early pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs
    obtain ⟨-, hfl⟩ := nextFlags_is pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy dest h1 hqm trivial hd (fun _ => hgood)
    simp only [AbstractSlotMultiview.nextNodeRule, hab]
    by_cases hR : RetiringStep st ⟨.local_ dest ctx l, abs⟩
    · rw [ite_eq_left (hret.2 hR)]
      have hrn := dest_retire_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hR
      have hrc := dest_retire_ccert pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hR hpi hcs
      dsimp only at hrn hrc
      obtain ⟨-, hen, hvp⟩ := hrn
      obtain ⟨-, rc1, rc2, rc3, rc4⟩ := hrc
      simp only [hwr, hwv, hwe, hwc, interpretNodeAt]
      congr 1
      · cases l <;>
        · dsimp only at hvp ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hvp ⊢
          exact hvp
      · split_ifs with hc
        · rcases hc with ha | hne
          · cases l with
            | timeout t => exact Option.isNone_iff_eq_none.1 (rc1 trivial)
            | message c sr m ps => simp at ha
            | interrupt => simp at ha
          · exact Option.isNone_iff_eq_none.1 hne
        · exact rc2 (Option.isSome_iff_ne_none.2 fun h =>
            hc (Or.inr (Option.isNone_iff_eq_none.2 h)))
      · exact hfl.symm
      · cases l <;>
        · dsimp only at hen ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hen ⊢
          exact hen
      · by_cases hr : RetiredOf node'
        · simp [hr]
        · have hr0 : ¬ RetiredOf node := fun h => hr (rc3 h)
          cases l with
          | timeout t =>
            have hf : flagsOf node = ∅ := by
              by_contra hf; exact hr (rc4 ⟨trivial, hf⟩)
            simp [hr, hr0, hf]
          | message c sr m ps => simp [hr, hr0]
          | interrupt => simp [hr, hr0]
    · rw [ite_eq_right (fun h => hR (hret.1 h))]
      have hv := destVproof_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hR
      have hen := destEntered_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hR
      have hcc := dest_ccert_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs hR
      dsimp only at hv hen hcc
      obtain ⟨-, hv⟩ := hv
      obtain ⟨-, hen⟩ := hen
      obtain ⟨-, hcc⟩ := hcc
      have hre : ∀ e, (node' e).get!.retired = (node e).get!.retired := by
        intro e
        obtain ⟨he, hn, hnode⟩ :=
          epoch_stepNode_honest pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3 hgood.2.2.2.1
          hgood.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2
        obtain ⟨-, r1, -⟩ := hnode
        rw [hget e (h1.1 e), ← Dafny.IMap.get_eq_get! _ _ hn]
        exact r1 (fun h => hR h.2)
      have hrr : RetiredOf node' ↔ RetiredOf node := by
        constructor
        · rintro ⟨e, hm, r⟩
          refine ⟨e, (hmem e).2.1, ?_⟩
          rw [Dafny.IMap.get_eq_get!] at r ⊢; rw [← hre]; exact r
        · rintro ⟨e, hm, r⟩
          refine ⟨e, (hmem e).1, ?_⟩
          rw [Dafny.IMap.get_eq_get!] at r ⊢; rw [hre]; exact r
      simp only [interpretNodeAt]
      by_cases hc : (ccertOf node).isNone = true ∧
          AbstractSlotMultiview.CommitReceiveTransitionOk codec
            (interpretPrivateCall pcall0 codec)
              (aState codec st).extra.priv dest
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.checks
      · simp only [hc, and_self, ↓reduceIte]
        congr 1 <;>
        first
        | (rw [hcc]; exact ite_eq_left hc)
        | exact hfl.symm
        | exact decide_eq_decide.2 hrr
      · simp only [hc, ↓reduceIte]
        congr 1 <;>
        first
        | (rw [hcc]; exact ite_eq_right hc)
        | exact hfl.symm
        | exact decide_eq_decide.2 hrr

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0 SlotMultiviewImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
        (AbstractSlotMultiview.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0)
      (AbstractSlotMultiview.nextNode (interpretPrivateCall pcall0 codec) crypto
          codec)
      vx.Tickp (vx.Qyp crypto codec pcall0)
      (AbstractSlotMultiview.HonestContextStep
        (interpretPrivateCall pcall0 codec))
      st tr qy id := by
  intro spec cparams vx h
  obtain ⟨⟨hinv, hpi⟩, hqv, hid, hs, hcs⟩ := h
  have h1 : InvarAt st := hinv
  have hon : HonestAt st id := ⟨hid, hs⟩
  intro n
  have hn : n = st.nodes[id]!.get! := by
    have : st.nodes[id]! = some n := (Option.some_get hs).symm
    rw [this]; rfl
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy hqv
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    obtain ⟨-, hnn⟩ :=
      nodeOf_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy id
      trivial hon
    have hv : (vx.node' crypto codec pcall0) st
        (simRtr pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) id n =
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).nodes[id]!.get! := by
      rw [hnn, hn]; rfl
    show interpretNodeAt ((vx.node' crypto codec pcall0) st
      (simRtr pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) id n) =
        _
    rw [hv, hn]
    by_cases hd : id = dest
    · subst hd
      exact (transition_node_dest pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy h1 hqv hon hpi
          (honestContextStep_at pcall0 cparams crypto codec st _ qy hon hcs)).2
    · exact (transition_node_other pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy id h1 hqm trivial ⟨hon, hd⟩).2

theorem transition_task_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (atask : AbstractSlotMultiview.Task) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0 SlotMultiviewImplementation.context
        (Invar pcall0) Orders.NatNat
      interpretExtra interpretNode (interpretTransition pcall0 cparams) measure_
      (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0)
      (vx.Fair crypto codec pcall0)
        (AbstractSlotMultiview.Fair (interpretPrivateCall pcall0 codec) crypto
          codec)
      (AbstractSlotMultiview.HonestContextStep
        (interpretPrivateCall pcall0 codec)) atask st tr qy := by
  intro spec cparams vx _
  exact Or.inl trivial

end SlotMultiviewRestriction
