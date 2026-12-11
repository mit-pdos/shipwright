import Lib4.LogMultiview.State

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

noncomputable def viewTr {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) : AbstractLogView.Transition P Nonce :=
  let spec :=
    @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
  let vx := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
    codec vx.ctx0 qy tr.base
  let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := brtr, abs := tr.abs }
  let kctx := ProofBuilder.overNatContext0 spec
  let ctx0 : JoinProgram.MapContext View
    LogViewAPI.Context := { iter := [], kctx := kctx }
  let rtr0 := ProofBuilder.wrapTransition crypto codec ctx0 st rtr.base
  let rtrk : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := rtr0, abs := rtr.abs }
  JoinNetwork.transitionAt codec rtrk view

def viewSt {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : AbstractLogView.State P :=
  ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
    ProofBuilder.nodesOverNat st.nodes view⟩

def viewCtx {M1 M2 : Type} (codec : Codec.Bytes (Message M1 M2)) (qy : Query)
    (ctx : LogMultiviewAPI.Context) (view : View) : LogViewAPI.Context :=
  { interrupt := LogMultiviewImplementation.interruptImpl codec qy view ctx,
    unseal_ := LogMultiviewImplementation.unsealImpl qy view ctx.unseal_,
    checkEarlierPrepareCertificate :=
      LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy view }

theorem wrap_honest {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (q : Query) (dest : Nat) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true) :
    ProofBuilder.wrapTransition crypto codec
        ({ iter := [], kctx := ProofBuilder.overNatContext0
            (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
            Nonce) } : Context) st
        (ProofBuilder.restrictTransition LogMultiviewImplementation.context
          crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
            (some q) (.local_ dest c l)) =
      .local_ dest (LogMultiviewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest c l)) q c) l := by
  simp only [ProofBuilder.restrictTransition]
  unfold ProofBuilder.wrapTransition
  dsimp only
  rw [getElem!_pos st.nodes dest hd] at hs
  simp only [hd, dite_true, hs, ite_true]
  cases l <;> rfl

theorem viewTr_shape {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View) :
    let trk := viewTr pcall0 cparams crypto codec st tr qy view
    (match tr.base with
     | .global g => trk.base = .global g
     | .local_ _ _ _ => True) ∧
    (match tr.base, trk.base with
     | .local_ dest _ _, .local_ dest' _ _ => dest' = dest
     | _, _ => True) ∧
    (match tr.base with
     | .local_ dest ctx l =>
       dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
       ∀ q : Query, qy = some q →
         let kctx := viewCtx codec q ctx view
         (match l with
          | .interrupt =>
            (view = 0 → trk.base = .local_ dest kctx .interrupt) ∧
            (view > 0 → trk.base = .global .noop)
          | .timeout time => trk.base = .local_ dest kctx (.timeout time)
          | .message created src msg presigs =>
            let om := codec.dec msg
            (∀ ov, om = some ov → ov.1 = view →
              trk.base = .local_ dest kctx (.message created src msg presigs)) ∧
            (∀ ov, om = some ov → ov.1 + 1 = view → trk.base = .local_ dest
                kctx .interrupt) ∧
            (¬ (∃ ov, om = some ov ∧ (ov.1 = view ∨ ov.1 + 1 = view)) →
              trk.base = .global .noop))
     | .global _ => True) := by
  intro trk
  have htrk : trk = stepTrk pcall0 cparams crypto codec st tr qy view := rfl
  refine ⟨?_, ?_, ?_⟩
  · rcases hb : tr.base with g | ⟨dest, c, l⟩
    · simp only [htrk, stepTrk, JoinNetwork.transitionAt, hb,
        ProofBuilder.restrictTransition,
        ProofBuilder.wrapTransition, JoinNetwork.baseTransitionAt]
    · trivial
  · rcases hb : tr.base with g | ⟨dest, c, l⟩
    · trivial
    · rcases hk : trk.base with g' | ⟨d', c', l'⟩
      · trivial
      · rw [htrk] at hk
        obtain ⟨c0, l0, htb, _⟩ :=
          stepTrk_interrupt pcall0 cparams crypto codec st tr qy view
          d' c' l' hk
        rw [hb] at htb; injection htb with e; exact e.symm
  · rcases hb : tr.base with g | ⟨dest, c, l⟩
    · trivial
    · rintro ⟨hd, hs⟩ q rfl
      have hw := wrap_honest pcall0 cparams crypto codec st q dest c l hd hs
      have hbase : trk.base = JoinNetwork.baseTransitionAt codec
          (.local_ dest (LogMultiviewImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest c l)) q
              c) l) view := by
        rw [htrk]; simp only [stepTrk, JoinNetwork.transitionAt, hb]; rw [hw]
      rw [hbase]
      cases l with
      | interrupt =>
        simp only [JoinNetwork.baseTransitionAt,
          LogMultiviewImplementation.context,
          EnumeratedNetwork.transitionEvent, JoinProgram.setOf_, Dafny.Seq.set_]
        refine ⟨fun h0 => ?_, fun hp => ?_⟩
        · subst h0; simp; rfl
        · have : view ≠ 0 := Nat.pos_iff_ne_zero.mp hp
          simp [this]
      | timeout time => simp only [JoinNetwork.baseTransitionAt]; rfl
      | message created src msg presigs =>
        simp only [JoinNetwork.baseTransitionAt,
          LogMultiviewImplementation.context,
          EnumeratedNetwork.transitionEvent, JoinProgram.setOf_, Dafny.Seq.set_]
        by_cases hn0 : codec.dec msg = none
        · simp [hn0]
        · obtain ⟨ov, hdec⟩ := Option.ne_none_iff_exists'.mp hn0
          simp only [hdec]
          have hlen : [ov.1, ov.1 + 1].length =
              (List.toFinset [ov.1, ov.1 + 1]).card := by
            rw [List.toFinset_card_of_nodup (by simp)]
          simp only [hlen, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false]
          refine ⟨fun ov' he hv => ?_, fun ov' he hv => ?_, fun hn => ?_⟩
          · cases he; simp only [hv, ite_true]; rfl
          · cases he
            have : ¬ ov.1 = view :=
                fun h => by rw [h] at hv; exact Nat.succ_ne_self _ hv
            simp only [this, ite_false]
            simp [← hv]; rfl
          · have h1 : ¬ ov.1 = view := fun h => hn ⟨ov, rfl, .inl h⟩
            have h2 : ¬ view = ov.1 + 1 := fun h => hn ⟨ov, rfl, .inr h.symm⟩
            have h3 : ¬ view = ov.1 := fun h => h1 h.symm
            simp [h1, h2, h3]

theorem stepState_extra_local {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hl : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    (stepState pcall0 cparams crypto codec st tr qy).extra =
      ProofBuilder.treeOverNatVertexExtra
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) crypto codec pcall0 st
        { base := ProofBuilder.restrictTransition
            LogMultiviewImplementation.context crypto codec
              (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
                qy
              tr.base,
          abs := tr.abs } := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at hl; exact absurd hl id
  · unfold stepState ProofBuilder.next
    simp only [hb, ProofBuilder.restrictTransition]
    simp
    rfl

theorem view_key_get {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (m : ExtraState P) (e : m = ProofBuilder.treeOverNatVertexExtra
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) crypto codec pcall0 st
        { base := ProofBuilder.restrictTransition
            LogMultiviewImplementation.context crypto codec
              (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
                qy
              tr.base,
          abs := tr.abs })
    (hm : Dafny.IMap.Mem m view) :
    Dafny.IMap.get m view hm =
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
       | .global .noop => Dafny.IMap.get st.extra view h
       | _ => AbstractLogView.nextBase (pcall0 (JoinProgram.codecAt codec view))
           crypto (JoinProgram.codecAt codec view) (viewSt st view h)
             (viewTr pcall0 cparams crypto codec st tr qy view)) := by
  subst e
  apply Option.some_injective
  rw [← Dafny.IMap.get_eq]
  simp only [ProofBuilder.treeOverNatVertexExtra, h, dite_true,
    ProofBuilder.treeOverNatVertexExtraKey]
  congr 1
  unfold viewTr
  split
  · rename_i heq; simp only [heq]
  · rename_i heq; split
    · rename_i heq'; exact absurd heq' heq
    · rfl

theorem view_extra_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let trk := viewTr pcall0 cparams crypto codec st tr qy view
    let codeck := JoinProgram.codecAt codec view
    ∃ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
      ((match trk.base with | .global .noop => True | _ => False) →
        Dafny.IMap.get st'.extra view h' = Dafny.IMap.get st.extra view h) ∧
      (Dafny.IMap.get st'.extra view h' = Dafny.IMap.get st.extra view h ∨
       Dafny.IMap.get st'.extra view h' =
         AbstractLogView.nextBase (pcall0 codeck) crypto codeck
           (viewSt st view h) trk) ∧
      ((match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
       ¬ (match trk.base with | .global .noop => True | _ => False) →
        Dafny.IMap.get st'.extra view h' =
          AbstractLogView.nextBase (pcall0 codeck) crypto codeck
            (viewSt st view h) trk) := by
  intro st' trk codeck
  have h := h1.1 view
  have h' := (stepState_extra_mem pcall0 cparams crypto codec st tr qy view).2 h
  have key :
      ∀ (m : ExtraState P) (e : st'.extra = m) (hm : Dafny.IMap.Mem m view),
      Dafny.IMap.get st'.extra view h' = Dafny.IMap.get m view hm := by
    intro m e hm; subst e; rfl
  have hk : ∀ (e : st'.extra = _), Dafny.IMap.get st'.extra view h' = _ :=
    fun e => (key _ e ((e ▸ h' : _))).trans
      (view_key_get pcall0 cparams crypto codec st tr qy view h _ rfl _)
  refine ⟨h, h', fun hn => ?_, ?_, fun ⟨hl, hn⟩ => ?_⟩
  · rcases stepState_extra_cases pcall0 cparams crypto codec st tr qy with e | e
    · exact key _ e h
    · rw [hk e]
      revert hn
      rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with (_ | _ | _) | ⟨_, _, _⟩ <;>
        simp
  · rcases stepState_extra_cases pcall0 cparams crypto codec st tr qy with e | e
    · exact .inl (key _ e h)
    · rw [hk e]
      rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with (_ | _ | _) | ⟨_, _, _⟩ <;>
        first | exact .inl rfl | exact .inr rfl
  · rw [hk (stepState_extra_local pcall0 cparams crypto codec st tr qy hl)]
    revert hn
    rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with (_ | _ | _) | ⟨_, _, _⟩ <;>
      first | (intro hn; exact absurd trivial hn) | (intro _; rfl)

theorem stepState_nodes_cases {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    ((match tr.base with | .local_ _ _ _ => False | .global _ => True) →
      (stepState pcall0 cparams crypto codec st tr qy).nodes = st.nodes) ∧
    ((match tr.base with | .local_ _ _ _ => True | .global _ => False) →
      (stepState pcall0 cparams crypto codec st tr qy).nodes =
        ProofBuilder.nextNodes
          ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
              crypto codec pcall0) st
          { base := ProofBuilder.restrictTransition
              LogMultiviewImplementation.context crypto codec
                (childVertex (M1 := M1) (M2 := M2) (P := P)
                    (Nonce := Nonce)).ctx0
                qy tr.base,
            abs := tr.abs }) := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · refine ⟨fun _ => ?_, fun h => absurd h id⟩
    unfold stepState ProofBuilder.next
    simp only [hb, ProofBuilder.restrictTransition]
    split_ifs
    · rfl
    · cases g <;> rfl
  · refine ⟨fun h => absurd h id, fun _ => ?_⟩
    unfold stepState ProofBuilder.next
    simp only [hb, ProofBuilder.restrictTransition]
    simp

theorem view_node_key_get {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (n : Node) (view : View) (h : Dafny.IMap.Mem st.extra view)
    (hn : Dafny.IMap.Mem n view) :
    let n' :=
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
          crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          LogMultiviewImplementation.context crypto
          codec
            (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
            qy tr.base,
        abs := tr.abs } id n
    Dafny.IMap.Mem n' view ∧
    (n' view).get! =
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
       | .global .noop => (n view).get!
       | _ => AbstractLogView.nextNode (pcall0 (JoinProgram.codecAt codec view))
           crypto (JoinProgram.codecAt codec view)
           (viewSt st view h) (viewTr pcall0 cparams crypto codec st tr qy view)
             id
           (n view).get!) := by
  intro n'
  refine ⟨(treeOverNatVertexNode_mem_iff _ _ _ _ _ _ _ _ _).2 ⟨h, hn⟩, ?_⟩
  have e : n' view = some
        (ProofBuilder.treeOverNatVertexNodeKey
          (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
          Nonce) crypto codec pcall0 st
      { base := ProofBuilder.restrictTransition
          LogMultiviewImplementation.context crypto
          codec
            (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
            qy tr.base,
        abs := tr.abs } id (Dafny.IMap.get st.extra view h)
          (Dafny.IMap.get n view hn) view) := by
    have hh : Dafny.IMap.Mem st.extra view ∧ Dafny.IMap.Mem n view := ⟨h, hn⟩
    simp only [n', childVertex, ProofBuilder.treeOverNatVertex,
      ProofBuilder.treeOverNatVertexNode, hh, and_self, dite_true]
  rw [e, Option.get!_some]
  have hg : (n view).get! = Dafny.IMap.get n view hn := by
    rw [Dafny.IMap.get_eq n view hn]; rfl
  rw [hg]
  simp only [ProofBuilder.treeOverNatVertexNodeKey]
  unfold viewTr
  split
  · rename_i heq; simp only [heq]
  · rename_i heq; split
    · rename_i heq'; exact absurd heq' heq
    · rfl

theorem view_node_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let trk := viewTr pcall0 cparams crypto codec st tr qy view
    let codeck := JoinProgram.codecAt codec view
    ∃ h : Dafny.IMap.Mem st.extra view,
      id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! view ∧
        Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
      (¬
        (match trk.base with | .local_ dest _ _ => dest =
                              id | .global _ => False) →
        (st'.nodes[id]!.get! view).get! = (st.nodes[id]!.get! view).get!) ∧
      ((match trk.base with | .local_ dest _ _ => dest =
                             id | .global _ => False) →
        (st'.nodes[id]!.get! view).get! =
          AbstractLogView.nextNodeLocal (pcall0 codeck) crypto codeck
            (viewSt st view h) trk id (st.nodes[id]!.get! view).get!) := by
  intro st' trk codeck
  have h := h1.1 view
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have hnv : Dafny.IMap.Mem n view := by
    have := h1.2.1 id view h2; rwa [hn] at this
  obtain ⟨hG, hL⟩ := stepState_nodes_cases pcall0 cparams crypto codec st tr qy
  refine ⟨h, by rw [hlen]; exact h2.1, by rw [hsome id h2.1]; exact h2.2, by rw
                                                                              [hn]; exact hnv,
    ?_⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have e : st'.nodes = st.nodes := hG (by rw [hb]; trivial)
    have htk : trk.base = .global g := by
      have := (viewTr_shape pcall0 cparams crypto codec st tr qy view).1
      rw [hb] at this; exact this
    simp only [e, htk]
    refine ⟨by rw [hn]; exact hnv, fun _ => trivial, fun hf => hf.elim⟩
  · have e : st'.nodes = _ := hL (by rw [hb]; trivial)
    have hn' : st'.nodes[id]! = _ := e ▸ nextNodes_some   _ _ _ id n hn
    obtain ⟨hm', hk⟩ :=
        view_node_key_get pcall0 cparams crypto codec st tr qy id n view h hnv
    simp only [hn', hn, Option.get!_some]
    refine ⟨hm', fun hne => ?_, fun he => ?_⟩
    · rw [hk]
      simp only [AbstractLogView.nextNode]
      revert hne
      show ¬ (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => dest = id | .global _ => False) → _
      rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with
        (_ | _ | _) | ⟨d', _, _⟩
      all_goals intro hne
      all_goals simp only [ite_false]
      have : ¬ id = d' := fun h => hne h.symm
      simp [this]
    · rw [hk]
      simp only [AbstractLogView.nextNode]
      revert he
      show (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => dest = id | .global _ => False) → _
      rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with
        (_ | _ | _) | ⟨d', _, _⟩
      all_goals intro he
      · exact he.elim
      · exact he.elim
      · exact he.elim
      · simp only [he.symm, ↓reduceIte]; rfl

def TimingNodeStepAt {P : Type} (st st' : State P) (dest id : NodeID)
    (view : View) (h : Dafny.IMap.Mem st.extra view) : Prop :=
  let node := (st.nodes[id]!.get! view).get!
  let node' := (st'.nodes[id]!.get! view).get!
  node'.time ≤ st.time ∧
  (node.vcproof.isSome = true → node'.vcproof = node.vcproof ∧
      node'.start = node.start) ∧
  (node.vcsent = true → node'.vcsent = true) ∧
  (node'.vcsent = true → node'.vcproof.isSome = true) ∧
  (node'.vccert.isSome = true → node'.vcsent = true ∨
      node.vccert.isSome = true) ∧
  (node'.vcsent = true ∧ ¬ node.vcsent = true → id = dest ∧
    ((node.vcproof.isSome = true ∧ node.start + viewDuration st
     view h < st.time) ∨ AbstractLogView.ExistsViewChangeSent
       (ProofBuilder.nodesOverNat st.nodes view)))

theorem voteProofNext_keep {Private Nonce : Type} (node : AbstractLogView.Node)
    (tr : AbstractLogView.Transition Private Nonce)
    (h : node.vcproof.isSome = true) :
    AbstractLogView.voteProofNext node tr = node.vcproof := by
  unfold AbstractLogView.voteProofNext AbstractLogView.voteProofWake
  rcases tr.base with g | ⟨d, c, l⟩
  · rfl
  · simp [h]

theorem view_node_local_facts {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce)
    (codeck : Codec.Bytes (LogMultiviewImplementation.Message2 M1 M2))
    (stk : AbstractLogView.State P) (trk : AbstractLogView.Transition P Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (h1 : match trk.base with | .local_ dest _ _ => id =
                               dest | .global _ => False)
    (h2 : id < stk.nodes.length ∧ stk.nodes[id]! = some node) :
    let node' := AbstractLogView.nextNodeLocal (pcall0 codeck) crypto codeck
      stk trk id node
    let duration :=
      ProtocolDefinitions.duration (duration0 := stk.extra.params.duration0)
      (size := stk.nodes.length) (view := stk.extra.params.view)
    node'.time ≥ node.time ∧
    (node.time ≤ stk.time → node'.time ≤ stk.time) ∧
    (node.vcproof.isSome = true → node'.vcproof = node.vcproof ∧
        node'.start = node.start) ∧
    (node'.vcproof.isNone = true → node.vcproof.isNone = true) ∧
    (node.vcproof.isNone = true ∧ node'.vcproof.isSome = true →
        node'.start = node'.time) ∧
    (node.vcsent = true → node'.vcsent = true) ∧
    (node'.vccert.isSome = true → node'.vcsent = true ∨
        node.vccert.isSome = true) ∧
    (node'.vcsent = true → node.vcsent = true ∨
      AbstractLogView.NodeFirstSendOk stk trk ∨
      (AbstractLogView.NodeEarlySendOk stk trk ∧ node'.vcproof.isSome = true)) ∧
    (AbstractLogView.NodeFirstSendOk stk trk → node.vcproof.isSome = true ∧
      (match trk.base with
       | .local_ _ _ (.timeout time) => node.start + duration < time ∧
           time ≤ stk.time
       | _ => False)) ∧
    (AbstractLogView.NodeEarlySendOk stk trk →
        AbstractLogView.ExistsViewChangeSent stk.nodes) ∧
    (match trk.base with
     | .local_ dest ctx _ =>
       node'.nvrecv = (node.nvrecv || decide
            (AbstractLogView.NewViewReceiveTransitionOk codeck
            (pcall0 codeck) stk.extra dest
            (EnumeratedNetwork.transitionEvent crypto trk.base)
              (LogViewAPI.checkViewProof ctx.unseal_)
            ctx.checkEarlierPrepareCertificate))
     | .global _ => False) := by
  intro node' duration
  have hnode' : node' = AbstractLogView.nextNodeLocal (pcall0 codeck) crypto
      codeck stk trk id node := rfl
  rcases hb : trk.base with g | ⟨dest, ctx, l⟩
  · rw [hb] at h1; exact h1.elim
  · rw [hb] at h1
    subst h1
    have hvp := voteProofNext_keep (Private := P) node trk
    simp only [hnode', AbstractLogView.nextNodeLocal, hb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases l <;> simp only [ge_iff_le, le_refl]
      split_ifs with hc
      · exact Nat.le_of_lt hc.1
      · exact le_refl _
    · intro ht; cases l <;> simp only [ht]
      split_ifs with hc
      · exact hc.2
      · exact ht
    · intro hs
      have hn : node.vcproof ≠ none := by intro e; simp [e] at hs
      simp [hvp hs, hn]
    · intro hn; by_contra hc
      simp only [Bool.not_eq_true, Option.isNone_eq_false_iff] at hc
      rw [hvp hc] at hn; simp only [Option.isNone_iff_eq_none]
                      at hn; simp [hn] at hc
    · rintro ⟨hn, hs'⟩; simp only [hn, hs', and_self, ↓reduceIte]
    · intro hs; simp [hs]
    · intro hc
      by_cases hs : node.vcsent = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        by_cases hf : AbstractLogView.NodeFirstSendOk stk trk ∨
            (AbstractLogView.NodeEarlySendOk stk trk ∧
              (AbstractLogView.voteProofNext node trk).isSome = true)
        · left; simp only [decide_eq_true_eq]; exact .inr hf
        · right; simp only [hf, ↓reduceIte] at hc; exact hc
    · intro hs
      simp only [decide_eq_true_eq] at hs
      exact hs
    · intro hf
      have hf' := hf
      rw [AbstractLogView.nodeFirstSendOk_old] at hf'
      rw [hb] at hf'
      cases l with
      | timeout time =>
        obtain ⟨_, _, h3⟩ := hf'
        rw [h2.2, Option.get!_some] at h3
        exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.2⟩
      | _ => exact hf'.elim
    · intro he
      have he' := he
      rw [AbstractLogView.nodeEarlySendOk_old] at he'
      rw [hb] at he'
      cases l with
      | message _ _ _ _ => exact he'.2.2.2.1
      | _ => exact he'.elim
    · simp

theorem view_majority_monotone
    (nodes1 nodes2 : List (Option AbstractLogView.Node))
    (h1 : nodes1.length = nodes2.length)
    (h2 : ∀ i : NodeID, i < nodes1.length → nodes1[i]!.isSome =
        nodes2[i]!.isSome)
    (h3 : ∀ i : NodeID, i < nodes1.length ∧ nodes1[i]!.isSome = true →
      nodes1[i]!.get!.vcsent = true → nodes2[i]!.get!.vcsent = true) :
    AbstractLogView.MajorityViewChangeSent nodes1 →
      AbstractLogView.MajorityViewChangeSent nodes2 := by
  intro hm
  have hs : AbstractLogView.seqHonest nodes1 =
      AbstractLogView.seqHonest nodes2 := by
    apply List.ext_getElem
    · simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi1 hi2
      have hi : i < nodes1.length := by
        simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using hi1
      simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes,
          List.getElem_map]
      have := h2 i hi
      rwa [getElem!_pos nodes1 i hi, getElem!_pos nodes2 i (h1 ▸ hi)] at this
  have hsub : Partition.sub_ (AbstractLogView.nodesViewChangeSent nodes1)
      (AbstractLogView.nodesViewChangeSent nodes2) = true := by
    rw [Partition.sub_iff]
    refine
        ⟨by simp [AbstractLogView.nodesViewChangeSent, h1],
             fun i hi hi' hv => ?_⟩
    have hi1 : i <
        nodes1.length := by simpa [AbstractLogView.nodesViewChangeSent] using hi
    simp only [AbstractLogView.nodesViewChangeSent, Dafny.Seq.getElem_gen,
      Fin.getElem_fin, Bool.and_eq_true] at hv ⊢
    have e2 := h2 i hi1
    have e3 := h3 i ⟨hi1, by rw [getElem!_pos nodes1 i hi1]; exact hv.1⟩
    rw [getElem!_pos nodes1 i hi1, getElem!_pos nodes2 i (h1 ▸ hi1)] at e2 e3
    exact ⟨e2 ▸ hv.1, e3 hv.2⟩
  unfold AbstractLogView.MajorityViewChangeSent at hm ⊢
  rw [← hs]
  exact Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ hsub) hm

theorem view_nodes_after {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)
    (h2 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h3 : let trk := viewTr pcall0 cparams crypto codec st tr qy view
          match trk.base with | .local_ _ _ _ => True | .global _ => False) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let trk := viewTr pcall0 cparams crypto codec st tr qy view
    let codeck := JoinProgram.codecAt codec view
    match tr.base with
    | .local_ dest _ _ =>
      ∃ h : Dafny.IMap.Mem st.extra view,
        Dafny.IMap.Mem st.nodes[dest]!.get! view ∧
        (match trk.base with | .local_ dest' _ _ => dest' =
                              dest | .global _ => False) ∧
        (let stk := viewSt st view h
         ProofBuilder.nodesOverNat st'.nodes view = stk.nodes.set dest (some
             (AbstractLogView.nextNodeLocal (pcall0 codeck) crypto
             codeck stk trk dest (st.nodes[dest]!.get! view).get!)))
    | .global _ => False := by
  intro st' trk codeck
  have h := h1.1 view
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h2; exact h2.elim
  · rw [hb] at h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
    have hnv : Dafny.IMap.Mem n view := by
      have := h1.2.1 dest view h2; rwa [hn] at this
    have hdd :
        match trk.base with | .local_ dest' _ _ =>
                               dest' = dest | .global _ => False := by
      have := (viewTr_shape pcall0 cparams crypto codec st tr qy view).2.1
      rw [hb] at this
      revert this h3
      show (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
          | .local_ _ _ _ => True | .global _ => False) → _
      rcases (viewTr pcall0 cparams crypto codec st tr qy
          view).base with g | ⟨d', _, _⟩
      · intro h3; exact h3.elim
      · intro _ this; exact this
    refine ⟨h, by rw [hn]; exact hnv, hdd, ?_⟩
    obtain ⟨_, hL⟩ := stepState_nodes_cases pcall0 cparams crypto codec st tr qy
    have e : st'.nodes = _ := hL (by rw [hb]; trivial)
    obtain ⟨_, _, hlen, _⟩ :=
        stepState_nodes pcall0 cparams crypto codec st tr qy
    apply List.ext_getElem
    · simp only [ProofBuilder.nodesOverNat, viewSt, Dafny.Seq.length_gen,
          List.length_set]
      exact hlen
    · intro i hi hi'
      have hil : i < st.nodes.length := by
        have := hi
        simp only [ProofBuilder.nodesOverNat, Dafny.Seq.length_gen] at this
        rw [← hlen]; exact this
      rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hi', nodesOverNat_bang]
      simp only [viewSt]
      have hil' : ∀ x, i <
          ((ProofBuilder.nodesOverNat st.nodes view).set dest x).length := by
        intro x; simpa [ProofBuilder.nodesOverNat] using hil
      have hil'' : i < (ProofBuilder.nodesOverNat st.nodes view).length := by
        simpa [ProofBuilder.nodesOverNat] using hil
      rw [getElem!_pos (List.set _ _ _) i (hil' _), List.getElem_set,
          ← getElem!_pos _ i hil'', nodesOverNat_bang]
      obtain ⟨_, _, _, hsome⟩ :=
          stepState_nodes pcall0 cparams crypto codec st tr qy
      rcases hm : st.nodes[i]! with _ | m
      · have hne : ¬ dest = i := by rintro rfl; rw [hn] at hm; cases hm
        have hn' : st'.nodes[i]! = none := by
          have := hsome i hil
          rw [hm] at this
          simpa using this
        simp only [hn', hne, ↓reduceIte]
      · have hmv : Dafny.IMap.Mem m view := by
          have := h1.2.1 i view ⟨hil, by rw [hm]; rfl⟩; rwa [hm] at this
        have hn' : st'.nodes[i]! = _ := e ▸ nextNodes_some   _ _ _ i m hm
        obtain ⟨hm', hk⟩ := view_node_key_get pcall0 cparams crypto codec st tr
            qy i m view h hmv
        simp only [hn', hm', dite_true]
        have hg : ∀ (x : Node) (hx : Dafny.IMap.Mem x view),
            Dafny.IMap.get x view hx = (x view).get! := by
          intro x hx; rw [Dafny.IMap.get_eq x view hx]; rfl
        rw [hg, hk]
        simp only [hmv, dite_true, hg]
        revert hdd
        show (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
          | .local_ dest' _ _ => dest' = dest | .global _ => False) → _
        simp only [AbstractLogView.nextNode]
        rcases (viewTr pcall0 cparams crypto codec st tr qy
            view).base with g | ⟨d', _, _⟩
        · intro hf; exact hf.elim
        · intro hd'
          subst hd'
          by_cases hdi : d' = i
          · subst hdi
            rw [hn] at hm; cases hm
            simp only [↓reduceIte, hn, Option.get!_some]; rfl
          · have hid : ¬ i = d' := fun h => hdi h.symm
            simp only [hid, hdi, ↓reduceIte]

theorem timing_node_step_local {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : TimingInvar st)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (id : NodeID) (view : View)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    TimingNodeStepAt st (stepState pcall0 cparams crypto codec st tr qy) dest id
      view (h1.1 view) := by
  obtain ⟨h, _, _, hm, hm', hne, heq⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
  have hclock := h2.1 id view ⟨hid.1, hid.2, hm⟩
  have hstart := h2.2.1 id view
  unfold TimingNodeStepAt
  by_cases hk :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  · have e := heq hk
    have hsh := (viewTr_shape pcall0 cparams crypto codec st tr qy view).2.1
    rw [hb] at hsh
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hid.2
    have hnv : Dafny.IMap.Mem n view := by rw [hn] at hm; exact hm
    have hstk : (viewSt st view h).nodes[id]! =
        some ((st.nodes[id]!.get! view).get!) := by
      simp only [viewSt]
      rw [nodesOverNat_bang, hn]
      simp only [hnv, dite_true, Option.get!_some]
      rw [Dafny.IMap.get_eq n view hnv]; rfl
    have hlen : id < (viewSt st view h).nodes.length := by
      simp [viewSt, ProofBuilder.nodesOverNat, hid.1]
    obtain ⟨_, hT, hP, _, _, hS, hC, hV, hF, hE, _⟩ :=
      view_node_local_facts pcall0 crypto
      (JoinProgram.codecAt codec view) (viewSt st view h)
      (viewTr pcall0 cparams crypto codec st tr qy view) id
        ((st.nodes[id]!.get! view).get!)
      (by revert hk; rcases
           (viewTr pcall0 cparams crypto codec st tr qy view).base with
            g | ⟨d', _, _⟩
          · intro hk; exact hk.elim
          · intro hk; exact hk.symm)
      ⟨hlen, hstk⟩
    have hdest : id = dest := by
      revert hk hsh
      rcases (viewTr pcall0 cparams crypto codec st tr qy
          view).base with g | ⟨d', _, _⟩
      · intro hk; exact hk.elim
      · intro hk hsh; exact hk ▸ hsh
    rw [e]
    have hdur : viewDuration st view h = ProtocolDefinitions.duration
        (duration0 := (viewSt st view h).extra.params.duration0)
        (size := (viewSt st view h).nodes.length)
          (view := (viewSt st view h).extra.params.view) := by
      simp [viewDuration, viewSt, ProofBuilder.nodesOverNat]
    refine ⟨hT hclock, hP, hS, fun hs' => ?_, hC, fun ⟨hs', hns⟩ => ⟨hdest, ?_⟩⟩
    · rcases hV hs' with hs | hf | ⟨_, hp⟩
      · have := hstart ⟨hid.1, hid.2, hm, hs⟩
        rw [(hP this).1]; exact this
      · have := (hF hf).1
        rw [(hP this).1]; exact this
      · exact hp
    · rcases hV hs' with hs | hf | ⟨he, _⟩
      · exact absurd hs hns
      · left
        obtain ⟨hp, ht⟩ := hF hf
        refine ⟨hp, ?_⟩
        rw [hdur]
        revert ht
        rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with
          g | ⟨d', _, l'⟩
        · intro ht; exact ht.elim
        · cases l' with
          | timeout time =>
            intro ht
            exact Nat.lt_of_lt_of_le ht.1 ht.2
          | _ => intro ht; exact ht.elim
      · right; exact hE he
  · have e := hne hk
    rw [e]
    exact ⟨hclock, fun _ => ⟨rfl, rfl⟩, fun x => x, fun hs => hstart
      ⟨hid.1, hid.2, hm, hs⟩, fun hc => .inr hc, fun ⟨a, b⟩ => absurd a b⟩

theorem stepState_time {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    (stepState pcall0 cparams crypto codec st tr qy).time = st.time ∨
    (tr.base = .global .tick ∧
      (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp st ∧
      (stepState pcall0 cparams crypto codec st tr qy).time = st.time + 1) := by
  unfold stepState ProofBuilder.next
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [ProofBuilder.restrictTransition]
    cases g
    · simp
    · by_cases ht :
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp st
      · right; simp [ht]
      · left; simp [ht]
    · simp
  · simp only [ProofBuilder.restrictTransition]
    simp

theorem nextExtra_vdeadline {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (st : AbstractLogView.State Pr) (tr : AbstractLogView.Transition Pr Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hg : tr.base = .global g) :
    (AbstractLogView.nextBase (pcall codec) crypto codec st tr).vdeadline =
      st.extra.vdeadline := by
  rw [AbstractLogView.nextBase_old]
  simp only [hg]
  simp only [AbstractLogView.nextExtra, hg]
  simp

theorem exists_voteAt {P : Type} (st : State P)
    (view : View) (h : AbstractLogView.ExistsViewChangeSent
        (ProofBuilder.nodesOverNat st.nodes view)) :
    ∃ k : NodeID, k < st.nodes.length ∧ st.nodes[k]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[k]!.get! view ∧
        (st.nodes[k]!.get! view).get!.vcsent = true := by
  obtain ⟨k, hk, hv⟩ := (Partition.count1 _).1 h
  have hkl : k < st.nodes.length := by
    simpa [AbstractLogView.nodesViewChangeSent, ProofBuilder.nodesOverNat]
        using hk
  simp only [AbstractLogView.nodesViewChangeSent, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true] at hv
  have hb := nodesOverNat_bang st.nodes view k
  rw [getElem!_pos _ k (by simpa [ProofBuilder.nodesOverNat] using hkl)] at hb
  rw [hb] at hv
  rcases hm : st.nodes[k]! with _ | m
  · rw [hm] at hv; simp at hv
  · rw [hm] at hv
    by_cases hmv : Dafny.IMap.Mem m view
    · simp only [hmv, dite_true, Option.get!_some] at hv
      refine ⟨k, hkl, by rw [hm]; rfl, by rw [hm]; exact hmv, ?_⟩
      rw [hm, Option.get!_some, Dafny.IMap.get_eq m view hmv]; exact hv.2
    · simp [hmv] at hv

theorem nextViewDeadline_ok {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (vs : Bool) (dest : Nat) (ctx : LogViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hloc : trk.base = .local_ dest ctx l)
    (N : List (Option AbstractLogView.Node))
    (hN : N = (if dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true
      then stk.nodes.set dest (some
            (AbstractLogView.nextNodeLocal (pcall codec) crypto
            codec stk trk dest stk.nodes[dest]!.get!))
      else stk.nodes)) (hold : stk.extra.vdeadline.isSome = true →
      stk.time ≤ stk.extra.vdeadline.get! + 1 ∧
      stk.extra.vdeadline.get! ≤ stk.time + (stk.delay + 1) + (stk.delay + 1))
    (hmono : AbstractLogView.MajorityViewChangeSent stk.nodes →
      AbstractLogView.MajorityViewChangeSent N) :
    let d := AbstractLogView.nextViewDeadline (pcall codec) crypto codec
      stk trk vs
    d.isSome = true →
      stk.time ≤ d.get! + 1 ∧ d.get! ≤ stk.time + (stk.delay + 1) +
        (stk.delay + 1) ∧
      AbstractLogView.MajorityViewChangeSent N := by
  intro d hd
  have hdd : d = AbstractLogView.nextViewDeadline (pcall codec) crypto codec stk
      trk vs := rfl
  simp only [AbstractLogView.nextViewDeadline, hloc, ifHonest_eq_ite_get!]
      at hdd
  rw [← hN] at hdd
  generalize AbstractLogView.MajorityViewChangeSent stk.nodes = m at hdd hmono
  generalize AbstractLogView.MajorityViewChangeSent N = m' at hdd hmono ⊢
  generalize AbstractLogView.AllNewViewDelivered N = nv at hdd
  clear_value d
  unfold AbstractLogView.ValidAcquireDeadline at hdd
  unfold Time at *
  by_cases c1 : nv
  · rw [ite_eq_left c1] at hdd; subst hdd; exact absurd hd (by simp)
  rw [ite_eq_right c1] at hdd
  by_cases c2 : stk.stable = true ∧ vs = true ∧ m ∧
      stk.extra.vdeadline.isSome = true
  · rw [ite_eq_left c2] at hdd; subst hdd
    have := hold c2.2.2.2
    refine ⟨?_, ?_, hmono c2.2.2.1⟩ <;> simp only [Option.get!_some] <;>
        split_ifs <;> omega
  rw [ite_eq_right c2] at hdd
  by_cases c3 : stk.stable = true ∧ vs = true ∧ ¬m ∧ m'
  · rw [ite_eq_left c3] at hdd; subst hdd
    refine ⟨?_, ?_, c3.2.2.2⟩ <;> simp only [Option.get!_some] <;>
        split_ifs <;> omega
  rw [ite_eq_right c3] at hdd
  by_cases c4 : ¬m'
  · rw [ite_eq_left c4] at hdd; subst hdd; exact absurd hd (by simp)
  rw [ite_eq_right c4] at hdd
  have hm' : m' := not_not.mp c4
  by_cases c5 : trk.abs.vdeadline.isSome = true
  · rw [ite_eq_left c5] at hdd; subst hdd
    rcases hv : stk.extra.vdeadline with _ | dl <;>
      simp only [hv, Option.isSome_none, Option.isSome_some, Option.get!_some,
        Bool.false_eq_true, false_and, true_and, ↓reduceIte, IsEmpty.forall_iff,
        true_implies] at hold ⊢ <;>
      refine ⟨?_, ?_, hm'⟩ <;> split_ifs <;>
                          (try simp only [Option.get!_some]) <;> omega
  · rw [ite_eq_right c5] at hdd; subst hdd; exact absurd hd c5

theorem viewDuration_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    viewDuration (stepState pcall0 cparams crypto codec st tr qy) view h' =
      viewDuration st view h := by
  have hp := (view_step_frozen pcall0 cparams crypto codec st tr qy view h h').1
  obtain ⟨_, _, hlen, _⟩ := stepState_nodes pcall0 cparams crypto codec st tr qy
  simp only [viewDuration, hp, hlen]

theorem nextBase_vdeadline {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr)
    (trk : AbstractLogView.Transition Pr Nonce) :
    (AbstractLogView.nextBase (pcall codec) crypto codec stk trk).vdeadline =
      stk.extra.vdeadline ∨
    ∃ (d : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
      (vs : Bool), trk.base = .local_ d ctx l ∧
        (d < stk.nodes.length ∧ stk.nodes[d]!.isSome = true) ∧
      (AbstractLogView.nextBase (pcall codec) crypto codec stk trk).vdeadline =
        AbstractLogView.nextViewDeadline (pcall codec) crypto codec stk
          trk vs := by
  rcases hb : trk.base with g | ⟨d, ctx, l⟩
  · exact .inl (nextExtra_vdeadline pcall crypto codec stk trk g hb)
  · rw [AbstractLogView.nextBase_old]
    simp only [hb]
    split_ifs with hg
    · right
      refine ⟨d, ctx, l, ?vs, rfl, hg, ?h⟩
      case h =>
        unfold AbstractLogView.nextExtra
        simp only [hb]
        rfl
    · exact .inl rfl

theorem view_deadline_local {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : TimingInvar st)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest c l) (view : View) :
    ViewDeadlineOkAt (stepState pcall0 cparams crypto codec st tr qy) view := by
  intro h'
  have h := h1.1 view
  obtain ⟨_, hdel, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have htime :
      (stepState pcall0 cparams crypto codec st tr qy).time = st.time := by
    rcases stepState_time pcall0 cparams crypto codec st tr
        qy with e | ⟨e, _, _⟩
    · exact e
    · rw [hb] at e; cases e
  have hold := h2.2.2.2.2 view h
  have hmono : AbstractLogView.MajorityViewChangeSent
      (ProofBuilder.nodesOverNat st.nodes view) →
      AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.nodesOverNat
            (stepState pcall0 cparams crypto codec st tr qy).nodes view) := by
    apply view_majority_monotone
    · simp [ProofBuilder.nodesOverNat, hlen]
    · intro i hi
      have hi' :
          i < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hi
      rw [(nodesOverNat_honest st h1.2.1 view i).2 hi',
        (nodesOverNat_honest _
          (stepState_facts pcall0 cparams crypto codec st tr qy h1).1.2.1
          view i).2 (by rw [hlen]; exact hi'), hsome i hi']
    · intro i ⟨hi, hs⟩ hv
      have hi' :
          i < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hi
      have hs' : st.nodes[i]!.isSome = true := by
        rw [← (nodesOverNat_honest st h1.2.1 view i).2 hi']; exact hs
      have hst :=
        timing_node_step_local pcall0 cparams crypto codec st tr qy h1 h2
        dest c l hb i view ⟨hi', hs'⟩
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs'
      have hnv : Dafny.IMap.Mem n view := by
        have := h1.2.1 i view ⟨hi', hs'⟩; rwa [hn] at this
      have hs2 :
          (stepState pcall0 cparams crypto codec st tr qy).nodes[i]!.isSome =
          true := by rw [hsome i hi']; exact hs'
      obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs2
      have hnv' : Dafny.IMap.Mem n' view := by
        have :=
          (stepState_facts pcall0 cparams crypto codec st tr qy h1).1.2.1 i view
          ⟨by rw [hlen]; exact hi', hs2⟩
        rwa [hn'] at this
      rw [nodesOverNat_bang, hn] at hv
      rw [nodesOverNat_bang, hn']
      simp only [hnv, hnv', dite_true, Option.get!_some] at hv ⊢
      have hc := hst.2.2.1
      simp only [hn, hn', Option.get!_some] at hc
      rw [Dafny.IMap.get_eq n view hnv, Dafny.IMap.get_eq n' view hnv'] at hc
      exact hc hv
  rcases view_extra_step pcall0 cparams crypto codec st tr qy view
      h1 with ⟨h0, h0', _, hcase, _⟩
  rcases hcase with e | e
  · rw [e, htime, hdel]
    intro hd
    obtain ⟨a, b, m⟩ := hold hd
    exact ⟨a, b, hmono m⟩
  · rw [e, htime, hdel]
    rcases nextBase_vdeadline pcall0 crypto (JoinProgram.codecAt codec view)
        (viewSt st view h0)
        (viewTr pcall0 cparams crypto codec st tr qy view) with e2 | ⟨d', ctx', l', vs,
        hk, ⟨hd', hds'⟩, e2⟩
    · rw [e2]
      intro hd
      obtain ⟨a, b, m⟩ := hold hd
      exact ⟨a, b, hmono m⟩
    · rw [e2]
      have hsh := (viewTr_shape pcall0 cparams crypto codec st tr qy view).2.1
      rw [hb, hk] at hsh
      subst hsh
      have hlen0 : (viewSt st view h0).nodes.length = st.nodes.length := by
        simp [viewSt, ProofBuilder.nodesOverNat]
      have hd0 : d' < st.nodes.length := hlen0 ▸ hd'
      have hds0 : st.nodes[d']!.isSome = true := by
        rw [← (nodesOverNat_honest st h1.2.1 view d').2 hd0]; exact hds'
      have hna := view_nodes_after pcall0 cparams crypto codec st tr qy view h1
        (by rw [hb]; exact ⟨hd0, hds0⟩) (by show match (viewTr pcall0 cparams
                                             crypto codec st tr
          qy view).base with | .local_ _ _ _ =>
                                             True | .global _ =>
                                                     False; rw [hk]; trivial)
      rw [hb] at hna
      obtain ⟨_, hmd, _, hset⟩ := hna
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hds0
      have hnv : Dafny.IMap.Mem n view := by rw [hn] at hmd; exact hmd
      have hstk : (viewSt st view h0).nodes[d']!.get! =
          (st.nodes[d']!.get! view).get! := by
        simp only [viewSt]
        rw [nodesOverNat_bang, hn]
        simp only [hnv, dite_true, Option.get!_some]
        rw [Dafny.IMap.get_eq n view hnv]; rfl
      have hN : ProofBuilder.nodesOverNat
          (stepState pcall0 cparams crypto codec st tr qy).nodes view
          = (if d' < (viewSt st view h0).nodes.length ∧
            (viewSt st view h0).nodes[d']!.isSome = true
            then (viewSt st view h0).nodes.set d' (some
                  (AbstractLogView.nextNodeLocal
                  (pcall0 (JoinProgram.codecAt codec view)) crypto
              (JoinProgram.codecAt codec view) (viewSt st view h0)
              (viewTr pcall0 cparams crypto codec st tr qy view) d'
              (viewSt st view h0).nodes[d']!.get!))
            else (viewSt st view h0).nodes) := by
        have hc : d' < (viewSt st view h0).nodes.length ∧
            (viewSt st view h0).nodes[d']!.isSome = true := ⟨hd', hds'⟩
        simp only [hc, and_self, ↓reduceIte]
        rw [hstk]; exact hset
      have := nextViewDeadline_ok pcall0 crypto (JoinProgram.codecAt codec view)
        (viewSt st view h0)
        (viewTr pcall0 cparams crypto codec st tr qy view) vs d' ctx' l' hk _ hN
        (fun hd => (hold hd).imp_right And.left) hmono
      exact this

theorem timingInvar_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : TimingInvar st) :
    TimingInvar (stepState pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨_, hdel, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  have hon :
      ∀ id, id < (stepState pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.isSome =
        true →
      id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    rintro id ⟨a, b⟩
    rw [hlen] at a
    exact ⟨a, by rw [← hsome id a]; exact b⟩
  obtain ⟨hG, _⟩ := stepState_nodes_cases pcall0 cparams crypto codec st tr qy
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  ·
    have e :
        (stepState pcall0 cparams crypto codec st tr qy).nodes = st.nodes :=
      hG (by rw [hb]; trivial)
    have htime :
        st.time ≤ (stepState pcall0 cparams crypto codec st tr qy).time := by
      rcases stepState_time pcall0 cparams crypto codec st tr
          qy with e | ⟨_, _, e⟩
      · rw [e]
      · rw [e]; exact Nat.le_succ _
    have hvd : ∀ view (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem
            (stepState pcall0 cparams crypto codec st tr qy).extra view),
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          view h').vdeadline = (Dafny.IMap.get st.extra view h).vdeadline := by
      intro view h h'
      obtain ⟨h0, h0', _, hcase, _⟩ :=
          view_extra_step pcall0 cparams crypto codec st tr qy view h1
      have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy view).1
      rw [hb] at hg
      rcases hcase with e | e
      · rw [e]
      · rw [e]; exact nextExtra_vdeadline _ _ _ _ _ g hg
    refine ⟨fun id view hh => ?_, fun id view hh => ?_, fun id view hh => ?_,
      fun id view h' hh => ?_, fun view h' hd => ?_⟩
    · rw [e] at hh ⊢
      exact Nat.le_trans (h2.1 id view hh) htime
    · rw [e] at hh ⊢; exact h2.2.1 id view hh
    · rw [e] at hh ⊢; exact h2.2.2.1 id view hh
    · rw [e] at hh
      obtain ⟨j, hj⟩ := h2.2.2.2.1 id view (h1.1 view) hh
      refine ⟨j, ?_⟩
      unfold NodeTimerExpiredAt at hj ⊢
      rw [e, viewDuration_step pcall0 cparams crypto codec st tr qy view
          (h1.1 view) h']
      exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1,
          Nat.lt_of_lt_of_le hj.2.2.2.2 htime⟩
    · rw [hvd view (h1.1 view) h'] at hd ⊢
      obtain ⟨a, b, m⟩ := h2.2.2.2.2 view (h1.1 view) hd
      rw [e, hdel]
      rcases stepState_time pcall0 cparams crypto codec st tr
          qy with et | ⟨eg, htick, et⟩
      · rw [et]; exact ⟨a, b, m⟩
      · rw [et]
        have ht := (htick view (h1.1 view)).1 hd
        exact ⟨Nat.succ_le_succ ht, Nat.le_trans b
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_succ _) _) _), m⟩
  ·
    have htime :
        (stepState pcall0 cparams crypto codec st tr qy).time = st.time := by
      rcases stepState_time pcall0 cparams crypto codec st tr
          qy with e | ⟨e, _, _⟩
      · exact e
      · rw [hb] at e; cases e
    have hst := fun id view hid =>
      timing_node_step_local pcall0 cparams crypto codec st tr qy h1 h2 dest c
          l hb id view hid
    have hexp : ∀ j view
        (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr
        qy).extra view), NodeTimerExpiredAt st j view (h1.1 view) →
        NodeTimerExpiredAt (stepState pcall0 cparams crypto codec st tr qy)
          j view h' := by
      intro j view h' ⟨hj, hjs, hjm, hjp, hjt⟩
      have := hst j view ⟨hj, hjs⟩
      unfold TimingNodeStepAt at this
      obtain ⟨_, hP, _⟩ := this
      obtain ⟨hp', hs'⟩ := hP hjp
      refine ⟨by rw [hlen]; exact hj, by rw [hsome j hj]; exact hjs,
        hI'.2.1 j view ⟨by rw [hlen]; exact hj, by rw [hsome j hj]; exact hjs⟩, by rw [hp']; exact hjp,
        ?_⟩
      rw [hs', htime, viewDuration_step pcall0 cparams crypto codec st tr qy
          view (h1.1 view) h']
      exact hjt
    refine ⟨fun id view hh => ?_, fun id view hh => ?_, fun id view hh => ?_,
      fun id view h' hh => ?_, fun view => view_deadline_local pcall0 cparams
        crypto codec st tr qy h1 h2 dest c l hb view⟩
    · rw [htime]; exact (hst id view (hon id ⟨hh.1, hh.2.1⟩)).1
    · exact (hst id view (hon id ⟨hh.1, hh.2.1⟩)).2.2.2.1 hh.2.2.2
    · have hs := hst id view (hon id ⟨hh.1, hh.2.1⟩)
      rcases hs.2.2.2.2.1 hh.2.2.2 with hv | hv
      · exact hv
      · have hid := hon id ⟨hh.1, hh.2.1⟩
        exact hs.2.2.1 (h2.2.2.1 id view ⟨hid.1, hid.2, h1.2.1 id view hid, hv⟩)
    · have hid := hon id ⟨hh.1, hh.2.1⟩
      have hs := hst id view hid
      by_cases hv : ((st.nodes[id]!.get! view).get!).vcsent = true
      · obtain ⟨j, hj⟩ := h2.2.2.2.1 id view (h1.1 view)
            ⟨hid.1, hid.2, h1.2.1 id view hid, hv⟩
        exact ⟨j, hexp j view h' hj⟩
      · rcases (hs.2.2.2.2.2 ⟨hh.2.2.2, hv⟩).2 with ⟨hp, ht⟩ | hex
        · refine
              ⟨id, hexp id view h' ⟨hid.1, hid.2, h1.2.1 id view hid, hp, ht⟩⟩
        · obtain ⟨k, hk, hks, hkm, hkv⟩ := exists_voteAt st view hex
          obtain ⟨j, hj⟩ := h2.2.2.2.1 k view (h1.1 view) ⟨hk, hks, hkm, hkv⟩
          exact ⟨j, hexp j view h' hj⟩

theorem interruptImpl_not_noop {M1 M2 : Type} (codec : Codec.Bytes
        (View × LogMultiviewImplementation.Message2 M1 M2))
    (q : Query) (w : View) (ctx : LogMultiviewAPI.Context)
    (h : ((q.fn w).checkSendableNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
      (LogMultiviewImplementation.checkViewProofImpl q w ctx.unseal_)
      ()).isSome = true) :
    match LogMultiviewImplementation.interruptImpl codec q (w + 1) ctx () with
    | .send _ _ _ _ => True | .wake _ _ _ => True | .noop => False := by
  unfold LogMultiviewImplementation.interruptImpl
  have hw : w + 1 - 1 = w := Nat.add_sub_cancel w 1
  have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
  simp only [hne, ↓reduceIte, hw]
  have hn : ¬ ((q.fn w).checkSendableNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
      (LogMultiviewImplementation.checkViewProofImpl q w ctx.unseal_)
        ()).isNone = true := by
    intro hn; rw [Option.isNone_iff_eq_none] at hn; rw [hn] at h; simp at h
  simp only [hn]
  split_ifs <;> trivial

theorem viewTr_message {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (q : Query) (w : View)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h5 : match (viewTr pcall0 cparams crypto codec st tr (some q) w).base with
          | .local_ _ _ (.message _ _ _ _) => True | _ => False) :
    ∃ created src msg presigs ov,
      l = .message created src msg presigs ∧
        codec.dec msg = some ov ∧ ov.1 = w ∧
      (viewTr pcall0 cparams crypto codec st tr (some q) w).base =
        .local_ dest (viewCtx codec q c w)
          (.message created src msg presigs) := by
  have hsh := (viewTr_shape pcall0 cparams crypto codec st tr (some q) w).2.2
  rw [hb] at hsh
  have hsh' := hsh hh q rfl
  revert h5
  cases l with
  | interrupt =>
    intro h5
    by_cases hw : w = 0
    · rw [hsh'.1 hw] at h5; exact h5.elim
    · rw [hsh'.2 (Nat.pos_of_ne_zero hw)] at h5; exact h5.elim
  | timeout time =>
    intro h5; simp only at hsh'; rw [hsh'] at h5; exact h5.elim
  | message created src msg presigs =>
    intro h5
    obtain ⟨hA, hB, hC⟩ := hsh'
    by_cases hex : ∃ ov, codec.dec msg = some ov ∧ (ov.1 = w ∨ ov.1 + 1 = w)
    · obtain ⟨ov, hov, hw | hw⟩ := hex
      · exact ⟨created, src, msg, presigs, ov, rfl, hov, hw, hA ov hov hw⟩
      · rw [hB ov hov hw] at h5; exact h5.elim
    · rw [hC hex] at h5; exact h5.elim

theorem new_view_receive_wakes_next {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (w : View) (h1 : InvarAt st)
    (h2 : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
              st.nodes[dest]!.isSome = true
          | .global _ => False)
    (h3 : qy.isSome = true)
    (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h5 : let trw := viewTr pcall0 cparams crypto codec st tr qy w
          match trw.base with | .local_ _ _ (.message _ _ _ _) =>
                               True | _ => False) :
    let trw := viewTr pcall0 cparams crypto codec st tr qy w
    let codecw := JoinProgram.codecAt codec w
    ∃ h : Dafny.IMap.Mem st.extra w,
      ∀ q : Query, qy = some q →
        match tr.base, trw.base with
        | .local_ dest ctx _, .local_ _ ctxw _ =>
          let ctrl1 :=
              LogMultiviewImplementation.interruptImpl codec q (w + 1) ctx ()
          AbstractLogView.NewViewReceiveTransitionOk codecw (pcall0 codecw)
            (Dafny.IMap.get st.extra w h) dest
              (EnumeratedNetwork.transitionEvent crypto trw.base)
            (LogViewAPI.checkViewProof ctxw.unseal_)
              ctxw.checkEarlierPrepareCertificate
          →
          (match ctrl1 with | .send _ _ _ _ => True | .wake _ _ _ =>
                             True | .noop => False)
        | _, _ => False := by
  intro trw codecw
  refine ⟨h1.1 w, fun q hq => ?_⟩
  subst hq
  have hqv := h4.2 q rfl
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h2; exact h2.elim
  · rw [hb] at h2 hqv
    obtain ⟨created, src, msg, presigs, ov, rfl, hov, hw, htrw⟩ :=
      viewTr_message pcall0 cparams crypto codec st tr q w dest c _ hb h2 h5
    have htrw' : trw.base = _ := htrw
    rw [htrw']
    intro hnv
    obtain ⟨hw', hqw⟩ := hqv w
    have hnvr := hqw.2.2.2.2.2.2.2.2.2.2.2.1
    have hdh : dest < (ProofBuilder.nodesOverNat st.nodes w).length ∧
        (ProofBuilder.nodesOverNat st.nodes w)[dest]!.isSome = true := by
      refine ⟨by simpa [ProofBuilder.nodesOverNat] using h2.1, ?_⟩
      rw [(nodesOverNat_honest st h1.2.1 w dest).2 h2.1]; exact h2.2
    have hev : JoinProgram.eventFor w codec.dec
        (EnumeratedNetwork.transitionEvent crypto
            (.local_ dest c (.message created src msg presigs))) =
        EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest (viewCtx codec q c w)
          (.message created src msg presigs)) := by
      simp only [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor, hov,
          hw, ↓reduceIte]
    have := hnvr (honestNode_iff_guard.2 hdh) _ _ (by rw [hev]; exact hnv)
    exact interruptImpl_not_noop codec q w c this

theorem queryValid_at_view {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy)
    (w : View) (h : Dafny.IMap.Mem st.extra w) :
    AbstractLogView.QueryValid (pcall0 (JoinProgram.codecAt codec w))
      (JoinProgram.codecAt codec w) (viewSt st w h) id
      (JoinProgram.eventFor w codec.dec evt) (qy.fn w) := by
  obtain ⟨_, hw⟩ := hq w
  exact hw

theorem earlier_check_proxy_at_q {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (view : View) (h1 : InvarAt st)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy)
    (cert : ValueCertificate) :
    LogMultiviewImplementation.checkEarlierPrepareCertificateImpl
      qy view cert () = earlierCertProxy pcall0 codec st.extra view cert := by
  simp only [LogMultiviewImplementation.checkEarlierPrepareCertificateImpl,
    LogMultiviewImplementation.checkEarlierPrepareCertificateHelper,
      earlierCertProxy]
  have hm := h1.1 cert.view
  split
  next hc =>
    split
    · rfl
    · rename_i hc'; exact absurd (.inl hc) hc'
  next hc =>
    split
    next hc' =>
      rcases hc' with a | b
      · exact absurd a hc
      · exact absurd hm b
    · have hv := queryValid_at_view pcall0 cparams crypto codec st id evt qy
          hq cert.view hm
      exact hv.2.2.2.2.2.1 cert

theorem viewCertValue_proxy {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P) (w : View)
    (h1 : ∀ v, Dafny.IMap.Mem extra v) (cert : ValueCertificate) :
    earlierCertProxy pcall0 codec extra (w + 1) cert =
      viewCertValue pcall0 codec extra w cert := by
  simp only [viewCertValue, h1 w, dite_true,
    AbstractLogView.privateCertificateValue,
    AbstractLogView.privateCertificateValueHelper, earlierCertProxy]
  split
  next hc =>
    split
    next hw =>
      rcases hc with a | b
      · rw [hw] at a; exact absurd a (Nat.not_succ_le_self w)
      · exact absurd (h1 _) b
    · split
      · rfl
      next hw hc2 =>
        rcases hc with a | b
        · exact absurd (.inl (Nat.le_of_succ_le a)) hc2
        · exact absurd (h1 _) b
  next hc =>
    have hlt : cert.view < w + 1 := Nat.lt_of_not_le (fun a => hc (.inl a))
    split
    · rename_i hw; subst hw; rfl
    next hw =>
      have hlt' : cert.view < w := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hw
      split
      next hc2 =>
        rcases hc2 with a | b
        · exact absurd hlt' (Nat.not_lt.mpr a)
        · exact absurd (h1 _) b
      · rfl

theorem received_check_view_check_q {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (w : View) (pf : ViewProof) (h1 : InvarAt st)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy) :
    let check :=
      LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy (w + 1)
    let vres := (qy.fn w).checkReceivedNewViewMessage check (bareProof pf) ()
    let pcert := viewProofCheck pcall0 codec st.extra w pf
    let qcertx := viewCertValue pcall0 codec st.extra w
    pcert.isSome = vres.isSome ∧
    (pcert.isSome = true →
      (pcert.get!.isNone = true → vres.get!.isNone = true) ∧
      (pcert.get!.isSome = true → vres.get!.isSome = true ∧
        vres.get!.get!.2 = pcert.get!.get! ∧
        (if vres.get!.isNone = true then none else some vres.get!.get!.1) =
          qcertx pcert.get!.get!)) := by
  intro check vres pcert qcertx
  have hw := h1.1 w
  have hv := queryValid_at_view pcall0 cparams crypto codec st id evt qy hq w hw
  have hloc :=
      hv.2.2.1.1 (earlierCertProxy pcall0 codec st.extra w) check (bareProof pf)
  have hpv : (viewSt st w hw).extra.params.view = w := h1.2.2.1 w hw
  simp only [viewSt] at hloc hpv
  rw [hpv] at hloc
  have hq' : AbstractLogView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec w)).pcertx
        (earlierCertProxy pcall0 codec st.extra w)
      (Dafny.IMap.get st.extra w hw).priv w = qcertx := by
    simp only [qcertx, viewCertValue, hw, dite_true]
  rw [hq'] at hloc
  have hpc : (pcall0 (JoinProgram.codecAt codec w)).vcertx
      (Dafny.IMap.get st.extra w hw).priv qcertx (bareProof pf) = pcert := by
    simp only [pcert, viewProofCheck, hw, dite_true]; rfl
  rw [hpc] at hloc
  apply hloc
  intro cert
  show LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy
    (w + 1) cert () = viewCertValue pcall0 codec st.extra w cert
  rw [earlier_check_proxy_at_q pcall0 cparams crypto codec st id evt qy
      (w + 1) h1 hq cert]
  exact viewCertValue_proxy pcall0 codec st.extra w h1.1 cert

theorem received_checkSecure_q {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (w : View) (pf : ViewProof) (h1 : InvarAt st)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy)
    (hs : (viewProofCheck pcall0 codec st.extra w pf).isSome = true) :
    AbstractLogView.NodesSendsFresh (ProofBuilder.nodesOverNat st.nodes w)
      (viewProofCheck pcall0 codec st.extra w pf).get! := by
  have hw := h1.1 w
  have hv := queryValid_at_view pcall0 cparams crypto codec st id evt qy hq w hw
  have hsec := hv.2.2.1.2 (bareProof pf) (viewCertValue pcall0 codec st.extra w)
  have hpc : (pcall0 (JoinProgram.codecAt codec w)).vcertx
      (Dafny.IMap.get st.extra w hw).priv
      (viewCertValue pcall0 codec st.extra w) (bareProof pf) =
      viewProofCheck pcall0 codec st.extra w pf := by
    simp only [viewProofCheck, hw, dite_true]
  simp only [viewSt] at hsec
  rw [hpc] at hsec
  exact hsec hs

theorem viewTr_ctx {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (q : Query) (view : View)
    (dest : NodeID) (c : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (d' : Nat) (c' : LogViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (htr : (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
        .local_ d' c' l') : d' = dest ∧ c' = viewCtx codec q c view := by
  have hw := wrap_honest pcall0 cparams crypto codec st q dest c l hh.1 hh.2
  have hbase : (viewTr pcall0 cparams crypto codec st tr (some q) view).base =
      JoinNetwork.baseTransitionAt codec
        (.local_ dest (LogMultiviewImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest c l)) q c) l) view := by
    simp only [viewTr, JoinNetwork.transitionAt, hb]; rw [hw]
  rw [hbase] at htr
  obtain ⟨e1, e2⟩ := baseTransitionAt_ctx _ _ _ _ _ _ _ _ htr
  refine ⟨e1, ?_⟩
  rw [e2]
  unfold LogMultiviewImplementation.context
  cases EnumeratedNetwork.transitionEvent crypto (.local_ dest c l) <;> simp only <;>
      (try split) <;> rfl

theorem unseal_nonzero_admits (q : Query) (w : View)
    (unseal_ : LogMultiviewAPI.UnsealQ) (pf : ViewProof) (h :
        (LogMultiviewImplementation.unsealImpl q (w + 1) unseal_ pf ()).isSome =
        true) : ((q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
      (bareProof pf) ()).isSome = true := by
  have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
  simp only [LogMultiviewImplementation.unsealImpl, hne, ↓reduceIte,
    LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
    LogMultiviewImplementation.unsealImplHelper] at h
  simp only [bareProof]
  split_ifs at h with hp hc
  · simp only [hp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1
  · simp at h
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    simp only [LogMultiviewImplementation.unsealHelper2] at h
    generalize (q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
        pf () = x at h ⊢
    cases x <;> simp_all

theorem interruptImpl_sendable {M1 M2 : Type} (codec : Codec.Bytes
        (View × LogMultiviewImplementation.Message2 M1 M2))
    (q : Query) (w : View) (ctx : LogMultiviewAPI.Context)
    (h : LogMultiviewImplementation.interruptImpl codec q (w + 1)
        ctx () ≠ .noop) : ((q.fn w).checkSendableNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
      (LogMultiviewImplementation.checkViewProofImpl q w ctx.unseal_)
      ()).isSome = true := by
  by_contra hn
  apply h
  unfold LogMultiviewImplementation.interruptImpl
  have hw : w + 1 - 1 = w := Nat.add_sub_cancel w 1
  have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
  have hn' : ((q.fn w).checkSendableNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
      (LogMultiviewImplementation.checkViewProofImpl q w ctx.unseal_)
        ()).isNone = true := by
    simpa using hn
  simp only [hne, ↓reduceIte, hw, hn']

theorem nextNodeLocal_vcproof {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : trk.base = .local_ d c l) :
    (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk id
      node).vcproof = AbstractLogView.voteProofNext node trk := by
  simp only [AbstractLogView.nextNodeLocal, hb]

theorem fresh_is_majority (nodes : List (Option AbstractLogView.Node))
    (pcert : Option ValueCertificate)
    (h : AbstractLogView.NodesSendsFresh nodes pcert) :
    AbstractLogView.MajorityViewChangeSent nodes := by
  have hsub : Partition.sub_ (AbstractLogView.sendFreshPartition nodes pcert)
      (AbstractLogView.nodesViewChangeSent nodes) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [AbstractLogView.sendFreshPartition,
                AbstractLogView.nodesViewChangeSent],
      fun i hi hi' hv => ?_⟩
    simp only [AbstractLogView.sendFreshPartition,
      AbstractLogView.nodesViewChangeSent,
      Dafny.Seq.getElem_gen, Fin.getElem_fin, Bool.and_eq_true] at hv ⊢
    exact hv.1
  exact Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ hsub) h

theorem start_witnesses_majority_aux {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (w : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : match tr.base with | .local_ dest _ _ => id =
                              dest | .global _ => False)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : qy.isSome = true)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h7 : let tr1 := viewTr pcall0 cparams crypto codec st tr qy (w + 1)
          match tr1.base with | .local_ dest _ _ => dest =
                               id | .global _ => False)
    (h8 : let st' := stepState pcall0 cparams crypto codec st tr qy
          id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
          Dafny.IMap.Mem st.nodes[id]!.get! (w + 1) ∧
            Dafny.IMap.Mem st'.nodes[id]!.get! (w + 1) ∧
          (st.nodes[id]!.get! (w + 1)).get!.vcproof.isNone = true ∧
          (st'.nodes[id]!.get! (w + 1)).get!.vcproof.isSome = true) :
    AbstractLogView.MajorityViewChangeSent
      (ProofBuilder.nodesOverNat st.nodes w) := by
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h5
  simp only at h7 h8
  have hqv := h6.2 q rfl
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h3; exact h3.elim
  · rw [hb] at h3 hqv
    subst h3
    obtain ⟨_, _, _, _, _, _, heq⟩ :=
      view_node_step pcall0 cparams crypto codec st tr (some q) id (w + 1) h1 h4
    rcases hk :
        (viewTr pcall0 cparams crypto codec st tr (some q) (w + 1)).base with
      g | ⟨d', c', l'⟩
    · rw [hk] at h7; exact h7.elim
    · rw [hk] at h7
      have e := heq (by rw [hk]; exact h7)
      obtain ⟨_, hc'⟩ :=
        viewTr_ctx pcall0 cparams crypto codec st tr q (w + 1) id c l hb h4
        d' c' l' hk
      obtain ⟨_, _, _, _, hN0, hN1⟩ := h8
      rw [e, nextNodeLocal_vcproof _ _ _ _ _ _ _ d' c' l' hk] at hN1
      have hN0' : (st.nodes[id]!.get! (w + 1)).get!.vcproof = none := by
        simpa using hN0
      have hd : id < (ProofBuilder.nodesOverNat st.nodes w).length ∧
          (ProofBuilder.nodesOverNat st.nodes w)[id]!.isSome = true := by
        refine ⟨by simpa [ProofBuilder.nodesOverNat] using h4.1, ?_⟩
        rw [(nodesOverNat_honest st h1.2.1 w id).2 h4.1]; exact h4.2
      have hqw := queryValid_at_view pcall0 cparams crypto codec st id _
          q hqv w (h1.1 w)
      unfold AbstractLogView.voteProofNext AbstractLogView.voteProofWake at hN1
      rw [hk] at hN1
      simp only [hN0', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          at hN1
      subst hc'
      have hmsg : ∀ (hC : (viewTr pcall0 cparams crypto codec st tr (some q)
          (w + 1)).abs.vcproof.isSome
          = true ∧ ((viewCtx codec q c (w + 1)).unseal_
            (viewTr pcall0 cparams crypto codec st tr (some q)
                (w + 1)).abs.vcproof.get!.1
            ()).isSome = true),
          AbstractLogView.MajorityViewChangeSent
            (ProofBuilder.nodesOverNat st.nodes w) := by
        intro hC
        have hadm := unseal_nonzero_admits q w c.unseal_ _ hC.2
        obtain ⟨heq', _⟩ :=
          received_check_view_check_q pcall0 cparams crypto codec st id _ q w
          (viewTr pcall0 cparams crypto codec st tr (some q)
              (w + 1)).abs.vcproof.get!.1 h1 hqv
        have hps : (viewProofCheck pcall0 codec st.extra w
            (viewTr pcall0 cparams crypto codec st tr (some q)
                (w + 1)).abs.vcproof.get!.1).isSome
            = true := by
          rw [heq']; exact hadm
        exact fresh_is_majority _ _
          (received_checkSecure_q pcall0 cparams crypto codec st id _ q w
          _ h1 hqv hps)
      split_ifs at hN1 with hA hB hC hD hE
      ·
        obtain ⟨_, hsw⟩ := hA
        have hres := interruptImpl_sendable codec q w c (by
          simp only [viewCtx] at hsw
          rcases hsw with hs | hs <;> revert hs <;>
            cases LogMultiviewImplementation.interruptImpl codec q
                                (w + 1) c () <;> simp)
        exact hqw.2.2.2.2.2.2.2.2.2.2.2.2 (honestNode_iff_guard.2 hd) _ _ hres
      · exact hmsg ⟨hC.1, hC.2.1⟩
      · simp at hN1
      · simp at hN1
      · exact hmsg ⟨hE.1, hE.2.1⟩
      · simp at hN1

theorem node_view_step_facts {M1 M2 P Nonce : Type}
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
    (node.vcsent = true → node'.vcsent = true) ∧
    (node.vcproof.isSome = true → node'.vcproof = node.vcproof) ∧
    (node.nvrecv = true → node'.nvrecv = true) := by
  intro node node'
  obtain ⟨h, _, _, hm, _, hne, heq⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
  by_cases hk :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  · have e : node' = _ := heq hk
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hid.2
    have hnv : Dafny.IMap.Mem n view := by rw [hn] at hm; exact hm
    have hstk : (viewSt st view h).nodes[id]! = some node := by
      simp only [viewSt, node]
      rw [nodesOverNat_bang, hn]
      simp only [hnv, dite_true, Option.get!_some]
      rw [Dafny.IMap.get_eq n view hnv]; rfl
    have hlen : id < (viewSt st view h).nodes.length := by
      simp [viewSt, ProofBuilder.nodesOverNat, hid.1]
    have hloc :
        match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => id = dest | .global _ => False := by
      revert hk; rcases
          (viewTr pcall0 cparams crypto codec st tr qy view).base with
        g | ⟨d', _, _⟩
      · intro hk; exact hk.elim
      · intro hk; exact hk.symm
    obtain ⟨_, _, hP, _, _, hS, _, _, _, _, hN⟩ :=
      view_node_local_facts pcall0 crypto
      (JoinProgram.codecAt codec view) (viewSt st view h)
      (viewTr pcall0 cparams crypto codec st tr qy view) id node
        hloc ⟨hlen, hstk⟩
    rw [e]
    refine ⟨hS, fun hp => (hP hp).1, fun hv => ?_⟩
    revert hN
    rcases (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d', _, _⟩
    · intro hN; exact hN.elim
    · intro hN; rw [hN]; simp [hv]
  · have e : node' = node := hne hk
    rw [e]
    exact ⟨fun x => x, fun _ => rfl, fun x => x⟩

theorem majority_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)
    (hm : AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.nodesOverNat st.nodes view)) :
    AbstractLogView.MajorityViewChangeSent (ProofBuilder.nodesOverNat
          (stepState pcall0 cparams crypto codec st tr qy).nodes view) := by
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  refine view_majority_monotone _ _ (by simp [ProofBuilder.nodesOverNat, hlen])
      ?_ ?_ hm
  · intro i hi
    have hi' :
        i < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hi
    rw [(nodesOverNat_honest st h1.2.1 view i).2 hi',
      (nodesOverNat_honest _ hI'.2.1 view i).2 (by rw [hlen]; exact hi'),
        hsome i hi']
  · intro i ⟨hi, hs⟩ hv
    have hi' :
        i < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hi
    have hs' : st.nodes[i]!.isSome = true := by
      rw [← (nodesOverNat_honest st h1.2.1 view i).2 hi']; exact hs
    have hc := (node_view_step_facts pcall0 cparams crypto codec st tr qy i view
        h1 ⟨hi', hs'⟩).1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs'
    have hnv : Dafny.IMap.Mem n view := by
      have := h1.2.1 i view ⟨hi', hs'⟩; rwa [hn] at this
    have hs2 :
        (stepState pcall0 cparams crypto codec st tr qy).nodes[i]!.isSome =
        true := by rw [hsome i hi']; exact hs'
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs2
    have hnv' : Dafny.IMap.Mem n' view := by
      have := hI'.2.1 i view ⟨by rw [hlen]; exact hi', hs2⟩
      rwa [hn'] at this
    rw [nodesOverNat_bang, hn] at hv
    rw [nodesOverNat_bang, hn']
    simp only [hnv, hnv', dite_true, Option.get!_some] at hv ⊢
    simp only [hn, hn', Option.get!_some] at hc
    rw [Dafny.IMap.get_eq n view hnv, Dafny.IMap.get_eq n' view hnv'] at hc
    exact hc hv

theorem node_view_nvrecv {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View)
    (h1 : InvarAt st) (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hn : ¬ ((st.nodes[id]!.get! view).get!).nvrecv = true)
    (hn' : (((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
      view).get!).nvrecv = true) :
    ∃ (ctx : LogViewAPI.Context) (created : Time) (src : NodeID)
      (msg : EnumeratedNetwork.Message) (presigs : List (EnumeratedNetwork.Message × Nonce)),
      (viewTr pcall0 cparams crypto codec st tr qy view).base =
        .local_ id ctx (.message created src msg presigs) ∧
      AbstractLogView.NewViewReceiveTransitionOk
        (JoinProgram.codecAt codec view)
        (pcall0 (JoinProgram.codecAt codec view))
        (Dafny.IMap.get st.extra view (h1.1 view)) id
        (EnumeratedNetwork.transitionEvent crypto
            (viewTr pcall0 cparams crypto codec st tr qy view).base)
        (LogViewAPI.checkViewProof ctx.unseal_)
          ctx.checkEarlierPrepareCertificate := by
  obtain ⟨h, _, _, hm, _, hne, heq⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
  by_cases hk :
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False)
  · have e := heq hk
    obtain ⟨n, hnn⟩ := Option.isSome_iff_exists.mp hid.2
    have hnv : Dafny.IMap.Mem n view := by rw [hnn] at hm; exact hm
    have hstk : (viewSt st view h).nodes[id]! =
        some ((st.nodes[id]!.get! view).get!) := by
      simp only [viewSt]
      rw [nodesOverNat_bang, hnn]
      simp only [hnv, dite_true, Option.get!_some]
      rw [Dafny.IMap.get_eq n view hnv]; rfl
    have hlen : id < (viewSt st view h).nodes.length := by
      simp [viewSt, ProofBuilder.nodesOverNat, hid.1]
    have hloc :
        match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => id = dest | .global _ => False := by
      revert hk; rcases
          (viewTr pcall0 cparams crypto codec st tr qy view).base with
        g | ⟨d', _, _⟩
      · intro hk; exact hk.elim
      · intro hk; exact hk.symm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hN⟩ :=
      view_node_local_facts pcall0 crypto
      (JoinProgram.codecAt codec view) (viewSt st view h)
      (viewTr pcall0 cparams crypto codec st tr qy view) id _ hloc ⟨hlen, hstk⟩
    rw [e] at hn'
    rcases hb : (viewTr pcall0 cparams crypto codec st tr qy view).base with
      g | ⟨d', ctx, l⟩
    · rw [hb] at hk; exact hk.elim
    · rw [hb] at hk hN
      rw [hN] at hn'
      simp only [hn, Bool.false_or] at hn'
      have hn2 := of_decide_eq_true hn'
      subst hk
      cases l with
      | message created src msg presigs =>
         exact ⟨ctx, created, src, msg, presigs, rfl, hn2⟩
      | _ =>
         simp
          [EnumeratedNetwork.transitionEvent, AbstractLogView.NewViewReceiveTransitionOk]
          at hn2
  · rw [hne hk] at hn'; exact absurd hn' hn

theorem if_wake_is_some {α : Type} (D : Prop) {i1 : Decidable D}
    (M E : Option α) {i2 : Decidable ((@ite _ D i1 M none).isSome = true)}
    (hD : D) (hM : M.isSome = true) :
    (@ite _ ((@ite _ D i1 M none).isSome = true) i2 (@ite _ D i1 M none)
        E).isSome = true := by
  have e : @ite _ D i1 M none = M := by simp [hD]
  simp [e, hM]

theorem changeInvar_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : ChangeInvar st) (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    ChangeInvar (stepState pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  have hon :
      ∀ id, id < (stepState pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.isSome =
        true →
      id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    rintro id ⟨a, b⟩
    rw [hlen] at a
    exact ⟨a, by rw [← hsome id a]; exact b⟩
  have hfresh : ∀ id v, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (st.nodes[id]!.get! v).get!.vcproof.isNone = true →
      ((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
        v).get!.vcproof.isSome = true →
      (match (viewTr pcall0 cparams crypto codec st tr qy v).base with
       | .local_ dest _ _ => dest = id | .global _ => False) := by
    intro id v hid hn hs
    obtain ⟨_, _, _, _, _, hne, _⟩ :=
        view_node_step pcall0 cparams crypto codec st tr qy id v h1 hid
    by_contra hk
    rw [hne hk] at hs
    simp only [Option.isNone_iff_eq_none] at hn
    rw [hn] at hs; simp at hs
  refine ⟨fun id w hh => ?_, fun id w hh => ?_⟩
  · obtain ⟨hl', hs', _, _, hnv'⟩ := hh
    have hid := hon id ⟨hl', hs'⟩
    have hfw :=
        node_view_step_facts pcall0 cparams crypto codec st tr qy id w h1 hid
    have hf1 := node_view_step_facts pcall0 cparams crypto codec st tr qy
        id (w + 1) h1 hid
    by_cases hnv : ((st.nodes[id]!.get! w).get!).nvrecv = true
    · have :=
          h3.1 id w ⟨hid.1, hid.2, h1.2.1 id w hid, h1.2.1 id (w + 1) hid, hnv⟩
      rw [hf1.2.1 this]; exact this
    ·
      obtain ⟨ctxw, created, src, msg, presigs, htw, hnvr⟩ :=
        node_view_nvrecv pcall0 cparams crypto codec st tr qy id w
          h1 hid hnv hnv'
      have hsh := (viewTr_shape pcall0 cparams crypto codec st tr qy w).2.1
      rcases hb : tr.base with g | ⟨dest, c, l⟩
      · have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy w).1
        rw [hb] at hg; rw [hg] at htw; cases htw
      · rw [hb, htw] at hsh
        subst hsh
        have hq : qy.isSome = true := (h4.1).1 (by rw [hb]; exact hid)
        obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
        obtain ⟨cr', src', msg', ps', ov, hl, hov, hw, htw'⟩ :=
          viewTr_message pcall0 cparams crypto codec st tr q w id c l hb hid
            (by rw [htw]; trivial)
        have h5' :
            match
            (viewTr pcall0 cparams crypto codec st tr (some q) w).base with
            | .local_ _ _ (.message _ _ _ _) =>
               True | _ => False := by rw [htw]; trivial
        obtain ⟨_, hwk⟩ :=
          new_view_receive_wakes_next pcall0 cparams crypto codec st
          tr (some q) w h1 (by rw [hb]; exact hid) rfl h4 h5'
        have hwk' := hwk q rfl
        rw [hb] at hwk'
        simp only at hwk'
        rw [htw] at hwk' hnvr
        have hctrl := hwk' hnvr
        subst hl
        have hsh1 := ((viewTr_shape pcall0 cparams crypto codec st tr
            (some q) (w + 1)).2.2)
        rw [hb] at hsh1
        have ht1 := (hsh1 hid q rfl).2.1 ov hov (by rw [hw])
        by_cases hp1 : ((st.nodes[id]!.get! (w + 1)).get!).vcproof.isSome = true
        · rw [hf1.2.1 hp1]; exact hp1
        · obtain ⟨_, _, _, _, _, _, heq⟩ :=
            view_node_step pcall0 cparams crypto codec st tr (some q)
            id (w + 1) h1 hid
          have e := heq (by rw [ht1])
          rw [e, nextNodeLocal_vcproof _ _ _ _ _ _ _ _ _ _ ht1]
          unfold AbstractLogView.voteProofNext AbstractLogView.voteProofWake
          rw [ht1]
          simp only [Bool.not_eq_true] at hp1
          simp only [hp1, Bool.false_eq_true, ↓reduceIte, viewCtx]
          have hsw : (match LogMultiviewImplementation.interruptImpl codec q
              (w + 1) c () with
              | .send _ _ _ _ => True | _ => False) ∨
              (match LogMultiviewImplementation.interruptImpl codec q
                  (w + 1) c () with
              | .wake _ _ _ => True | _ => False) := by
            revert hctrl
            cases LogMultiviewImplementation.interruptImpl codec q
                (w + 1) c () <;> simp
          have hsm : (match LogMultiviewImplementation.interruptImpl codec q
              (w + 1) c () with
              | .send _ val pay ocert => some (pay, val, ocert)
              | .wake pay val ocert => some (pay, val, ocert)
              | .noop => none).isSome = true := by
            revert hctrl
            cases LogMultiviewImplementation.interruptImpl codec q
                (w + 1) c () <;> simp
          exact if_wake_is_some _ _ _ ⟨trivial, hsw⟩ hsm
  · obtain ⟨hl', hs', _, hp'⟩ := hh
    have hid := hon id ⟨hl', hs'⟩
    have hf1 := node_view_step_facts pcall0 cparams crypto codec st tr qy
        id (w + 1) h1 hid
    apply majority_step pcall0 cparams crypto codec st tr qy w h1
    by_cases hp1 : ((st.nodes[id]!.get! (w + 1)).get!).vcproof.isSome = true
    · exact h3.2 id w ⟨hid.1, hid.2, h1.2.1 id (w + 1) hid, hp1⟩
    ·
      have hn1 : ((st.nodes[id]!.get! (w + 1)).get!).vcproof.isNone = true := by
        simpa using hp1
      have hk := hfresh id (w + 1) hid hn1 hp'
      have hsh :=
          (viewTr_shape pcall0 cparams crypto codec st tr qy (w + 1)).2.1
      rcases hb : tr.base with g | ⟨dest, c, l⟩
      · have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy (w + 1)).1
        rw [hb] at hg; rw [hg] at hk; exact hk.elim
      · rcases hk1 :
            (viewTr pcall0 cparams crypto codec st tr qy (w + 1)).base with
          g | ⟨d', c', l'⟩
        · rw [hk1] at hk; exact hk.elim
        · rw [hk1] at hk
          rw [hb, hk1] at hsh
          subst hk; subst hsh
          have hq : qy.isSome = true := (h4.1).1 (by rw [hb]; exact hid)
          have h7' :
              match
              (viewTr pcall0 cparams crypto codec st tr qy (w + 1)).base with
              | .local_ dest _ _ =>
                 dest = d' | .global _ => False := by rw [hk1]
          exact start_witnesses_majority_aux pcall0 cparams crypto codec st
            tr qy d' w h1 h2 (by rw [hb]) hid hq h4 h7'
            ⟨hl', hs', h1.2.1 d' (w + 1) hid, hI'.2.1 d' (w + 1)
                ⟨hl', hs'⟩, hn1, hp'⟩

theorem start_witnesses_majority {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (w : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : match tr.base with | .local_ dest _ _ => id =
                              dest | .global _ => False)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : qy.isSome = true)
    (h6 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h7 : let tr1 := viewTr pcall0 cparams crypto codec st tr qy (w + 1)
          match tr1.base with | .local_ dest _ _ => dest =
                               id | .global _ => False)
    (h8 : let st' := stepState pcall0 cparams crypto codec st tr qy
          id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
          Dafny.IMap.Mem st.nodes[id]!.get! (w + 1) ∧
            Dafny.IMap.Mem st'.nodes[id]!.get! (w + 1) ∧
          (st.nodes[id]!.get! (w + 1)).get!.vcproof.isNone = true ∧
          (st'.nodes[id]!.get! (w + 1)).get!.vcproof.isSome = true) :
    AbstractLogView.MajorityViewChangeSent
      (ProofBuilder.nodesOverNat st.nodes w) :=
  start_witnesses_majority_aux pcall0 cparams crypto codec st tr qy id w h1 h2
    h3 h4 h5 h6 h7 h8

theorem iteT {α : Type} {c : Prop} {i : Decidable c} (h : c) (a b : α) :
    @ite α c i a b = a := by simp [h]

theorem iteF {α : Type} {c : Prop} {i : Decidable c} (h : ¬ c) (a b : α) :
    @ite α c i a b = b := by simp [h]

theorem diteT {α : Type} {c : Prop} {i : Decidable c} (h : c) (a : c → α)
    (b : ¬ c → α) : @dite α c i a b = a h := by simp [h]

theorem diteF {α : Type} {c : Prop} {i : Decidable c} (h : ¬ c) (a : c → α)
    (b : ¬ c → α) : @dite α c i a b = b h := by simp [h]

theorem view_priv_mono_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) : AbstractLogView.CheckPrepareCertificateMonotonic
      (pcall0 (JoinProgram.codecAt codec view)).pcertx
        (Dafny.IMap.get st.extra view h).priv
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          view h').priv ∧ AbstractLogView.ViewCertificateMonotonic
      (pcall0 (JoinProgram.codecAt codec view)).vcertx
        (Dafny.IMap.get st.extra view h).priv
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          view h').priv := by
  rcases stepState_view_cases pcall0 cparams crypto codec st tr qy view
      h h' with e | e
  · rw [e]
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  · rw [e]
    simp only [AbstractLogView.nextExtra]
    split_ifs with hg
    · exact hg
    · exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cert_accepted_monotone {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View)
    (cert : ValueCertificate) (val : ViewValue) (h1 : InvarAt st)
    (h2 : CertAcceptedAt pcall0 codec st.extra view cert val) :
    CertAcceptedAt pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy).extra view cert val := by
  intro h'
  have hm := (stepState_extra_mem pcall0 cparams crypto codec st tr qy)
  have h2' := h2 (h1.1 view)
  split
  next hc =>
    rw [iteT hc] at h2'
    have := (view_priv_mono_step pcall0 cparams crypto codec st tr qy view
      (h1.1 view) h').1 cert (by rw [h2']; rfl)
    rw [← this]; exact h2'
  next hc =>
    rw [iteF hc] at h2'
    refine ⟨h2'.1, ?_⟩
    have e2 := h2'.2
    simp only [earlierCertProxy] at e2 ⊢
    have hnot : ¬ (cert.view ≥ view ∨ ¬ Dafny.IMap.Mem st.extra cert.view) := by
      rintro (a | b)
      · exact absurd h2'.1 (Nat.not_lt.mpr a)
      · exact b (h1.1 _)
    have hnot' : ¬ (cert.view ≥ view ∨ ¬ Dafny.IMap.Mem
        (stepState pcall0 cparams crypto codec st tr qy).extra cert.view) := by
      rintro (a | b)
      · exact absurd h2'.1 (Nat.not_lt.mpr a)
      · exact b ((hm _).2 (h1.1 _))
    rw [diteF hnot] at e2
    rw [diteF hnot']
    have := (view_priv_mono_step pcall0 cparams crypto codec st tr qy
      cert.view (h1.1 _) ((hm _).2 (h1.1 _))).1 cert (by rw [e2]; rfl)
    rw [← this]; exact e2

theorem viewCertValue_accepted {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P)
    (w : View) (cert : ValueCertificate) (val : ViewValue)
    (h1 : ∀ v : View, Dafny.IMap.Mem extra v)
    (h2 : viewCertValue pcall0 codec extra w cert = some val) :
    CertAcceptedAt pcall0 codec extra (w + 1) cert val := by
  intro _
  have hlt : cert.view < w + 1 := by
    by_contra hge
    have hge' : cert.view ≥ w + 1 := Nat.not_lt.mp hge
    simp only [viewCertValue, h1 w, dite_true,
      AbstractLogView.privateCertificateValue,
      AbstractLogView.privateCertificateValueHelper, earlierCertProxy] at h2
    have hne : ¬ cert.view = w :=
        fun e => by rw [e] at hge'; exact Nat.not_succ_le_self w hge'
    rw [iteF hne, diteT (.inl (Nat.le_of_succ_le hge'))] at h2
    cases h2
  have hne : ¬ cert.view = w + 1 := Nat.ne_of_lt hlt
  rw [iteF hne]
  exact ⟨hlt, (viewCertValue_proxy pcall0 codec extra w h1 cert).trans h2⟩

theorem view_interrupt_checked_nonzero_aux {M1 M2 P Nonce : Type}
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
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    ∀ q : Query, qy = some q →
      match tr.base with
      | .local_ _ ctx _ =>
        let ctrl := LogMultiviewImplementation.interruptImpl codec q view ctx ()
        let w : View := view - 1
        match ctrl with
        | .send _ val pay ocert | .wake pay val ocert =>
          (viewProofCheck pcall0 codec st.extra w pay).isSome = true ∧
          (ocert.isSome = true → viewCertValue pcall0 codec st.extra w
              ocert.get! = some val)
        | .noop => True
      | .global _ => False := by
  intro q hq
  subst hq
  have hqv := h6.2 q rfl
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h4; exact h4.elim
  · rw [hb] at h4 hqv
    obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
        ⟨view - 1, (Nat.sub_add_cancel h3).symm⟩
    simp only [Nat.add_sub_cancel]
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
      (fun cert => earlier_check_proxy_at_q pcall0 cparams crypto codec st dest
          _ q w h1 hqv cert)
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
    unfold LogMultiviewImplementation.interruptImpl
    have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    generalize hres : (q.fn w).checkSendableNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q w)
      (LogMultiviewImplementation.checkViewProofImpl q w c.unseal_) () =
        res at hok ⊢
    rcases res with _ | ⟨val, ocert, pay⟩
    · simp
    · obtain ⟨hshape, hrest⟩ := hok
      have hsh := hshape rfl
      simp only [Option.get!_some] at hsh hrest
      have hcons' : AbstractLogView.CheckPrepareCertificateConsistent
          (viewCertValue pcall0 codec st.extra w)
            (viewSt st w hw).extra.pcerts := by
        simpa [viewCertValue, hw, viewSt] using hcons
      obtain ⟨hps, hiff, heqc, _, hval⟩ := hrest ⟨rfl, hcons'⟩
      have hbare : bareProof pay = pay := by
        have := LogMultiviewImplementation.not_entry_proof_shape pay hsh
        simp only [bareProof, Option.isNone_iff_eq_none] at this ⊢
        simp [this]
      have hpc :
          (viewProofCheck pcall0 codec st.extra w pay).isSome = true := by
        rw [hvpc, hbare]; exact hps
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Option.get!_some]
      by_cases hc1 : (ocert.isSome && val.isSome) = true
      · simp only [hc1, ↓reduceIte]
        exact ⟨hpc, fun ho => hval ho⟩
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        by_cases hc2 : (c.request ()).isSome = true
        · simp only [hc2, ↓reduceIte]
          refine ⟨?_, fun ho => by simp at ho⟩
          rw [hvpc]
          simp only [bareProof,
              LogMultiviewImplementation.entry_proof_invertible,
                     Option.isSome_some,
            ↓reduceIte, Option.get!_some]
          exact hps
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hpc, fun ho => hval ho⟩

theorem unseal_nonzero_cert {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (q : Query)
    (w : View) (h1 : InvarAt st)
    (hq : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt q)
    (unseal_ : LogMultiviewAPI.UnsealQ) (q0 : ViewProof)
    (val : ViewValue) (cert : ValueCertificate)
    (h : LogMultiviewImplementation.unsealImpl q (w + 1) unseal_ q0 () =
        some (val, some cert)) :
    viewCertValue pcall0 codec st.extra w cert = some val := by
  have hne : ¬ (w + 1 = 0) := Nat.succ_ne_zero w
  simp only [LogMultiviewImplementation.unsealImpl, hne, ↓reduceIte,
    LogMultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
    LogMultiviewImplementation.unsealImplHelper] at h
  by_cases hp : (LogMultiviewImplementation.decodeEntryProof q0).isSome = true
  · simp only [hp, ↓reduceIte] at h
    split_ifs at h
    · simp at h
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    have hbare : bareProof q0 = q0 := by simp [bareProof, hp]
    obtain ⟨heq, hrest⟩ :=
        received_check_view_check_q pcall0 cparams crypto codec st id
        evt q w q0 h1 hq
    simp only [hbare] at heq hrest
    revert heq hrest h
    generalize (q.fn w).checkReceivedNewViewMessage
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q (w + 1))
        q0 () = vres
    intro h heq hrest
    rcases vres with _ | (_ | ⟨v, c⟩)
    · simp [LogMultiviewImplementation.unsealHelper2] at h
    · simp [LogMultiviewImplementation.unsealHelper2] at h
    · simp only [LogMultiviewImplementation.unsealHelper2, Option.isNone_some,
        Bool.false_eq_true,
        ↓reduceIte, Option.get!_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Option.isSome_some] at heq
      obtain ⟨hn, hs⟩ := hrest heq
      generalize hpc : viewProofCheck pcall0 codec st.extra w q0 =
          pc at heq hs hn
      rcases pc with _ | (_ | pcv)
      · simp at heq
      · simp at hn
      · simp only [Option.get!_some, Option.isSome_some, true_implies,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨_, h2, h3⟩ := hs
        subst h2
        exact h3.symm

theorem interruptImpl_zero_ocert {M1 M2 : Type} (codec : Codec.Bytes
        (View × LogMultiviewImplementation.Message2 M1 M2))
    (q : Query) (ctx : LogMultiviewAPI.Context) :
    match LogMultiviewImplementation.interruptImpl codec q 0 ctx () with
    | .send _ _ _ ocert => ocert = none
    | .wake _ _ _ => False
    | .noop => True := by
  unfold LogMultiviewImplementation.interruptImpl
  simp only [↓reduceIte]
  cases ctx.interrupt () with
  | send val pay =>
    simp only
    split_ifs <;> trivial
  | noop => trivial

theorem new_vote_proof_checked_aux {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : let trk := viewTr pcall0 cparams crypto codec st tr qy view
          match trk.base with | .local_ dest _ _ => dest =
                               id | .global _ => False)
    (h6 : let st' := stepState pcall0 cparams crypto codec st tr qy
          id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
          Dafny.IMap.Mem st.nodes[id]!.get! view ∧
            Dafny.IMap.Mem st'.nodes[id]!.get! view ∧
          (st.nodes[id]!.get! view).get!.vcproof.isNone = true ∧
          (st'.nodes[id]!.get! view).get!.vcproof.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let vp := (st'.nodes[id]!.get! view).get!.vcproof.get!
    (view = 0 → vp.2.2.isNone = true) ∧
    (view > 0 →
      (viewProofCheck pcall0 codec st.extra (view - 1) vp.1).isSome = true ∧
      (vp.2.2.isSome = true →
        viewCertValue pcall0 codec st.extra (view - 1) vp.2.2.get! =
          some vp.2.1)) := by
  intro st' vp
  simp only at h5 h6
  obtain ⟨_, _, _, _, hN0, hN1⟩ := h6
  rcases hk : (viewTr pcall0 cparams crypto codec st tr qy view).base with
    g | ⟨d', c', l'⟩
  · rw [hk] at h5; exact h5.elim
  · rw [hk] at h5
    subst h5
    have hsh := (viewTr_shape pcall0 cparams crypto codec st tr qy view).2.1
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy view).1
      rw [hb] at hg; rw [hg] at hk; cases hk
    · rw [hb, hk] at hsh
      subst hsh
      have hq : qy.isSome = true := (h3.1).1 (by rw [hb]; exact h4)
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
      have hqv := h3.2 q rfl
      rw [hb] at hqv
      obtain ⟨_, hc'⟩ :=
          viewTr_ctx pcall0 cparams crypto codec st tr q view d' c l
          hb h4 d' c' l' hk
      subst hc'
      obtain ⟨_, _, _, _, _, _, heq⟩ :=
        view_node_step pcall0 cparams crypto codec st tr (some q) d' view h1 h4
      have e := heq (by rw [hk])
      have hvp :
          vp = (AbstractLogView.voteProofNext ((st.nodes[d']!.get! view).get!)
          (viewTr pcall0 cparams crypto codec st tr (some q) view)).get! := by
        simp only [vp, st']
        rw [e, nextNodeLocal_vcproof _ _ _ _ _ _ _ d' _ l' hk]
      rw [e, nextNodeLocal_vcproof _ _ _ _ _ _ _ d' _ l' hk] at hN1
      have hN0' : (st.nodes[d']!.get! view).get!.vcproof =
          none := by simpa using hN0
      unfold AbstractLogView.voteProofNext
          AbstractLogView.voteProofWake at hvp hN1
      rw [hk] at hvp hN1
      simp only [hN0', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          at hvp hN1
      have hmsg : ∀ (hC : (viewTr pcall0 cparams crypto codec st tr (some q)
            view).abs.vcproof.isSome = true ∧
          ((viewCtx codec q c view).unseal_
            (viewTr pcall0 cparams crypto codec st tr (some q)
                view).abs.vcproof.get!.1 ()).isSome
            = true ∧
          ((viewTr pcall0 cparams crypto codec st tr (some q)
            view).abs.vcproof.get!.2.2.isSome = true →
            ∃ q0, AbstractLogView.UnsealsTo (viewCtx codec q c view).unseal_ q0
              (viewTr pcall0 cparams crypto codec st tr (some q)
                  view).abs.vcproof.get!.2.1
              (viewTr pcall0 cparams crypto codec st tr (some q)
                  view).abs.vcproof.get!.2.2))
          (hvp : vp = (viewTr pcall0 cparams crypto codec st tr (some q)
              view).abs.vcproof.get!),
          (view = 0 → vp.2.2.isNone = true) ∧
          (view > 0 →
            (viewProofCheck pcall0 codec st.extra (view - 1) vp.1).isSome =
              true ∧
            (vp.2.2.isSome = true →
              viewCertValue pcall0 codec st.extra (view - 1) vp.2.2.get! =
                some vp.2.1)) := by
        intro hC hvp
        rw [hvp]
        generalize (viewTr pcall0 cparams crypto codec st tr (some q)
            view).abs.vcproof.get! = p at hC
        obtain ⟨_, hu, hcert⟩ := hC
        refine ⟨fun h0 => ?_, fun hpos => ?_⟩
        · subst h0
          by_contra hc
          have hc' : p.2.2.isSome = true := by
            rw [Option.isNone_iff_eq_none] at hc
            exact Option.isSome_iff_ne_none.mpr hc
          obtain ⟨q0, hq0⟩ := hcert hc'
          simp only [AbstractLogView.UnsealsTo, viewCtx,
            LogMultiviewImplementation.unsealImpl,
            ↓reduceIte, LogMultiviewImplementation.unsealImplZero] at hq0
          split_ifs at hq0 with hh
          · simp only [Option.some.injEq, Prod.mk.injEq] at hq0
            rw [← hq0.2] at hc'; simp at hc'
        · obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 :=
              ⟨view - 1, (Nat.sub_add_cancel hpos).symm⟩
          simp only [Nat.add_sub_cancel]
          have hadm := unseal_nonzero_admits q w c.unseal_ _ hu
          obtain ⟨heq', _⟩ :=
            received_check_view_check_q pcall0 cparams crypto codec st d' _ q w
            p.1 h1 hqv
          refine ⟨by rw [heq']; exact hadm, fun hc' => ?_⟩
          obtain ⟨q0, hq0⟩ := hcert hc'
          obtain ⟨cert, hcrt⟩ := Option.isSome_iff_exists.mp hc'
          rw [hcrt] at hq0 ⊢
          exact unseal_nonzero_cert pcall0 cparams crypto codec st d' _ q w h1
            hqv c.unseal_ q0 _ cert hq0
      split_ifs at hvp hN1 with hA hB hC hD hE
      ·
        have hX : (viewCtx codec q c view).interrupt () =
            LogMultiviewImplementation.interruptImpl codec q view c () := rfl
        have hnz := fun (hpos : view > 0) => view_interrupt_checked_nonzero_aux
          pcall0 cparams crypto codec st tr (some q) view h1 h2 hpos
            (by rw [hb]; exact h4) rfl h3 q rfl
        have h0 : view = 0 →
            match LogMultiviewImplementation.interruptImpl codec
            q view c () with
            | .send _ _ _ ocert => ocert = none
            | .wake _ _ _ => False
            | .noop => True := by
          intro e; subst e; exact interruptImpl_zero_ocert codec q c
        rw [hX] at hvp hB
        rw [hb] at hnz
        simp only at hnz
        generalize LogMultiviewImplementation.interruptImpl codec q view c () =
            X at hvp hB hnz h0
        rw [hvp]
        rcases X with ⟨num, val, pay, ocert⟩ | ⟨pay, val, ocert⟩ | _
        · refine ⟨fun e => ?_, fun hpos => ?_⟩
          · have := h0 e; simp only at this; simp [this]
          · exact hnz hpos
        · refine ⟨fun e => ?_, fun hpos => ?_⟩
          · exact (h0 e).elim
          · exact hnz hpos
        · simp at hB
      · exact hmsg ⟨hC.1, hC.2.1, hC.2.2⟩ hvp
      · simp at hN1
      · simp at hN1
      · exact hmsg ⟨hE.1, hE.2.1, hE.2.2⟩ hvp
      · simp at hN1

theorem cert_value_grows_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (w : View) (h1 : InvarAt st) :
    AbstractLogView.CheckValueMonotonic (viewCertValue pcall0 codec st.extra w)
      (viewCertValue pcall0 codec
          (stepState pcall0 cparams crypto codec st tr qy).extra w) := by
  intro cert hs
  have hm := stepState_extra_mem pcall0 cparams crypto codec st tr qy
  have hw := h1.1 w
  have hw' := (hm w).2 hw
  simp only [viewCertValue, hw, hw', dite_true,
    AbstractLogView.privateCertificateValue,
    AbstractLogView.privateCertificateValueHelper] at hs ⊢
  by_cases hc : cert.view = w
  · simp only [iteT hc] at hs ⊢
    exact ((view_priv_mono_step pcall0 cparams crypto codec st tr qy w hw hw').1
        cert hs).symm
  · simp only [iteF hc] at hs ⊢
    simp only [earlierCertProxy] at hs ⊢
    by_cases hc2 : cert.view ≥ w ∨ ¬ Dafny.IMap.Mem st.extra cert.view
    · rw [diteT hc2] at hs; simp at hs
    · have hc3 : ¬ (cert.view ≥ w ∨ ¬ Dafny.IMap.Mem
          (stepState pcall0 cparams crypto codec st tr qy).extra
            cert.view) := by
        rintro (a | b)
        · exact hc2 (.inl a)
        · exact b ((hm _).2 (h1.1 _))
      rw [diteF hc2] at hs ⊢
      rw [diteF hc3]
      exact ((view_priv_mono_step pcall0 cparams crypto codec st tr qy
        cert.view (h1.1 _) ((hm _).2 (h1.1 _))).1 cert hs).symm

theorem proof_checkStable_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (w : View) (pf : ViewProof)
    (h1 : InvarAt st) (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (hs : (viewProofCheck pcall0 codec st.extra w pf).isSome = true) :
    viewProofCheck pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy).extra w pf =
      viewProofCheck pcall0 codec st.extra w pf := by
  have hm := stepState_extra_mem pcall0 cparams crypto codec st tr qy
  have hw := h1.1 w
  have hw' := (hm w).2 hw
  have hg := cert_value_grows_step pcall0 cparams crypto codec st tr qy w h1
  simp only [viewProofCheck, hw, hw', dite_true] at hs ⊢
  have e1 :=
    h3 (JoinProgram.codecAt codec w) _ _ (Dafny.IMap.get st.extra w hw).priv
    (bareProof pf) hg hs
  have hs' := e1 ▸ hs
  have e2 :=
      (view_priv_mono_step pcall0 cparams crypto codec st tr qy w hw hw').2 _ _
      hs'
  rw [← e2, e1]

theorem nextNodeLocal_certs {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (id : NodeID) (node : AbstractLogView.Node)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : trk.base = .local_ d c l) :
    let node' := AbstractLogView.nextNodeLocal (pcall codec) crypto codec
      stk trk id node
    (node'.pcert = node.pcert ∨
      ∃ pc, node'.pcert = some pc ∧
        (pcall codec).pcertx stk.extra.priv pc.1 = some pc.2) ∧
    (node'.vccert = node.vccert ∨
      (node.pcert.isSome = true ∧ node'.vccert = node.pcert) ∨
      (node'.vcproof.isSome = true ∧ node'.vcproof.get!.2.2.isSome = true ∧
        node'.vccert =
          some (node'.vcproof.get!.2.2.get!, node'.vcproof.get!.2.1)) ∨
      node'.vccert = none) := by
  intro node'
  have hv : node'.vcproof = AbstractLogView.voteProofNext node trk := by
    simp only [node', AbstractLogView.nextNodeLocal, hb]
  refine ⟨?_, ?_⟩
  · simp only [node', AbstractLogView.nextNodeLocal, hb]
    split_ifs with hp
    · exact .inr ⟨_, (Option.some_get! _ hp.1).symm, hp.2⟩
    · exact .inl rfl
  · have : node'.vccert =
        (if node.vcsent = true then node.vccert
         else if AbstractLogView.NodeFirstSendOk stk trk ∨
             (AbstractLogView.NodeEarlySendOk stk trk ∧
               (AbstractLogView.voteProofNext node trk).isSome = true) then
           (if node.pcert.isSome = true then node.pcert
            else if (AbstractLogView.voteProofNext node trk).isSome = true ∧
                (AbstractLogView.voteProofNext node trk).get!.2.2.isSome =
                  true then
              some ((AbstractLogView.voteProofNext node trk).get!.2.2.get!,
                (AbstractLogView.voteProofNext node trk).get!.2.1)
            else none)
         else node.vccert) := by
      simp only [node', AbstractLogView.nextNodeLocal, hb]
    rw [this, hv]
    split_ifs with h1 h2 h3 h4
    · exact .inl rfl
    · exact .inr (.inl ⟨h3, rfl⟩)
    · exact .inr (.inr (.inl ⟨h4.1, h4.2, rfl⟩))
    · exact .inr (.inr (.inr rfl))
    · exact .inl rfl

theorem certInvar_step_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (view : View) (h1 : InvarAt st)
    (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : CertInvar pcall0 codec st)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    PrepareCertifiedAt pcall0 codec st' id view ∧
    VoteProofCheckedAt pcall0 codec st' id view ∧
    VoteCertAcceptedAt pcall0 codec st' id view := by
  intro st'
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  have hm := stepState_extra_mem pcall0 cparams crypto codec st tr qy
  have hon : id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true →
      id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    rintro ⟨a, b⟩
    rw [hlen] at a
    exact ⟨a, by rw [← hsome id a]; exact b⟩
  have hloc : ∀ (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
      (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
       | .local_ dest _ _ => dest = id | .global _ => False) →
      ∃ (d' : Nat) (c' : LogViewAPI.Context)
        (l' : EnumeratedNetwork.LocalTransition Nonce),
        (viewTr pcall0 cparams crypto codec st tr qy view).base =
          .local_ d' c' l' ∧ d' = id ∧
        (st'.nodes[id]!.get! view).get! = AbstractLogView.nextNodeLocal
          (pcall0 (JoinProgram.codecAt codec view)) crypto
          (JoinProgram.codecAt codec view) (viewSt st view (h1.1 view))
          (viewTr pcall0 cparams crypto codec st tr qy view) id
            (st.nodes[id]!.get! view).get! ∧
        qy.isSome = true := by
    intro hid hk
    obtain ⟨_, _, _, _, _, _, heq⟩ :=
      view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
    have e := heq hk
    have hsh := (viewTr_shape pcall0 cparams crypto codec st tr qy view).2.1
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · have hg := (viewTr_shape pcall0 cparams crypto codec st tr qy view).1
      rw [hb] at hg; rw [hg] at hk; exact hk.elim
    · rcases hk1 : (viewTr pcall0 cparams crypto codec st tr qy view).base with
        g | ⟨d', c', l'⟩
      · rw [hk1] at hk; exact hk.elim
      · rw [hk1] at hk
        rw [hb, hk1] at hsh
        refine ⟨d', c', l', rfl, hk, e, ?_⟩
        have hd : dest = id := hsh.symm.trans hk
        exact (h5.1).1 (by rw [hb]; exact hd ▸ hid)
  have hVP : VoteProofCheckedAt pcall0 codec st' id view := by
    intro ⟨hl', hs', hm', hp'⟩
    have hid := hon ⟨hl', hs'⟩
    have hf :=
        node_view_step_facts pcall0 cparams crypto codec st tr qy id view h1 hid
    have htransfer : ∀ (vp : ViewProof × ViewValue × Option ValueCertificate),
        ((view = 0 → vp.2.2.isNone = true) ∧
         (view > 0 →
          (viewProofCheck pcall0 codec st.extra (view - 1) vp.1).isSome = true ∧
          (vp.2.2.isSome = true →
            viewCertValue pcall0 codec st.extra (view - 1) vp.2.2.get! =
              some vp.2.1))) →
        ((view = 0 → vp.2.2.isNone = true) ∧
         (view > 0 →
          (viewProofCheck pcall0 codec st'.extra (view - 1) vp.1).isSome =
            true ∧
          (vp.2.2.isSome = true →
            viewCertValue pcall0 codec st'.extra (view - 1) vp.2.2.get! =
              some vp.2.1))) := by
      intro vp ⟨a, b⟩
      refine ⟨a, fun hpos => ?_⟩
      obtain ⟨b1, b2⟩ := b hpos
      refine ⟨?_, fun hc => ?_⟩
      · rw [proof_checkStable_step pcall0 cparams crypto codec st tr qy _ _ h1
            h3 b1]; exact b1
      · have := cert_value_grows_step pcall0 cparams crypto codec st tr qy
          (view - 1) h1 _ (by rw [b2 hc]; rfl)
        rw [this]; exact b2 hc
    by_cases hp : ((st.nodes[id]!.get! view).get!).vcproof.isSome = true
    · rw [hf.2.1 hp]
      exact htransfer _ (h4.2.1 id view ⟨hid.1, hid.2, h1.2.1 id view hid, hp⟩)
    · have hn : ((st.nodes[id]!.get! view).get!).vcproof.isNone =
          true := by simpa using hp
      have hk :
          match (viewTr pcall0 cparams crypto codec st tr qy view).base with
          | .local_ dest _ _ => dest = id | .global _ => False := by
        obtain ⟨_, _, _, _, _, hne, _⟩ :=
          view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
        by_contra hk
        rw [hne hk] at hp'
        exact hp hp'
      exact htransfer _
        (new_vote_proof_checked_aux pcall0 cparams crypto codec st tr qy
        id view h1 h2 h5 hid hk ⟨hl', hs', h1.2.1 id view hid, hm', hn, hp'⟩)
  refine ⟨?_, hVP, ?_⟩
  ·
    intro h' ⟨hl', hs', hm', hp'⟩
    have hid := hon ⟨hl', hs'⟩
    have hmono := (view_priv_mono_step pcall0 cparams crypto codec st tr qy view
        (h1.1 view) h').1
    have hold : ∀ pc, (st.nodes[id]!.get! view).get!.pcert = some pc →
        (pcall0 (JoinProgram.codecAt codec view)).pcertx
          (Dafny.IMap.get st.extra view (h1.1 view)).priv pc.1 = some pc.2 := by
      intro pc hpc
      have := h4.1 id view (h1.1 view)
          ⟨hid.1, hid.2, h1.2.1 id view hid, by rw [hpc]; rfl⟩
      simp only [hpc, Option.get!_some] at this
      exact this
    have hfin : ∀ pc, (st'.nodes[id]!.get! view).get!.pcert = some pc →
        (pcall0 (JoinProgram.codecAt codec view)).pcertx
          (Dafny.IMap.get st.extra view (h1.1 view)).priv pc.1 = some pc.2 := by
      intro pc hpc
      by_cases hk :
          match (viewTr pcall0 cparams crypto codec st tr qy view).base with
          | .local_ dest _ _ => dest = id | .global _ => False
      · obtain ⟨d', c', l', hk1, _, e, _⟩ := hloc hid hk
        rw [e] at hpc
        rcases (nextNodeLocal_certs _ _ _ _ _ id _ d' c' l' hk1).1 with
          e2 | ⟨pc', e2, hx⟩
        · rw [e2] at hpc; exact hold pc hpc
        · rw [e2] at hpc; cases hpc; exact hx
      · obtain ⟨_, _, _, _, _, hne, _⟩ :=
          view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
        rw [hne hk] at hpc; exact hold pc hpc
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hp'
    simp only [hpc, Option.get!_some]
    have := hfin pc hpc
    rw [← hmono pc.1 (by rw [this]; rfl)]; exact this
  ·
    intro ⟨hl', hs', hm', hc'⟩
    have hid := hon ⟨hl', hs'⟩
    have hacc : ∀ vc, (st.nodes[id]!.get! view).get!.vccert = some vc →
        CertAcceptedAt pcall0 codec st'.extra view vc.1 vc.2 := by
      intro vc hvc
      have :=
          h4.2.2 id view ⟨hid.1, hid.2, h1.2.1 id view hid, by rw [hvc]; rfl⟩
      simp only [hvc, Option.get!_some] at this
      exact cert_accepted_monotone pcall0 cparams crypto codec st tr qy
          view _ _ h1 this
    obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hc'
    simp only [hvc, Option.get!_some]
    by_cases hk :
        match (viewTr pcall0 cparams crypto codec st tr qy view).base with
        | .local_ dest _ _ => dest = id | .global _ => False
    · obtain ⟨d', c', l', hk1, hd', e, hq⟩ := hloc hid hk
      have hvc' := hvc
      rw [e] at hvc'
      rcases (nextNodeLocal_certs _ _ _ _ _ id _ d' c' l' hk1).2 with
        e2 | ⟨hps, e2⟩ |
          ⟨hvp, hvp2, e2⟩ | e2
      · rw [e2] at hvc'; exact hacc vc hvc'
      ·
        rw [e2] at hvc'
        have := h4.1 id view (h1.1 view) ⟨hid.1, hid.2, h1.2.1 id view hid, hps⟩
        rw [hvc'] at this
        simp only [Option.get!_some] at this
        obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
        rcases hb : tr.base with g | ⟨dest, c, l⟩
        · have hg :=
              (viewTr_shape pcall0 cparams crypto codec st tr (some q) view).1
          rw [hb] at hg; rw [hg] at hk1; cases hk1
        · have hqv := h5.2 q rfl
          rw [hb] at hqv
          have hqw :=
              queryValid_at_view pcall0 cparams crypto codec st dest _ q hqv
              view (h1.1 view)
          have hcv := hqw.2.2.2.2.1 vc.1 (by simp only [viewSt]; rw [this]; rfl)
          have hpv : (viewSt st view (h1.1 view)).extra.params.view = view :=
            h1.2.2.1 view (h1.1 view)
          rw [hpv] at hcv
          apply cert_accepted_monotone pcall0 cparams crypto codec st tr
              (some q) view _ _ h1
          intro _
          rw [iteT hcv]
          exact this
      ·
        rw [e2] at hvc'
        cases hvc'
        have hvpc := hVP ⟨hl', hs', hm', by rw [e]; exact hvp⟩
        simp only at hvpc
        rw [e] at hvpc
        by_cases h0 : view = 0
        · have := hvpc.1 h0
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hvp2; simp at hvp2
        · obtain ⟨w, rfl⟩ : ∃ w, view = w + 1 := ⟨view - 1, (Nat.sub_add_cancel
            (Nat.pos_of_ne_zero h0)).symm⟩
          have := (hvpc.2 (Nat.succ_pos w)).2 hvp2
          simp only [Nat.add_sub_cancel] at this
          exact viewCertValue_accepted pcall0 codec st'.extra w _ _ hI'.1 this
      · rw [e2] at hvc'; cases hvc'
    · obtain ⟨_, _, _, _, _, hne, _⟩ :=
        view_node_step pcall0 cparams crypto codec st tr qy id view h1 hid
      rw [hne hk] at hvc
      exact hacc vc hvc

theorem certInvar_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : CertInvar pcall0 codec st)
    (h5 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    CertInvar pcall0 codec (stepState pcall0 cparams crypto codec st tr qy) :=
  ⟨fun id view =>
      (certInvar_step_at pcall0 cparams crypto codec st tr qy id view h1 h2 h3
      h4 h5).1,
    fun id view =>
      (certInvar_step_at pcall0 cparams crypto codec st tr qy id
      view h1 h2 h3 h4 h5).2.1,
    fun id view =>
      (certInvar_step_at pcall0 cparams crypto codec st tr qy id
      view h1 h2 h3 h4 h5).2.2⟩

end LogMultiviewRestriction
