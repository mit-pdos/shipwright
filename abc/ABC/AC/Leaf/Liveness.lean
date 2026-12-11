import ABC.AC.Leaf.Measure

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

structure Mono (n n' : Node) : Prop where
  params : n'.params = n.params
  submitted : ∀ w, n.submitted = some w → n'.submitted = some w
  confirmed : ∀ w, n.confirmed = some w → n'.confirmed = some w
  light : ∀ w, n.light = some w → n'.light = some w
  alarmed : ∀ w, n.alarmed = some w → n'.alarmed = some w
  detected : ∀ F, n.detected = some F → n'.detected = some F
  notified : n.notified = true → n'.notified = true
  submits : ∀ s ∈ n.submits, s ∈ n'.submits
  frozen : n.confirmed.isSome = true → n'.submits = n.submits
  fulls : ∃ ext, n'.fulls = n.fulls ++ ext

theorem Mono.refl (n : Node) : Mono n n :=
  ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    id, fun _ h => h, fun _ => rfl, ⟨[], by simp⟩⟩

theorem mono_after {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : Network.State Node) (dest : NodeID)
    (ctx : ACAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hlc : ∀ w, n.light = some w → n.confirmed = some w) :
    Mono n (after crypto codec st dest ctx l n) := by
  have hF := step_facts codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) hlc
  refine ⟨hF.params, hF.submitted, hF.confirmed, hF.light, hF.alarmed,
    hF.detected, hF.notified, hF.submits, hF.submits_frozen, ?_⟩
  simp only [after]
  rw [step_fulls]
  have hful := msgNode_fulls codec (ninp n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l)))) n
    (node1 n (inpAt crypto st ctx
      (Network.transitionEvent crypto (.local_ dest ctx l))))
  rw [show msgNode codec n (node1 n _) (ninp n _) = node2 codec n _
    from rfl] at hful
  simp only [node1, subNode_fulls] at hful
  rcases hful with h | ⟨v, c, -, -, -, h⟩
  · exact ⟨[], by rw [h]; simp⟩
  · exact ⟨[(v, c)], h⟩

theorem honest_after {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node) (dest : NodeID)
    (ctx : ACAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    HonestNode (Network.nextState crypto addr (handler codec) st
      (.local_ dest ctx l)).nodes dest
        (after crypto codec st dest ctx l n) := by
  rw [ABCLemmas.nextState_ok crypto addr (handler codec) st dest ctx l n hn]
  exact (ABCLemmas.honestNode_set hn.lt).2 (Or.inl ⟨rfl, rfl⟩)

theorem node_back {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (j : NodeID) (nj' : Node)
    (h : HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes
      j nj') : ∃ nj, HonestNode st.nodes j nj ∧ Mono nj nj' := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    have ha := honest_after crypto (addr := addr) codec st dest ctx l n hn
    rw [ABCLemmas.nextState_ok crypto addr (handler codec) st dest ctx l n hn]
        at h ha
    rcases (ABCLemmas.honestNode_set hn.lt).1 h with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · exact ⟨n, hn, mono_after crypto codec st j ctx l n
        (hI.nodes j n hn).light_confirmed⟩
    · exact ⟨nj', hm, Mono.refl nj'⟩
  · rw [(ABCLemmas.nextState_frame crypto addr (handler codec) st tr
      (ABCLemmas.not_ok_cases st tr hc)).1] at h
    exact ⟨nj', h, Mono.refl nj'⟩

theorem node_fwd {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (j : NodeID) (nj : Node)
    (h : HonestNode st.nodes j nj) :
    ∃ nj',
      HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes j
      nj' ∧ Mono nj nj' := by
  obtain ⟨nj', h'⟩ :=
      ABCLemmas.node_present crypto addr (handler codec) st tr j nj h
  obtain ⟨nj0, h0, hm⟩ := node_back crypto codec params st hI tr j nj' h'
  rw [h0.unique h] at hm
  exact ⟨nj', h', hm⟩

theorem act_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (i : NodeID) (ni ni' : Node)
    (hi : HonestNode st.nodes i ni) (hi' : HonestNode
      (Network.nextState crypto addr (handler codec) st tr).nodes i
      ni') : AbstractAC.stepNode crypto.threshold (interp codec params st).nodes
      (AbstractAC.stepOf
        ({ base := tr,
           abs := interpretTransition crypto codec params st tr } :
          AbstractAC.Transition Nonce)) i (absNode ni) = absNode ni' := by
  have h := congrArg (fun l => l[i]?) (nextNodes crypto hinv params st tr hI)
  simp only [AbstractAC.stepNodes_getElem?, interp_nodes, List.getElem?_map]
      at h
  unfold HonestNode at hi hi'
  rw [hi, hi'] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [interp_nodes]
  exact h.symm

theorem honest_interp (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (i : NodeID) (ni : Node) (h : HonestNode st.nodes i ni) :
    HonestNode (interp codec params st).nodes i (absNode ni) := by
  rw [interp_nodes, honestNode_map]; exact ⟨ni, h, rfl⟩

theorem honest_interp_inv (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (i : NodeID) (a : AbstractAC.Node)
    (h : HonestNode (interp codec params st).nodes i a) :
    ∃ ni, HonestNode st.nodes i ni ∧ a = absNode ni := by
  rw [interp_nodes, honestNode_map] at h
  obtain ⟨ni, h, rfl⟩ := h
  exact ⟨ni, h, rfl⟩

theorem not_fair {Nonce : Type} (st : Network.State Node)
    (tr : Network.Transition ACAPI.Context Nonce) (e : Network.MessageEvent)
    (he : e ∈ st.sched.pendingm) (hd : ¬ ABCLemmas.Delivers tr e) :
    ¬ SimpleNetwork.Fair (.messageF e) st tr := by
  rw [ABCLemmas.fair_iff]
  intro h
  exact hd (h he)

theorem delivers_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition ACAPI.Context Nonce) (e : Network.MessageEvent)
    (hd : ABCLemmas.Delivers tr e) (n : Node)
    (hn : HonestNode st.nodes e.dest n) (n' : Node) (hn' : HonestNode
      (Network.nextState crypto addr (handler codec) st tr).nodes e.dest n') :
    ∃ ctx l, tr = .local_ e.dest ctx l ∧
      n' = after crypto codec st e.dest ctx l n := by
  obtain ⟨ctx, l, rfl⟩ := ABCLemmas.delivers_local hd
  exact ⟨ctx, l, rfl,
      hn'.unique (honest_after crypto (addr := addr) codec st _ ctx l n hn)⟩

def Progress {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters))
    (st : Network.State Node) (tr : Network.Transition ACAPI.Context Nonce)
    (atask : AbstractAC.Task) : Prop :=
  let st' := Network.nextState crypto addr (handler codec) st tr
  AbstractAC.Fair crypto.threshold atask (interp codec params st).nodes
      (AbstractAC.stepOf
        ({ base := tr,
           abs := interpretTransition crypto codec params st tr } :
          AbstractAC.Transition Nonce)) ∨
    Orders.NatNat (measure_ crypto codec params atask st').1
      (measure_ crypto codec params atask st).1 ∨
    (¬ SimpleNetwork.Fair (measure_ crypto codec params atask st).2 st tr ∧
      (measure_ crypto codec params atask st).1 =
        (measure_ crypto codec params atask st').1 ∧
      (measure_ crypto codec params atask st).2 =
        (measure_ crypto codec params atask st').2)

theorem task_notify {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (i : NodeID) :
    Progress crypto addr codec params st tr (.notifyF i) := by
  unfold Progress
  simp only [measure_]
  by_cases hen : AbstractAC.NotifyEnabled (interp codec params st).nodes i
  · obtain ⟨a, ha, hc, hnf⟩ := hen
    obtain ⟨ni, hni, rfl⟩ := honest_interp_inv codec params st i a ha
    simp only [absNode] at hc hnf
    obtain ⟨ni', hni', -⟩ := node_fwd crypto codec params st hI tr i ni hni
    by_cases hact : ni'.notified = true
    · left
      intro _
      refine ⟨absNode ni, honest_interp codec params st i ni hni, ?_⟩
      rw [act_eq crypto hinv params st hI tr i ni ni' hni hni']
      exact hact
    · right; right
      refine ⟨not_fair st tr _ (hI.pendWake i ni hni hc hnf) ?_, trivial,
        trivial⟩
      intro hdl
      obtain ⟨ctx, l, rfl, rfl⟩ :=
        delivers_at crypto codec st tr _ hdl ni hni ni' hni'
      exact hact (delivers_notify crypto st i ctx l ni _ hdl
        (hI.nodes i ni hni).light_confirmed hc)
  · left; intro h; exact absurd h hen

theorem task_confirm {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (i : NodeID) :
    Progress crypto addr codec params st tr (.confirmF i) := by
  dsimp only [Progress]
  by_cases hen : AbstractAC.ConfirmEnabled (interp codec params st).nodes i
  swap
  · left; intro h; exact absurd h hen
  obtain ⟨a, v, ha, hs, hcn, hq⟩ := hen
  obtain ⟨ni, hni, rfl⟩ := honest_interp_inv codec params st i a ha
  simp only [absNode] at hs hcn
  generalize hst' : Network.nextState crypto addr (handler codec) st tr = st'
  obtain ⟨ni', hni', hm⟩ := node_fwd crypto codec params st hI tr i ni hni
  rw [hst'] at hni'
  by_cases hact : ni'.confirmed.isSome = true
  · left
    intro _
    refine ⟨absNode ni, honest_interp codec params st i ni hni, ?_⟩
    have := act_eq crypto hinv params st hI tr i ni ni' hni
        (by rw [hst']; exact hni')
    rw [this]
    exact hact
  have hcn' : ni'.confirmed = none := by
    cases h0 : ni'.confirmed with
    | none => rfl
    | some w => rw [h0] at hact; exact absurd rfl hact
  have hs' := hm.submitted v hs
  have hN := hI.nodes i ni hni
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [← hst']; exact ABCLemmas.nextState_length crypto addr
        (handler codec) st tr
  have back := fun j nj' (h : HonestNode st'.nodes j nj') =>
    node_back crypto codec params st hI tr j nj' (by rw [hst']; exact h)
  have hne : uncollected st ni v ≠ [] := by
    intro he
    have hcnt := hN.count_lt v hcn hs
    have hle := card_le_count ni.submits v hN.submits_nodup
      (AbstractAC.submitters (interp codec params st).nodes v) (by
        intro j hj
        simp only [AbstractAC.submitters, Finset.mem_filter] at hj
        obtain ⟨-, b, hb, hbs⟩ := hj
        obtain ⟨nj, hnj, rfl⟩ := honest_interp_inv codec params st j b hb
        cases h0 : ACImplementation.hasSubmit ni.submits j v with
        | true => rfl
        | false =>
          have : j ∈ uncollected st ni v := by
            rw [uncollected, mem_posList]
            refine ⟨nj, hnj, ?_⟩
            simp only [absNode] at hbs
            simp [hbs, h0]
          rw [he] at this; cases this)
    rw [interp_nodes] at hq hle
    rw [List.length_map, hI.length] at hq
    omega
  obtain ⟨j0, rest, hu⟩ : ∃ j0 rest, uncollected st ni v = j0 :: rest := by
    cases h : uncollected st ni v with
    | nil => exact absurd h hne
    | cons j0 rest => exact ⟨j0, rest, rfl⟩
  have hmeas : measure_ crypto codec params (.confirmF i) st =
      (((notSubmitted st).length, (j0 :: rest).length),
        .messageF (submitEvent codec j0 v i)) := by
    have h := hni
    unfold HonestNode at h
    simp only [measure_, h, hs, hu]
  have hmeas' : (measure_ crypto codec params (.confirmF i) st').1.1 =
        (notSubmitted st').length ∧
      (measure_ crypto codec params (.confirmF i) st').1.2 ≤
        (uncollected st' ni' v).length ∧
      (uncollected st' ni' v = j0 :: rest → notSubmitted st' = notSubmitted st →
        measure_ crypto codec params (.confirmF i) st' =
          measure_ crypto codec params (.confirmF i) st) := by
    have h := hni'
    unfold HonestNode at h
    rw [hmeas]
    simp only [measure_, h, hs']
    refine ⟨?_, ?_, ?_⟩
    · split <;> rfl
    · split <;> simp_all
    · intro h1 h2; rw [h1, h2]
  rw [hmeas]
  have hNS := posList_shrink (st := st) (st' := st')
    (p := fun _ nj => nj.submitted.isNone)
      (p' := fun _ nj => nj.submitted.isNone)
    hlen (by
      intro j nj' hj' hp
      obtain ⟨nj, hj, hmj⟩ := back j nj' hj'
      refine ⟨nj, hj, ?_⟩
      cases h0 : nj.submitted with
      | none => rfl
      | some w => rw [hmj.submitted w h0] at hp; cases hp)
  rcases hNS with hNS | hNS
  swap
  · right; left; left
    rw [hmeas'.1]
    exact hNS
  have hNS' : notSubmitted st' = notSubmitted st := hNS
  have hU := posList_shrink (st := st) (st' := st')
    (p := fun j nj => nj.submitted == some v &&
      !ACImplementation.hasSubmit ni.submits j v)
    (p' := fun j nj => nj.submitted == some v &&
      !ACImplementation.hasSubmit ni'.submits j v)
    hlen (by
      intro j nj' hj' hp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
      obtain ⟨nj, hj, hmj⟩ := back j nj' hj'
      refine ⟨nj, hj, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
      refine ⟨?_, ?_⟩
      · cases h0 : nj.submitted with
        | some w => rw [hmj.submitted w h0] at hp; exact hp.1
        | none =>
          exfalso
          have h1 : j ∈ notSubmitted st := by
            rw [notSubmitted, mem_posList]; exact ⟨nj, hj, by simp [h0]⟩
          rw [← hNS', notSubmitted, mem_posList] at h1
          obtain ⟨nj'', hj'', hp''⟩ := h1
          rw [hj''.unique hj'] at hp''
          rw [hp.1] at hp''; cases hp''
      · cases h0 : ACImplementation.hasSubmit ni.submits j v with
        | false => rfl
        | true =>
          obtain ⟨s, hs0, h1, h2⟩ := (hasSubmit_iff _ _ _).1 h0
          have :=
              (hasSubmit_iff ni'.submits j v).2 ⟨s, hm.submits s hs0, h1, h2⟩
          rw [hp.2] at this; cases this)
  rcases hU with hU | hU
  swap
  · right; left; right
    refine ⟨by rw [hmeas'.1]; exact congrArg List.length hNS', ?_⟩
    have := hmeas'.2.1
    have hU' : (uncollected st' ni' v).length < (j0 :: rest).length := by
      rw [← hu]; exact hU
    simp only at this ⊢
    omega
  have hU' : uncollected st' ni' v = j0 :: rest := by rw [← hu]; exact hU
  rw [hmeas'.2.2 hU' hNS', hmeas]
  right; right
  refine ⟨?_, rfl, rfl⟩
  have hj0 : j0 ∈ uncollected st ni v := by rw [hu]; exact List.mem_cons_self
  rw [uncollected, mem_posList] at hj0
  obtain ⟨nj0, hnj0, hp0⟩ := hj0
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp0
  refine not_fair st tr _ (hI.pendSubmit j0 nj0 v i ni hnj0 hp0.1 hni hcn hp0.2)
    fun hdl => ?_
  obtain ⟨ctx, l, rfl, he⟩ :=
    delivers_at crypto codec st tr _ hdl ni hni ni' (by rw [hst']; exact hni')
  obtain ⟨hsg, hsh⟩ := hI.submitted _ _ _ hnj0 hp0.1
  have hjs : j0 < ni.params.size := by
    rw [(hI.params_eq i ni hni).2.1, ← hI.length]; exact hnj0.lt
  have := delivers_submit crypto hinv st hI i ctx l ni hni j0 v hdl
        hcn hp0.2 hjs hsg hsh
  have he' : ni' = after crypto codec st i ctx l ni := he
  rw [← he'] at this
  have hj0' :
      j0 ∈ uncollected st' ni' v := by rw [hU']; exact List.mem_cons_self
  rw [uncollected, mem_posList] at hj0'
  obtain ⟨nj0', -, hp0'⟩ := hj0'
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp0'
  rw [this] at hp0'
  exact absurd hp0'.2 (by simp)

theorem task_alarm {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (i : NodeID) :
    Progress crypto addr codec params st tr (.alarmF i) := by
  dsimp only [Progress]
  by_cases hen : AbstractAC.AlarmEnabled (interp codec params st).nodes i
  swap
  · left; intro h; exact absurd h hen
  obtain ⟨a, v, ha, hc, hal, j, b, v', hb, hbl, hne⟩ := hen
  obtain ⟨ni, hni, rfl⟩ := honest_interp_inv codec params st i a ha
  obtain ⟨nj, hnj, rfl⟩ := honest_interp_inv codec params st j b hb
  simp only [absNode] at hc hal hbl
  have hI' := invar_next crypto hinv params st tr hI
  generalize hst' :
      Network.nextState crypto addr (handler codec) st tr = st' at hI'
  obtain ⟨ni', hni', hm⟩ := node_fwd crypto codec params st hI tr i ni hni
  rw [hst'] at hni'
  by_cases hact : ni'.alarmed.isSome = true
  · left
    intro _
    refine ⟨absNode ni, honest_interp codec params st i ni hni, ?_⟩
    have := act_eq crypto hinv params st hI tr i ni ni' hni
        (by rw [hst']; exact hni')
    rw [this]
    exact hact
  have hal' : ni'.alarmed = none := by
    cases h0 : ni'.alarmed with
    | none => rfl
    | some w => rw [h0] at hact; exact absurd rfl hact
  have hc' := hm.confirmed v hc
  have hN := hI.nodes i ni hni
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [← hst']; exact ABCLemmas.nextState_length crypto addr
        (handler codec) st tr
  have fwd := fun j nj (h : HonestNode st.nodes j nj) =>
    (by
      obtain ⟨nj', h', hm'⟩ := node_fwd crypto codec params st hI tr j nj h
      rw [hst'] at h'
      exact ⟨nj', h', hm'⟩ : ∃ nj', HonestNode st'.nodes j nj' ∧ Mono nj nj')
  have hjl : j ∈ lit st v := by
    rw [lit, mem_posList]
    refine ⟨nj, hnj, ?_⟩
    simp [litOther, hbl, hne]
  obtain ⟨j0, rest, hl⟩ : ∃ j0 rest, lit st v = j0 :: rest := by
    cases h : lit st v with
    | nil => rw [h] at hjl; cases hjl
    | cons j0 rest => exact ⟨j0, rest, rfl⟩
  have hj0 : j0 ∈ lit st v := by rw [hl]; exact List.mem_cons_self
  rw [lit, mem_posList] at hj0
  obtain ⟨nj0, hnj0, hp0⟩ := hj0
  obtain ⟨v0, hv0, hne0⟩ : ∃ v0, nj0.light = some v0 ∧ v0 ≠ v := by
    unfold litOther at hp0
    cases h0 : nj0.light with
    | none => rw [h0] at hp0; cases hp0
    | some v0 =>
      rw [h0] at hp0
      exact ⟨v0, rfl, by simpa using hp0⟩
  obtain ⟨nj0', hnj0', hm0⟩ := fwd j0 nj0 hnj0
  have hmeas : measure_ crypto codec params (.alarmF i) st =
      ((st.nodes.length - (j0 :: rest).length, 0),
        .messageF (lightEvent crypto codec j0 v0 i)) := by
    have h := hni
    have h0 := hnj0
    unfold HonestNode at h h0
    simp only [measure_, h, hc, hl, lightEventAt, h0, hv0]
  have hG := posList_shrink (st := st') (st' := st)
    (p := fun _ nj => litOther v nj) (p' := fun _ nj => litOther v nj)
    hlen.symm (by
      intro j nj hj hp
      obtain ⟨nj', hj', hmj⟩ := fwd j nj hj
      refine ⟨nj', hj', ?_⟩
      unfold litOther at hp ⊢
      cases h0 : nj.light with
      | none => rw [h0] at hp; cases hp
      | some w => rw [h0] at hp; rw [hmj.light w h0]; exact hp)
  have hG' : lit st v = lit st' v ∨ (lit st v).length < (lit st' v).length := hG
  rw [hmeas]
  rcases hG' with hG' | hG'
  · rw [hl] at hG'
    have hmeas' : measure_ crypto codec params (.alarmF i) st' =
        ((st.nodes.length - (j0 :: rest).length, 0),
          .messageF (lightEvent crypto codec j0 v0 i)) := by
      have h := hni'
      have h0 := hnj0'
      unfold HonestNode at h h0
      simp only [measure_, h, hc', ← hG', lightEventAt, h0, hm0.light v0 hv0,
        hlen]
    rw [hmeas']
    right; right
    refine ⟨?_, rfl, rfl⟩
    have hls : ∀ l ∈ ni.lights, l.1 ≠ v0 := by
      intro l hl0 he
      rw [hN.lights_eq v hc hal l hl0] at he
      exact hne0 he.symm
    refine not_fair st tr _ (hI.pendLight j0 nj0 v0 i ni hnj0 hv0 hni hal hls)
      fun hdl => ?_
    obtain ⟨ctx, l, rfl, he⟩ :=
      delivers_at crypto codec st tr _ hdl ni hni ni' (by rw [hst']; exact hni')
    have he' : ni' = after crypto codec st i ctx l ni := he
    have := delivers_light crypto hinv st hI i ctx l ni hni j0 v0 hdl hal hls
      ((hI.nodes j0 nj0 hnj0).light_ok v0 hv0)
    rw [← he'] at this
    exact hne0 ((hI'.nodes i ni' hni').lights_eq v hc' hal' _ this)
  · right; left; left
    have hle := posList_length_le st' (fun _ nj => litOther v nj)
    have hle' : (lit st' v).length ≤ st'.nodes.length := hle
    obtain ⟨j1, rest1, hl1⟩ : ∃ j1 rest1, lit st' v = j1 :: rest1 := by
      cases h : lit st' v with
      | nil => rw [h] at hG'; simp at hG'
      | cons j1 rest1 => exact ⟨j1, rest1, rfl⟩
    have h := hni'
    unfold HonestNode at h
    simp only [measure_, h, hc', hl1]
    rw [hl] at hG'
    rw [hl1] at hG' hle'
    omega

theorem task_detect {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition ACAPI.Context Nonce) (k : NodeID) :
    Progress crypto addr codec params st tr (.detectF k) := by
  dsimp only [Progress]
  by_cases hen : AbstractAC.DetectEnabled (interp codec params st).nodes k
  swap
  · left; intro h; exact absurd h hen
  obtain ⟨a, ha, hd, i1, b1, j1, c1, w1, w2, hb1, hc1, hw1, hw2, hne⟩ := hen
  obtain ⟨nk, hnk, rfl⟩ := honest_interp_inv codec params st k a ha
  obtain ⟨ni1, hni1, rfl⟩ := honest_interp_inv codec params st i1 b1 hb1
  obtain ⟨nj1, hnj1, rfl⟩ := honest_interp_inv codec params st j1 c1 hc1
  simp only [absNode] at hd hw1 hw2
  have hI' := invar_next crypto hinv params st tr hI
  generalize hst' :
      Network.nextState crypto addr (handler codec) st tr = st' at hI'
  obtain ⟨nk', hnk', hm⟩ := node_fwd crypto codec params st hI tr k nk hnk
  rw [hst'] at hnk'
  by_cases hact : nk'.detected.isSome = true
  · left
    intro _
    refine ⟨absNode nk, honest_interp codec params st k nk hnk, ?_⟩
    have := act_eq crypto hinv params st hI tr k nk nk' hnk
        (by rw [hst']; exact hnk')
    rw [this]
    exact hact
  have hd' : nk'.detected = none := by
    cases h0 : nk'.detected with
    | none => rfl
    | some w => rw [h0] at hact; exact absurd rfl hact
  have hN := hI.nodes k nk hnk
  have hfl := hN.fulls_le hd
  have hfl' := (hI'.nodes k nk' hnk').fulls_le hd'
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [← hst']; exact ABCLemmas.nextState_length crypto addr
        (handler codec) st tr
  have fwd := fun j nj (h : HonestNode st.nodes j nj) =>
    (by
      obtain ⟨nj', h', hm'⟩ := node_fwd crypto codec params st hI tr j nj h
      rw [hst'] at h'
      exact ⟨nj', h', hm'⟩ : ∃ nj', HonestNode st'.nodes j nj' ∧ Mono nj nj')
  have hex : ∃ j, j ∈ alarmers st nk := by
    have hnew : ∀ j nj w, HonestNode st.nodes j nj → nj.alarmed = some w →
        (∀ f ∈ nk.fulls, f.1 ≠ w) → j ∈ alarmers st nk := by
      intro j nj w hj hw hf
      rw [alarmers, mem_posList]
      refine ⟨nj, hj, ?_⟩
      simp only [alarmNew, hw, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact hf
    match hf : nk.fulls with
    | [] => exact ⟨i1, hnew i1 ni1 w1 hni1 hw1 (by rw [hf]; simp)⟩
    | [f] =>
      by_cases h1 : f.1 = w1
      · refine ⟨j1, hnew j1 nj1 w2 hnj1 hw2 ?_⟩
        rw [hf]; simp only [List.mem_singleton, forall_eq]
        rw [h1]; exact hne
      · exact ⟨i1, hnew i1 ni1 w1 hni1 hw1 (by rw [hf]; simpa using h1)⟩
    | _ :: _ :: _ => rw [hf] at hfl; simp at hfl
  obtain ⟨j0, rest, hl⟩ : ∃ j0 rest, alarmers st nk = j0 :: rest := by
    obtain ⟨j, hj⟩ := hex
    cases h : alarmers st nk with
    | nil => rw [h] at hj; cases hj
    | cons j0 rest => exact ⟨j0, rest, rfl⟩
  have hj0 : j0 ∈ alarmers st nk := by rw [hl]; exact List.mem_cons_self
  rw [alarmers, mem_posList] at hj0
  obtain ⟨nj0, hnj0, hp0⟩ := hj0
  obtain ⟨w0, hw0, hfs0⟩ : ∃ w0, nj0.alarmed = some w0 ∧
      ∀ f ∈ nk.fulls, f.1 ≠ w0 := by
    unfold alarmNew at hp0
    cases h0 : nj0.alarmed with
    | none => rw [h0] at hp0; cases hp0
    | some w0 =>
      rw [h0] at hp0
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp0
      exact ⟨w0, rfl, hp0⟩
  obtain ⟨nj0', hnj0', hm0⟩ := fwd j0 nj0 hnj0
  have hmeas : measure_ crypto codec params (.detectF k) st =
      ((2 - nk.fulls.length, st.nodes.length - (j0 :: rest).length),
        .messageF (fullEvent codec j0 w0
          (ACImplementation.certOf nj0.submits w0) k)) := by
    have h := hnk
    have h0 := hnj0
    unfold HonestNode at h h0
    simp only [measure_, h, hl, fullEventAt, h0, hw0]
  rw [hmeas]
  obtain ⟨ext, hext⟩ := hm.fulls
  cases ext with
  | cons x ext =>
    right; left; left
    have hl1 : nk.fulls.length = 0 := by
      rw [hext] at hfl'; simp at hfl'; omega
    have h := hnk'
    unfold HonestNode at h
    simp only [measure_, h]
    split
    · rw [hext, hl1]; simp at hfl' ⊢; omega
    · simp [hl1]
  | nil =>
    rw [List.append_nil] at hext
    have hG := posList_shrink (st := st') (st' := st)
      (p := fun _ nj => alarmNew nk' nj) (p' := fun _ nj => alarmNew nk nj)
      hlen.symm (by
        intro j nj hj hp
        obtain ⟨nj', hj', hmj⟩ := fwd j nj hj
        refine ⟨nj', hj', ?_⟩
        unfold alarmNew at hp ⊢
        cases h0 : nj.alarmed with
        | none => rw [h0] at hp; cases hp
        | some w => rw [h0] at hp; rw [hmj.alarmed w h0, hext]; exact hp)
    have hG' : alarmers st nk = alarmers st' nk' ∨
        (alarmers st nk).length < (alarmers st' nk').length := hG
    rcases hG' with hG' | hG'
    · rw [hl] at hG'
      have hsub : nj0'.submits = nj0.submits := by
        refine hm0.frozen ?_
        rw [(hI.nodes j0 nj0 hnj0).alarmed_confirmed w0 hw0]; rfl
      have hmeas' : measure_ crypto codec params (.detectF k) st' =
          ((2 - nk.fulls.length, st.nodes.length - (j0 :: rest).length),
            .messageF (fullEvent codec j0 w0
              (ACImplementation.certOf nj0.submits w0) k)) := by
        have h := hnk'
        have h0 := hnj0'
        unfold HonestNode at h h0
        simp only [measure_, h, ← hG', fullEventAt, h0, hm0.alarmed w0 hw0,
          hsub, hext, hlen]
      rw [hmeas']
      right; right
      refine ⟨?_, rfl, rfl⟩
      refine not_fair st tr _ (hI.pendFull j0 nj0 w0 k nk hnj0 hw0 hnk hd hfs0)
        fun hdl => ?_
      obtain ⟨ctx, l, rfl, he⟩ :=
        delivers_at crypto codec st tr _ hdl nk hnk nk'
          (by rw [hst']; exact hnk')
      have he' : nk' = after crypto codec st k ctx l nk := he
      have hv := cert_valid (hI.nodes j0 nj0 hnj0)
        ((hI.nodes j0 nj0 hnj0).alarmed_confirmed w0 hw0)
      rw [show params.length = nk.params.size by
        rw [(hI.params_eq k nk hnk).2.1]] at hv
      have := delivers_full crypto hinv st hI k ctx l nk hnk j0 w0 _ hdl hd hfs0
        hv
      rw [← he', hext] at this
      exact hfs0 _ this rfl
    · right; left; right
      have hle := posList_length_le st' (fun _ nj => alarmNew nk' nj)
      have hle' : (alarmers st' nk').length ≤ st'.nodes.length := hle
      obtain ⟨j1, rest1, hl1⟩ : ∃ j1 rest1, alarmers st' nk' = j1 :: rest1 := by
        cases h : alarmers st' nk' with
        | nil => rw [h] at hG'; simp at hG'
        | cons j1 rest1 => exact ⟨j1, rest1, rfl⟩
      have h := hnk'
      unfold HonestNode at h
      simp only [measure_, h, hl1]
      rw [hl] at hG'
      rw [hl1] at hG' hle'
      refine ⟨by rw [hext], ?_⟩
      simp only [List.length_cons] at hG' hle' ⊢
      omega

theorem task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (hinv : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTask crypto addr codec params Orders.NatNat
      interpretExtra interpretNode interpretTransition measure_
      (fun codec params st => Invar crypto addr codec params st)
      (ProofBuilder.networkProgram ACImplementation.leaf) (fun task st tr =>
        AbstractAC.Fair crypto.threshold task st.nodes (AbstractAC.stepOf tr))
      (fun _ _ => True) := by
  intro atask st tr
  rintro ⟨hI, -⟩
  cases atask with
  | confirmF i => exact task_confirm crypto hinv params st hI tr i
  | notifyF i => exact task_notify crypto hinv params st hI tr i
  | alarmF i => exact task_alarm crypto hinv params st hI tr i
  | detectF k => exact task_detect crypto hinv params st hI tr k

end Async.ACRemoveNetwork
