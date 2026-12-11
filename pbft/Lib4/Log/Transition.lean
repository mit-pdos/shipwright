import Lib4.Log.Step

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogRestriction

theorem global_slot_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (h1 : match tr.base with | .global _ => True | .local_ _ _ _ => False)
    (h2 : QueryMatchesDest st tr qy)
    (h3 : Dafny.IMap.Mem st.extra key) :
    let x := Dafny.IMap.get st.extra key h3
    let x' := slotExtraNext pcall0 cparams crypto codec st tr qy key h3
    x' = x := by
  intro x x'
  have S := slotTr_shape pcall0 cparams crypto codec st tr qy key h2
  revert h1 S
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro _ S
    have hg := S.2.1
    simp only [] at hg
    have hx' : x' = match g with
        | .noop => x
        | _ => AbstractSlotMultiview.nextBase
                (pcall0 (JoinProgram.codecAt codec key)) crypto
                (JoinProgram.codecAt codec key)
            (slotSt st key h3)
                (slotTr pcall0 cparams crypto codec st tr qy key) := by
      simp only [x', slotExtraNext, hg]
      cases g <;> rfl
    rw [hx']
    cases g <;> simp [AbstractSlotMultiview.nextBase_old, hg, slotSt, x]
  · intro h; exact h.elim

theorem slotBaseAt_dest_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l) :
    slotBaseAt pcall0 cparams crypto codec tr qy key = .global .noop ∨
    ∃ kctx l', slotBaseAt pcall0 cparams crypto codec tr qy key =
      .local_ dest kctx l' := by
  unfold slotBaseAt
  rw [htb]
  cases l <;> simp only [] <;> (try split_ifs) <;>
    first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩

theorem nodesOverNat_some_t {P : Type} (st : State P) (key : SeqNum)
    (dest : Nat) (h : dest < (ProofBuilder.nodesOverNat st.nodes key).length ∧
      (ProofBuilder.nodesOverNat st.nodes key)[dest]!.isSome = true) :
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
  have hl :
      dest < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using h.1
  refine ⟨hl, ?_⟩
  have h2 := h.2
  rw [nodesOverNat_get st.nodes key dest hl] at h2
  split_ifs at h2 with hc
  · exact hc.1
  · simp at h2

theorem byzantine_slot_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (h1 : (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        ¬ HonestDest st tr)
    (h2 : QueryMatchesDest st tr qy)
    (h3 : Dafny.IMap.Mem st.extra key) :
    slotExtraNext pcall0 cparams crypto codec st tr qy key h3 =
      Dafny.IMap.get st.extra key h3 := by
  have S := slotTr_shape pcall0 cparams crypto codec st tr qy key h2
  obtain ⟨hl, hnh⟩ := h1
  revert hl hnh S
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro _ h; exact h.elim
  intro S _ hnh
  have hb := S.2.2
  simp only [] at hb
  have hnd : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
    simpa [HonestDest, htb] using hnh
  rcases slotBaseAt_dest_t pcall0 cparams crypto codec tr qy key dest ctx l
      htb with hs | ⟨kctx, l', hs⟩
  · simp only [slotExtraNext, hb, hs]
  · have hnd' : ¬ (dest < (slotSt st key h3).nodes.length ∧
        (slotSt st key h3).nodes[dest]!.isSome = true) :=
      fun h => hnd (nodesOverNat_some_t st key dest h)
    simp only [slotExtraNext, hb, hs, AbstractSlotMultiview.nextBase_old, hnd',
      not_false_eq_true, ↓reduceIte]
    rfl

theorem same_extra {P : Type} (st : State P) (st' : State P)
    (h1 : ∀ key, Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key)
    (h2 : ∀ key (hk : Dafny.IMap.Mem st.extra key),
      match st'.extra key with
      | some x' => x' = Dafny.IMap.get st.extra key hk
      | none => False) :
    st'.extra = st.extra := by
  funext key
  by_cases hk : Dafny.IMap.Mem st.extra key
  · have h := h2 key hk
    rw [Dafny.IMap.get_eq st.extra key hk]
    revert h
    cases st'.extra key with
    | none => intro h; exact h.elim
    | some x' => intro h; rw [h]
  · have hk' : ¬ Dafny.IMap.Mem st'.extra key := fun h => hk ((h1 key).1 h)
    unfold Dafny.IMap.Mem at hk hk'
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hk hk'
    rw [hk, hk']

theorem ite_false_t {α : Type} {p : Prop} {_ : Decidable p}
    (a b : α) (h : ¬ p) : (if p then a else b) = b := by simp [h]

theorem ite_true_t {α : Type} {p : Prop} {_ : Decidable p} (a b : α) (h : p) :
    (if p then a else b) = a := by simp [h]

theorem transition_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : match tr.base with | .global _ => True | .local_ _ _ _ => False)
    (h2 : QueryMatchesDest st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let _e := interpretExtraAt st
    let e' := interpretExtraAt st'
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    e' = AbstractLog.nextBase (apcall codec) crypto codec ast atr := by
  intro st' e e' apcall ast atr
  have SE := step_extra pcall0 cparams crypto codec st tr qy
  have hmem : ∀ k, (st'.extra k).isSome = (st.extra k).isSome := fun k =>
    Bool.eq_iff_iff.mpr (SE.1 k)
  have hslot : ∀ k (hk : Dafny.IMap.Mem st.extra k), ¬ FrozenTick pcall0 cparams
      crypto codec st tr →
      ∀ x', st'.extra k = some x' →
        x' = slotExtraNext pcall0 cparams crypto codec st tr qy k hk := by
    intro k hk hF x' hx'
    have h := SE.2.2 hF k hk
    simp only [st'] at hx'
    rw [hx'] at h
    exact h
  have he : st'.extra = st.extra := by
    by_cases hF : FrozenTick pcall0 cparams crypto codec st tr
    · simp only [st']; rw [SE.2.1 hF]
    apply same_extra st st' SE.1
    intro k hk
    have hs : (st'.extra k).isSome = true := by rw [hmem k]; exact hk
    rcases hx' : st'.extra k with _ | x'
    · rw [hx'] at hs; simp at hs
    simp only []
    rw [hslot k hk hF x' hx']
    exact global_slot_step pcall0 cparams crypto codec st tr qy k h1 h2 hk
  have AE : ast.extra = interpretExtraAt st := rfl
  have hb : atr.base = tr.base := rfl
  simp only [AbstractLog.nextBase_old]
  revert h1
  rw [hb]
  rcases tr.base with g | ⟨dest, ctx, l⟩
  · intro _
    show interpretExtraAt st' = interpretExtraAt st
    simp only [interpretExtraAt, he]
  · intro h; exact h.elim

theorem transition_byzantine {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        ¬ HonestDest st tr)
    (h2 : QueryMatchesDest st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    interpretExtraAt st' = AbstractLog.nextBase (apcall codec) crypto
      codec ast atr := by
  intro st' apcall ast atr
  have SE := step_extra pcall0 cparams crypto codec st tr qy
  obtain ⟨hl, hnh⟩ := h1
  have hF : ¬ FrozenTick pcall0 cparams crypto codec st tr := by
    revert hl; unfold FrozenTick; cases tr.base <;> simp
  have he : st'.extra = st.extra := by
    apply same_extra st st' SE.1
    intro k hk
    have hs : Dafny.IMap.Mem st'.extra k := (SE.1 k).2 hk
    have h := SE.2.2 hF k hk
    simp only [st'] at hs h ⊢
    rcases hx :
        (simNext pcall0 cparams crypto codec st tr qy).extra k with _ | x'
    · simp [Dafny.IMap.Mem, hx] at hs
    · rw [hx] at h; simp only [] at h ⊢
      rw [h]; exact byzantine_slot_step pcall0 cparams crypto codec st tr qy k
          ⟨hl, hnh⟩ h2 hk
  have hX : interpretExtraAt st' =
      interpretExtraAt st := by simp only [interpretExtraAt, he]
  rw [hX]
  have AE : ast.extra = interpretExtraAt st := rfl
  simp only [AbstractLog.nextBase_old]
  revert hl hnh
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro h; exact h.elim
  intro _ hnh
  have hnd : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
    simpa [HonestDest, htb] using hnh
  have hand : ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
    rintro ⟨h1', h2'⟩
    have hl' :
        dest < st.nodes.length := by rw [← ast_nodes_length codec st]; exact h1'
    rw [ast_is_some codec st dest hl'] at h2'
    exact hnd ⟨hl', h2'⟩
  simp only [hand, not_false_eq_true, ↓reduceIte, AE]

theorem toMsg_uniq_t {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (k k' : SeqNum) (h : ToMsg codec tr k)
    (h' : ToMsg codec tr k') : k = k' := by
  unfold ToMsg at h h'
  revert h h'
  rcases tr.base with g | ⟨dest, ctx, l⟩
  · simp
  · cases l with
    | message created src msg presigs =>
      simp only []
      cases codec.dec msg with
      | none => simp
      | some v => intro h h'; rw [← h, ← h']
    | _ => simp

theorem decisionWitness_some_t {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M)) (st' : State P) (tr : Transition P Nonce)
    (h : (decisionWitness pcall0 codec st' tr).isSome = true) :
    ToMsg codec tr (decisionWitness pcall0 codec st' tr).get!.1 ∧
    ∃ e, st'.extra (decisionWitness pcall0 codec st' tr).get!.1 = some e ∧
      e.decided = some (decisionWitness pcall0 codec st' tr).get!.2.2 := by
  revert h
  unfold decisionWitness ToMsg
  rcases tr.base with g | ⟨dest, ctx, l⟩
  · simp
  · cases l with
    | message created src msg presigs =>
      simp only []
      cases codec.dec msg with
      | none => simp
      | some v =>
        simp only []
        rcases hx : st'.extra v.1 with _ | e
        · simp
        · simp only []
          split_ifs with hw
          · intro _
            simp only [Option.get!_some, true_and]
            refine ⟨e, hx, ?_⟩
            exact (Option.some_get! _ hw.1).symm
          · simp
    | _ => simp

theorem decisionWitness_of_t {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (st' : State P) (tr : Transition P Nonce) (k : SeqNum)
    (x' : AbstractSlotMultiview.ExtraState P)
    (h1 : ToMsg codec tr k) (h2 : st'.extra k = some x')
    (h3 : x'.decided.isSome = true)
    (h4 : ∃ w : Nat, (pcall0 (JoinProgram.codecAt codec k)).certified x'.priv w =
      some x'.decided.get!) :
    ∃ w, decisionWitness pcall0 codec st' tr = some (k, w, x'.decided.get!) ∧
      (pcall0 (JoinProgram.codecAt codec k)).certified x'.priv w =
        some x'.decided.get! := by
  revert h1
  unfold decisionWitness ToMsg
  rcases tr.base with g | ⟨dest, ctx, l⟩
  · simp
  · cases l with
    | message created src msg presigs =>
      simp only []
      cases codec.dec msg with
      | none => simp
      | some v =>
        intro hv
        simp only [] at hv
        subst hv
        simp only [h2]
        have hw : x'.decided.isSome = true ∧ ∃ w : Nat,
            (pcall0 (JoinProgram.codecAt codec v.1)).certified x'.priv w =
              some x'.decided.get! := ⟨h3, h4⟩
        split_ifs
        exact ⟨_, rfl, Classical.choose_spec hw.2⟩
    | _ => simp

theorem step_log_inside_gate {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (st' : State P)
    (tr : Transition P Nonce) (h1 : SlotsInState st.extra)
    (h2 : ∀ key, Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key)
    (h3 : ∀ key (hk : Dafny.IMap.Mem st.extra key),
      match st'.extra key with
      | some x' =>
        let x := Dafny.IMap.get st.extra key hk
        (x.decided.isSome = true → x'.decided = x.decided) ∧
        (x.decided.isNone = true ∧ ¬ ToMsg codec tr key →
            x'.decided.isNone = true) ∧
        (x.decided.isNone = true ∧ x'.decided.isSome = true →
          (∃ w : Nat, (pcall0 (JoinProgram.codecAt codec key)).certified
            x'.priv w = some x'.decided.get!) ∧
          (x'.decided.get!.isSome = true → x'.decided.get!.get! ∈ x'.vals))
      | none => False) :
    let d := decisionWitness pcall0 codec st' tr
    let log := logOf st.extra
    logOf st'.extra =
      (if d.isSome = true ∧ ¬ Dafny.IMap.Mem log d.get!.1 ∧
          (interpretPrivateCall pcall0 codec).certified st'.extra d.get!.1
            d.get!.2.1 = some d.get!.2.2 ∧
          (d.get!.2.2.isSome = true → d.get!.2.2.get! ∈ valsOf st'.extra) then
        Dafny.IMap.update log d.get!.1 d.get!.2.2
      else log) := by
  intro d log
  have hx : ∀ k, ∃ x x', st.extra k = some x ∧ st'.extra k = some x' ∧
      (x.decided.isSome = true → x'.decided = x.decided) ∧
      (x.decided.isNone = true ∧ ¬ ToMsg codec tr k →
          x'.decided.isNone = true) ∧
      (x.decided.isNone = true ∧ x'.decided.isSome = true →
        (∃ w : Nat, (pcall0 (JoinProgram.codecAt codec k)).certified
          x'.priv w = some x'.decided.get!) ∧
        (x'.decided.get!.isSome = true → x'.decided.get!.get! ∈ x'.vals)) := by
    intro k
    have hk := h1 k
    have H := h3 k hk
    rcases hx' : st'.extra k with _ | x'
    · rw [hx'] at H; exact H.elim
    rw [hx'] at H
    exact ⟨_, x', Dafny.IMap.get_eq _ _ hk, rfl, H⟩
  have hlogk : ∀ k, ¬ ToMsg codec tr k → logOf st'.extra k = log k := by
    intro k hk
    obtain ⟨x, x', hxk, hx'k, hA, hB, -⟩ := hx k
    simp only [log, logOf, hxk, hx'k]
    by_cases hd : x.decided.isSome = true
    · rw [hA hd]
    · have hn : x.decided.isNone = true := by simpa using hd
      have hn' := hB ⟨hn, hk⟩
      have hd' : ¬ x'.decided.isSome = true := by simpa using hn'
      simp only [hd, hd', Bool.false_eq_true, ↓reduceIte]
  split_ifs with hc
  · obtain ⟨htm, e, he, hed⟩ := decisionWitness_some_t pcall0 codec st' tr hc.1
    funext k
    by_cases hk : k = d.get!.1
    · subst hk
      rw [Dafny.IMap.update_same]
      simp only [logOf]
      rw [show st'.extra d.get!.1 = some e from he]
      simp
        only [show e.decided = some d.get!.2.2 from hed,
               Option.isSome_some, ↓reduceIte,
        Option.get!_some]
    · rw [Dafny.IMap.update_ne _ _ _ _ hk]
      exact hlogk k (fun h => hk (toMsg_uniq_t codec tr k _ h htm))
  · funext k
    by_cases hk : ToMsg codec tr k
    · obtain ⟨x, x', hxk, hx'k, hA, -, hD⟩ := hx k
      simp only [log, logOf, hxk, hx'k]
      by_cases hd : x.decided.isSome = true
      · rw [hA hd]
      · have hn : x.decided.isNone = true := by simpa using hd
        by_cases hd' : x'.decided.isSome = true
        · exfalso
          obtain ⟨hw, hv⟩ := hD ⟨hn, hd'⟩
          obtain ⟨w, hdw, hwc⟩ :=
              decisionWitness_of_t pcall0 codec st' tr k x' hk hx'k hd' hw
          apply hc
          simp only [d, hdw, Option.isSome_some, Option.get!_some, true_and]
          refine ⟨?_, ?_, ?_⟩
          · simp [Dafny.IMap.Mem, log, logOf, hxk, hd]
          · simp only [interpretPrivateCall, privateCertified, hx'k]
            exact hwc
          · intro hs
            exact ⟨k, by simp only [hx'k]; exact hv hs⟩
        · simp only [hd, hd', Bool.false_eq_true, ↓reduceIte]
    · exact hlogk k hk

theorem slot_honest_t {P : Type} (st : State P) (key : SeqNum)
    (hk : Dafny.IMap.Mem st.extra key) (h1 : InvarAt st) (dest : Nat)
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    dest < (slotSt st key hk).nodes.length ∧
      (slotSt st key hk).nodes[dest]!.isSome = true := by
  refine ⟨by simpa [slotSt, ProofBuilder.nodesOverNat] using h.1, ?_⟩
  show (ProofBuilder.nodesOverNat st.nodes key)[dest]!.isSome = true
  rw [slot_is_some st key dest h1.2.1 h.1]; exact h.2

theorem slotExtraNext_honest_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : Dafny.IMap.Mem st.extra key) :
    ((slotTr pcall0 cparams crypto codec st tr qy key).base = .global .noop ∧
      slotExtraNext pcall0 cparams crypto codec st tr qy key h4 =
        Dafny.IMap.get st.extra key h4) ∨
    ((match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ dest _ _ => dest < (slotSt st key h4).nodes.length ∧
          (slotSt st key h4).nodes[dest]!.isSome = true ∧
          (match tr.base with | .local_ dest' _ _ => dest =
                               dest' | .global _ => False)
      | .global _ => False) ∧
      slotExtraNext pcall0 cparams crypto codec st tr qy key h4 =
        AbstractSlotMultiview.nextExtra (pcall0 (JoinProgram.codecAt codec key))
          crypto (JoinProgram.codecAt codec key) (slotSt st key h4)
          (slotTr pcall0 cparams crypto codec st tr qy key)) := by
  have S := slotTr_shape pcall0 cparams crypto codec st tr qy key h2
  revert h3 S
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro h _; simp [HonestDest, htb] at h
  intro hh S
  have hb := S.2.2
  simp only [] at hb
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simpa [HonestDest, htb] using hh
  have hd' := slot_honest_t st key h4 h1 dest hd
  rcases slotBaseAt_dest_t pcall0 cparams crypto codec tr qy key dest ctx l
      htb with hs | ⟨kctx, l', hs⟩
  · left
    rw [hb, hs]
    exact ⟨rfl, by simp only [slotExtraNext, hb, hs]⟩
  · right
    rw [hb, hs]
    refine ⟨⟨hd'.1, hd'.2, rfl⟩, ?_⟩
    simp only [slotExtraNext, hb, hs, AbstractSlotMultiview.nextBase_old, hd',
      not_true_eq_false, and_self, ↓reduceIte]

theorem slot_priv_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : Dafny.IMap.Mem st.extra key) : AbstractSlotMultiview.CertxMonotonic
      (pcall0 (JoinProgram.codecAt codec key))
      (Dafny.IMap.get st.extra key h4).priv
      (slotExtraNext pcall0 cparams crypto codec st tr qy key h4).priv := by
  rcases slotExtraNext_honest_t pcall0 cparams crypto codec st tr qy key
      h1 h2 h3 h4 with
    ⟨-, he⟩ | ⟨-, he⟩
  · rw [he]; exact slot_certxMonotonic_refl _ _
  · rw [he]
    exact slot_nextPriv_monotonic _ (slotSt st key h4) _

theorem step_slot_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (hF : ¬ FrozenTick pcall0 cparams crypto codec st tr)
    (hk : Dafny.IMap.Mem st.extra key) :
    (simNext pcall0 cparams crypto codec st tr qy).extra key =
      some (slotExtraNext pcall0 cparams crypto codec st tr qy key hk) := by
  have SE := step_extra pcall0 cparams crypto codec st tr qy
  have hs :
      Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra key :=
    (SE.1 key).2 hk
  have h := SE.2.2 hF key hk
  rcases hx :
      (simNext pcall0 cparams crypto codec st tr qy).extra key with _ | x'
  · simp [Dafny.IMap.Mem, hx] at hs
  · rw [hx] at h; simp only [] at h; rw [h]

theorem honest_not_frozen_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (h : HonestDest st tr) :
    ¬ FrozenTick pcall0 cparams crypto codec st tr := by
  revert h; unfold HonestDest FrozenTick; cases tr.base <;> simp

theorem log_priv_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr) :
    AbstractLog.CertxMonotonic (interpretPrivateCall pcall0 codec) st.extra
      (simNext pcall0 cparams crypto codec st tr qy).extra := by
  intro num e kind cert hs
  simp only [interpretPrivateCall, privateCertx] at hs ⊢
  rcases hx : st.extra num with _ | x
  · rw [hx] at hs; simp at hs
  rw [hx] at hs
  have hk : Dafny.IMap.Mem st.extra num := by simp [Dafny.IMap.Mem, hx]
  rw [step_slot_t pcall0 cparams crypto codec st tr qy num
      (honest_not_frozen_t pcall0 cparams crypto codec st tr h3) hk]
  have M := slot_priv_step pcall0 cparams crypto codec st tr qy num h1 h2 h3 hk
  have hg : Dafny.IMap.get st.extra num hk = x := by simp [Dafny.IMap.get, hx]
  rw [hg] at M
  exact M e kind cert hs

theorem slotx_toMsg_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (tr : Transition P Nonce)
    (key : SeqNum) (dest : NodeID) (ctx : LogAPI.Context)
    (created : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (htb : tr.base = .local_ dest ctx (.message created src msg presigs)) :
    (interpretPrivateCall pcall0 codec).slotx msg = some key ↔
      ToMsg codec tr key := by
  simp only [ToMsg, htb, interpretPrivateCall, privateSlotOf]
  cases codec.dec msg with
  | none => simp
  | some v => simp

theorem proposed_at_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (key : SeqNum)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : atr.base = tr.base) :
    (ToMsg codec tr key → key ∉ AbstractLog.proposed
        (interpretPrivateCall pcall0 codec) atr) ∧
    (match tr.base with
     | .local_ _ ctx l =>
       ¬ ToMsg codec tr key →
         (key ∈ AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr ↔
           ((¬ match l with | .timeout _ => True | _ => False) ∧
            key ∈ iterOf (ctx.proposals ())))
     | .global _ => True) := by
  revert h1
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro h; exact h.elim
  intro _
  simp only []
  cases l with
  | timeout t =>
    have hP : AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr =
        ∅ := by simp [AbstractLog.proposed, h2, htb]
    simp [hP]
  | interrupt =>
    have hnt : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
    refine ⟨fun h => absurd h hnt, fun _ => ?_⟩
    by_cases hD : DistinctSlots (ctx.proposals ())
    all_goals have hDA : AbstractLog.DistinctSlots (ctx.proposals ()) ↔
        DistinctSlots (ctx.proposals ()) := Iff.rfl
    · have hP : AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr =
          {n | n ∈ AbstractLog.slotsOf (ctx.proposals ())} := by
        simp [AbstractLog.proposed, h2, htb, hD, hDA]
      rw [hP, iterOf_distinct _ hD, slots_in]; simp
    · have hP : AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr =
          ∅ := by simp [AbstractLog.proposed, h2, htb, hD, hDA]
      rw [hP, iterOf_repeated _ hD]; simp
  | message created src msg presigs =>
    have hx :=
        slotx_toMsg_t pcall0 codec tr key dest ctx created src msg presigs htb
    by_cases hD : DistinctSlots (ctx.proposals ())
    all_goals have hDA : AbstractLog.DistinctSlots (ctx.proposals ()) ↔
        DistinctSlots (ctx.proposals ()) := Iff.rfl
    · have hP : AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr =
          {n | n ∈ AbstractLog.slotsOf (ctx.proposals ()) ∧
            (interpretPrivateCall pcall0 codec).slotx msg ≠ some n} := by
        simp [AbstractLog.proposed, h2, htb, hD, hDA]
      rw [hP, iterOf_distinct _ hD, slots_in]
      refine ⟨fun ht hin => hin.2 (hx.2 ht), fun hnt => ?_⟩
      simp only [Set.mem_ofPred_eq, not_false_eq_true, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hnt (hx.1 h')⟩⟩
    · have hP : AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr =
          ∅ := by simp [AbstractLog.proposed, h2, htb, hD, hDA]
      rw [hP, iterOf_repeated _ hD]; simp

theorem proposalValue_at (props : List LogAPI.Proposal) (num : SeqNum)
    (h1 : (LogImplementation.proposalAt props num).isSome = true) :
    AbstractLog.proposalValue props num =
      (LogImplementation.proposalAt props num).get!.2.1 := by
  induction props with
  | nil => simp [LogImplementation.proposalAt] at h1
  | cons p ps ih =>
    rw [LogImplementation.proposalAt] at h1 ⊢
    rw [AbstractLog.proposalValue]
    by_cases hp : p.1 = num
    · simp [hp]
    · simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
        List.getElem_cons_zero, hp,
        ↓reduceIte, List.drop_succ_cons, List.drop_zero] at h1 ⊢
      exact ih h1

theorem qv_matches_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    QueryMatchesDest st tr qy := by
  unfold QueryMatchesDest HonestDest
  have h1 := h.1
  revert h1
  cases tr.base with
  | global g => intro _; trivial
  | local_ dest ctx l => intro h1; exact h1.symm

theorem leader_eq_t {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (hk : Dafny.IMap.Mem st.extra key)
    (e : Nat) (h1 : InvarAt st) :
    AbstractSlotMultiview.leader (slotSt st key hk).extra.params
      (slotSt st key hk).nodes.length e = AbstractLog.leaderOf
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) e := by
  obtain ⟨-, -, ⟨h0, hagree⟩⟩ := h1
  have hp : (slotSt st key hk).extra.params =
      (slotSt st 0 h0).extra.params := by
    have := hagree key
    rw [slotSt_extra st key hk] at this
    exact this
  have hpa :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).extra.params.leader0 = (slotSt st 0 h0).extra.params.leader0 := by
    show (interpretParams st.extra).leader0 = _
    unfold interpretParams
    rw [slotSt_extra st 0 h0]
  have hlen : (slotSt st key hk).nodes.length = st.nodes.length := by
    simp [slotSt, ProofBuilder.nodesOverNat]
  unfold AbstractLog.leaderOf AbstractSlotMultiview.leader
  rw [hp, hpa, hlen, ast_nodes_length]

theorem iterOf_sub_t (props : List LogAPI.Proposal) (num : SeqNum)
    (h : num ∈ iterOf props) : num ∈ LogImplementation.slots props := by
  unfold iterOf at h
  dsimp only at h
  split_ifs at h
  · exact h
  · simp at h

theorem slotInterrupt_t (props : List LogAPI.Proposal) (ctx : LogAPI.Context)
    (num : SeqNum) (h : num ∈ iterOf props) :
    (match (LogImplementation.contextMap props ctx num).interrupt () with
     | .propose _ _ => True | .noop => False) ∧
    (match (LogImplementation.contextMap props ctx num).interrupt () with
     | .propose val _ => val | .noop => default) =
         AbstractLog.proposalValue props num := by
  have hs := proposalAt_some props num (iterOf_sub_t props num h)
  rw [proposalValue_at props num hs]
  simp [LogImplementation.contextMap, LogImplementation.slotInterrupt, hs]

theorem round_local_t {P Nonce : Type}
    (apcall : AbstractLog.PrivateCall (Private P))
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (ast : AbstractLog.State (Private P))
    (atr : AbstractLog.Transition (Private P) Nonce)
    (key : SeqNum) (e : Nat) (dest : NodeID)
    (kctx : SlotMultiviewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (ctx : LogAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (LH : AbstractSlotMultiview.LeaderHonest stk e ↔
        AbstractLog.LeaderHonest ast e)
    (LE : AbstractSlotMultiview.leader stk.extra.params stk.nodes.length e =
      AbstractLog.leaderOf ast e)
    (PA : AbstractSlotMultiview.ProposeAt trk e ↔ AbstractLog.ProposeAt
        apcall atr key e) (hstop : kctx.stop = ctx.stop)
    (hpert : (match l' with | .message _ _ _ _ => True | _ => False) →
      (stk.extra.sent e).isSome = true →
      match l with
      | .message _ _ msg _ =>
        apcall.slotx msg = some key ∧ (ast.extra.sent (key, e)).isSome = true
      | _ => False)
    (hval : AbstractSlotMultiview.ProposeAt trk e →
      (match kctx.interrupt () with
       | .propose val _ => val
       | .noop => default) = AbstractLog.proposalValue (ctx.proposals ()) key)
    (hret : kctx.retire = true → key < ctx.low)
    (hLR : AbstractSlotMultiview.LeaderRetired stk e →
        AbstractLog.LeaderRetired ast key e)
    (hb : trk.base = .local_ dest kctx l')
        (hab : atr.base = .local_ dest ctx l) :
    kctx.stop = ctx.stop ∧
    (AbstractSlotMultiview.ProposeAt trk e ↔ AbstractLog.ProposeAt
        apcall atr key e) ∧
    (AbstractSlotMultiview.HonestProposeAt stk trk e ↔
      AbstractLog.HonestProposeAt apcall ast atr key e) ∧
    (AbstractSlotMultiview.PerturbAt stk trk e → AbstractLog.PerturbAt apcall
        ast atr key e) ∧
    (AbstractSlotMultiview.HonestProposeAt stk trk e →
      (match kctx.interrupt () with
       | .propose val _ => val
       | .noop => default) =
           AbstractLog.proposalValue (ctx.proposals ()) key) := by
  rcases trk with ⟨tb, ta⟩
  rcases atr with ⟨ab, aa⟩
  simp only at hb hab
  subst hb hab
  refine ⟨hstop, PA, ?_, ?_, fun h => hval h.1⟩
  · unfold AbstractSlotMultiview.HonestProposeAt AbstractLog.HonestProposeAt
    rw [PA, LH]
    simp only [LE]
  · unfold AbstractSlotMultiview.PerturbAt AbstractLog.PerturbAt
    simp only []
    rintro (h | h | ⟨h, hs⟩ | h | h)
    · exact Or.inl (fun h' => h (LH.2 h'))
    · exact Or.inr (Or.inl (PA.1 h))
    · exact Or.inr (Or.inr (Or.inl (hpert h hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hret h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hLR h))))

theorem round_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (e : Nat) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      let apcall := interpretPrivateCall pcall0 codec
      let trk := slotTr pcall0 cparams crypto codec st tr qy key
      let stk := slotSt st key hk
      (AbstractSlotMultiview.LeaderHonest stk e ↔
          AbstractLog.LeaderHonest ast e) ∧
      AbstractSlotMultiview.leader stk.extra.params stk.nodes.length e =
        AbstractLog.leaderOf ast e ∧
      ((¬ match trk.base with | .local_ _ _ _ => True | .global _ => False) →
        ¬ AbstractLog.HonestProposeAt apcall ast atr key e ∧
        ¬ AbstractLog.ProposeAt apcall atr key e) ∧
      (match trk.base, tr.base with
       | .local_ _ ctxk _, .local_ _ ctx _ =>
         ctxk.stop = ctx.stop ∧
         (AbstractSlotMultiview.ProposeAt trk e ↔ AbstractLog.ProposeAt
             apcall atr key e) ∧
         (AbstractSlotMultiview.HonestProposeAt stk trk e ↔
           AbstractLog.HonestProposeAt apcall ast atr key e) ∧
         (AbstractSlotMultiview.PerturbAt stk trk e → AbstractLog.PerturbAt
             apcall ast atr key e) ∧
         (AbstractSlotMultiview.HonestProposeAt stk trk e →
           (match ctxk.interrupt () with
            | .propose val _ => val
            | .noop => default) =
                AbstractLog.proposalValue (ctx.proposals ()) key)
       | _, _ => True) := by
  have hk := h1.1 key
  refine ⟨hk, ?_⟩
  intro ast atr apcall trk stk
  obtain ⟨_, LH⟩ := leaderHonest_match codec st key e h1
  have LE := leader_eq_t codec st key hk e h1
  have S := slotTr_shape pcall0 cparams crypto codec st tr qy key h2
  have hab : atr.base = tr.base := rfl
  have hl :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have PA := proposed_at_t pcall0 codec tr atr key hl hab
  have hbk := S.2.2
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at hl; exact hl.elim
  rw [htb] at hbk PA
  simp only [] at hbk PA
  replace hab : atr.base = .local_ dest ctx l := htb
  have hq : qy.isSome = true := by
    have := h2; simp only [QueryMatchesDest, htb] at this; exact this.2 h3
  have hctx : slotCtxAt pcall0 cparams crypto codec tr qy key =
      LogImplementation.contextMap (ctx.proposals ()) ctx key := by
    simp [slotCtxAt, htb, hq]
  have hLPA : AbstractLog.ProposeAt apcall atr key e ↔
      key ∈ AbstractLog.proposed apcall atr ∧ ctx.epoch = e := by
    simp only [AbstractLog.ProposeAt, hab]
  have hLHP : AbstractLog.HonestProposeAt apcall ast atr key e →
      AbstractLog.ProposeAt apcall atr key e := fun h => h.1
  have hsent : (ast.extra.sent (key, e)).isSome =
      (stk.extra.sent e).isSome := by
    show (sentOf st.extra (key, e)).isSome =
        ((slotSt st key hk).extra.sent e).isSome
    simp only [sentOf, slotSt_extra st key hk]
    by_cases hs : ((slotSt st key hk).extra.sent e).isSome = true <;> simp [hs]
  have hstop : (LogImplementation.contextMap (ctx.proposals ()) ctx key).stop =
      ctx.stop := rfl
  have hLR : AbstractSlotMultiview.LeaderRetired stk e →
      AbstractLog.LeaderRetired ast key e := by
    intro h
    obtain ⟨_, _, RL⟩ := retired_match codec st key e h1
    have h' := (AbstractSlotMultiview.leaderRetired_iff _ _).1 h
    exact (RL (LH.1
        ((AbstractSlotMultiview.leaderHonest_iff _ _).2 ⟨h'.1, h'.2.1⟩))).2 h
  have hret : (LogImplementation.contextMap (ctx.proposals ()) ctx key).retire =
      true → key < ctx.low := by
    intro h; simpa [LogImplementation.contextMap] using h
  refine ⟨LH, LE, ?_, ?_⟩
  ·
    intro hnl
    suffices hn :
        ¬ AbstractLog.ProposeAt apcall atr key e from ⟨fun h => hn (hLHP h), hn⟩
    rw [hLPA]
    rintro ⟨hin, -⟩
    have hb := hbk
    simp only [slotBaseAt, htb] at hb
    cases l with
    | timeout t => rw [hb] at hnl; exact hnl trivial
    | _ =>
      by_cases ht : ToMsg codec tr key
      · exact PA.1 ht hin
      · have hi := (PA.2 ht).1 hin
        simp only [ht, hq, true_and, hi.2, ↓reduceIte] at hb
        rw [hb] at hnl; exact hnl trivial
  · have hb := hbk
    simp only [slotBaseAt, htb, hctx] at hb
    cases l with
    | timeout t =>
      rw [hb]
      have hnt : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
      have hn : ¬ AbstractLog.ProposeAt apcall atr key e := by
        rw [hLPA]; rintro ⟨hin, -⟩; exact ((PA.2 hnt).1 hin).1 trivial
      apply round_local_t apcall stk trk ast atr key e dest _ _ ctx _ LH LE _
          hstop _ _ hret hLR hb hab
      · exact
            ⟨fun h => by simp [AbstractSlotMultiview.ProposeAt, trk, hb]
                          at h, fun h => absurd h hn⟩
      · intro h; exact h.elim
      · intro h; simp [AbstractSlotMultiview.ProposeAt, trk, hb] at h
    | interrupt =>
      have hnt : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
      simp only [hnt, hq, true_and, ↓reduceIte] at hb
      by_cases hi : key ∈ iterOf (ctx.proposals ())
      · simp only [hi, ↓reduceIte] at hb
        rw [hb]
        have SI := slotInterrupt_t (ctx.proposals ()) ctx key hi
        apply round_local_t apcall stk trk ast atr key e dest _ _ ctx _ LH LE _
            hstop _ _ hret hLR hb hab
        · rw [hLPA, (PA.2 hnt)]
          simp only [AbstractSlotMultiview.ProposeAt, trk, hb]
          have SI1 := SI.1; simp only [LogImplementation.contextMap] at SI1
          simp only [hi, LogImplementation.contextMap]
          exact ⟨fun h => ⟨⟨not_false, trivial⟩, h.2⟩, fun h => ⟨SI1, h.2⟩⟩
        · intro h; exact h.elim
        · intro _; exact SI.2
      · simp only [hi, ↓reduceIte] at hb
        rw [hb]
        trivial
    | message created src msg presigs =>
      by_cases ht : ToMsg codec tr key
      · simp only [ht, ↓reduceIte] at hb
        rw [hb]
        have hn : ¬ AbstractLog.ProposeAt apcall atr key e := by
          rw [hLPA]; rintro ⟨hin, -⟩; exact PA.1 ht hin
        apply round_local_t apcall stk trk ast atr key e dest _ _ ctx _ LH LE _
            hstop _ _ hret hLR hb hab
        · exact
              ⟨fun h => by simp [AbstractSlotMultiview.ProposeAt, trk, hb]
                            at h, fun h => absurd h hn⟩
        · intro _ hs
          refine ⟨(slotx_toMsg_t pcall0 codec tr key dest ctx created src msg
              presigs htb).2 ht, ?_⟩
          rw [hsent]; exact hs
        · intro h; simp [AbstractSlotMultiview.ProposeAt, trk, hb] at h
      · simp only [ht, hq, true_and, ↓reduceIte] at hb
        by_cases hi : key ∈ iterOf (ctx.proposals ())
        · simp only [hi, ↓reduceIte] at hb
          rw [hb]
          have SI := slotInterrupt_t (ctx.proposals ()) ctx key hi
          apply round_local_t apcall stk trk ast atr key e dest _ _ ctx _ LH LE
              _ hstop _ _ hret hLR hb hab
          · rw [hLPA, (PA.2 ht)]
            simp only [AbstractSlotMultiview.ProposeAt, trk, hb]
            have SI1 := SI.1; simp only [LogImplementation.contextMap] at SI1
            simp only [hi, LogImplementation.contextMap]
            exact ⟨fun h => ⟨⟨not_false, trivial⟩, h.2⟩, fun h => ⟨SI1, h.2⟩⟩
          · intro h; exact h.elim
          · intro _; exact SI.2
        · simp only [hi, ↓reduceIte] at hb
          rw [hb]
          trivial

theorem ccertAfter_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (id : NodeID) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True
      | .global _ => False) :
    ∃ hk : Dafny.IMap.Mem st.extra key, Dafny.IMap.Mem st.nodes[id]!.get! key ∧
      (let st' := simNext pcall0 cparams crypto codec st tr qy
       let codeck := JoinProgram.codecAt codec key
       let stk := slotSt st key hk
       id < stk.nodes.length ∧ stk.nodes[id]!.isSome = true ∧
       st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
       Dafny.IMap.Mem st'.nodes[id]!.get! key ∧
       AbstractSlotMultiview.ccertAfter (pcall0 codeck) crypto codeck stk
           (slotTr pcall0 cparams crypto codec st tr qy key) id
             stk.nodes[id]!.get! =
         (st'.nodes[id]!.get! key).get!.ccert) := by
  have hk := h1.1 key
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := h1.2.1 id key h4
  refine ⟨hk, hm, ?_⟩
  intro st' codeck stk
  have hl :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  obtain ⟨hlen, hs', hmem, hval⟩ :=
      stepNode_key pcall0 cparams crypto codec st tr qy id key hl h4
  have hsn : stk.nodes[id]! = some (st.nodes[id]!.get! key).get! :=
    slotNode_at st key id hk h4.1 h4.2 hm
  refine ⟨by simpa [stk, slotSt, ProofBuilder.nodesOverNat] using h4.1, by rw
                                                                            [hsn]; rfl, hlen,
    hs', hmem.2 ⟨hk, hm⟩, ?_⟩
  simp only [st']
  rw [hval ⟨hk, hm⟩]
  revert h5
  rcases hb :
      (slotTr pcall0 cparams crypto codec st tr qy key).base with g | ⟨d, c, l⟩
  · intro h; exact h.elim
  intro _
  simp only [slotNodeNext, AbstractSlotMultiview.ccertAfter,
      AbstractSlotMultiview.nextNode, hb]
  rw [hsn]
  simp only [Option.get!_some]
  split_ifs <;> rfl

def logDoneAfter {P M Nonce : Type}
    (apcall : AbstractLog.PrivateCall (Private P))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (ast : AbstractLog.State (Private P))
    (atr : AbstractLog.Transition (Private P) Nonce) (id : NodeID) :
    Set SeqNum :=
  match atr.base with
  | .local_ dest _ _ =>
    if id = dest then
      (AbstractLog.nextNodeLocal apcall crypto codec ast atr
          ast.nodes[id]!.get!).done
    else
      ast.nodes[id]!.get!.done
  | .global _ => ast.nodes[id]!.get!.done

theorem stepCommit_toMsg_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (h : (stepCommit pcall0 crypto codec st tr).isSome = true) :
    ToMsg codec tr (stepCommit pcall0 crypto codec st tr).get!.1 := by
  revert h
  unfold stepCommit ToMsg
  rcases tr.base with g | ⟨dest, ctx, l⟩
  · simp
  · cases l with
    | message created src msg presigs =>
      simp only [EnumeratedNetwork.transitionEvent, AbstractLog.commitAt,
        interpretPrivateCall, privateCommit, slotCommit]
      cases codec.dec msg with
      | none => simp
      | some v =>
        simp only []
        cases st.extra v.1 with
        | none => simp
        | some x => simp only []; split_ifs <;> simp
    | _ => simp [EnumeratedNetwork.transitionEvent, AbstractLog.commitAt]

theorem toMsg_slot_local_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h2 : QueryMatchesDest st tr qy) (h : ToMsg codec tr key) :
    match (slotTr pcall0 cparams crypto codec st tr qy key).base with
    | .local_ _ _ _ => True | .global _ => False := by
  have S := (slotTr_shape pcall0 cparams crypto codec st tr qy key h2).2.2
  revert S h
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro h; simp [ToMsg, htb] at h
  intro h S
  simp only [] at S
  rw [S]
  unfold slotBaseAt
  rw [htb]
  cases l with
  | message created src msg presigs => simp [h]
  | _ => simp [ToMsg, htb] at h

theorem slotTr_local_shape_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h2 : QueryMatchesDest st tr qy)
    (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l) :
    (slotTr pcall0 cparams crypto codec st tr qy key).base = .global .noop ∨
    ∃ kctx l', (slotTr pcall0 cparams crypto codec st tr qy key).base =
      .local_ dest kctx l' := by
  have S := (slotTr_shape pcall0 cparams crypto codec st tr qy key h2).2.2
  rw [htb] at S
  simp only [] at S
  rw [S]
  exact slotBaseAt_dest_t pcall0 cparams crypto codec tr qy key dest ctx l htb

theorem dest_ccert_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (htb : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (hcs : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) (hk : Dafny.IMap.Mem st.extra key)
    (hnr : ¬ AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key)) :
    let n := (st.nodes[dest]!.get! key).get!
    let n' := slotNodeNext pcall0 cparams crypto codec st tr qy dest n key hk
    let cres := stepCommit pcall0 crypto codec st tr
    (n'.ccert.isSome = true ↔
        (n.ccert.isSome = true ∨ (cres.isSome = true ∧ cres.get!.1 = key))) :=
      by
  intro n n' cres
  have h3 : HonestDest st tr := by simp only [HonestDest, htb]; exact hd
  have hm : Dafny.IMap.Mem st.nodes[dest]!.get! key := h1.2.1 dest key hd
  rcases slotTr_local_shape_t pcall0 cparams crypto codec st tr qy key h2
      dest ctx l htb with
    hb | ⟨kctx, l', hb⟩
  · have hn : n' = n := by simp only [n', slotNodeNext, hb]
    rw [hn]
    constructor
    · exact Or.inl
    · rintro (h | ⟨hs, hc⟩)
      · exact h
      · exfalso
        have := toMsg_slot_local_t pcall0 cparams crypto codec st tr qy key h2
          (hc ▸ stepCommit_toMsg_t pcall0 crypto codec st tr hs)
        rw [hb] at this; exact this
  · have hloc :
        match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ _ => True | .global _ => False := by rw [hb]; trivial
    have hsn : (slotSt st key hk).nodes[dest]! = some n :=
        slotNode_at st key dest hk hd.1 hd.2 hm
    have hn : n' = AbstractSlotMultiview.nextNodeLocal
        (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n := by
      simp only [n', slotNodeNext, hb, AbstractSlotMultiview.nextNode,
          ↓reduceIte]
    have NL :=
      (node_local_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
      (JoinProgram.codecAt codec key) (slotSt st key hk)
      (slotTr pcall0 cparams crypto codec st tr qy key) n hloc hnr).2.2.2.2
    obtain ⟨hk'', SC⟩ :=
        stepCommit_at pcall0 cparams crypto codec st tr qy key h1 h2 h3 hloc
    dsimp only at NL SC
    rw [hb] at NL
    simp only [] at NL
    rw [htb, hb] at SC
    simp only [] at SC
    obtain ⟨hchk, hcrt, -⟩ := SC
    rw [hn, NL, hchk]
    have hcrt' := hcrt
    simp only [cres]
    by_cases hc : n.ccert.isNone = true ∧
        AbstractSlotMultiview.CommitReceiveTransitionOk
        (JoinProgram.codecAt codec key) (pcall0 (JoinProgram.codecAt codec key))
        (slotSt st key hk).extra.priv dest
        (slotEvent crypto (slotTr pcall0 cparams crypto codec st tr qy key))
        (LogImplementation.checks key ctx.unseal_ ctx.checkEpoch ctx.merge)
    · rw [ite_true_t _ _ hc]
      simp only [Option.isSome_some, true_iff]
      exact Or.inr (hcrt'.1 hc.2)
    · rw [ite_false_t _ _ hc]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · by_cases hn0 : n.ccert.isSome = true
          · exact hn0
          · exfalso; apply hc
            exact ⟨by simpa using hn0, hcrt'.2 h⟩

theorem dest_ccert_ret_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (htb : tr.base = .local_ dest ctx l) (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (hcs : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) (hk : Dafny.IMap.Mem st.extra key)
    (hr : AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key)) :
    let n := (st.nodes[dest]!.get! key).get!
    let n' := slotNodeNext pcall0 cparams crypto codec st tr qy dest n key hk
    (n'.ccert.isSome = true → n.ccert.isSome = true) ∧
    ((match l with | .timeout _ => True | _ => False) →
        n'.ccert.isNone = true) := by
  intro n n'
  have S := (slotTr_shape pcall0 cparams crypto codec st tr qy key h2).2.2
  rw [htb] at S
  simp only [] at S
  rcases slotTr_local_shape_t pcall0 cparams crypto codec st tr qy key h2
      dest ctx l htb with
    hb | ⟨kctx, l', hb⟩
  · exfalso
    unfold AbstractSlotMultiview.Retiring at hr
    rw [hb] at hr
    exact hr
  · have hloc :
        match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ _ => True | .global _ => False := by rw [hb]; trivial
    have hn : n' = AbstractSlotMultiview.nextNodeLocal
        (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n := by
      simp only [n', slotNodeNext, hb, AbstractSlotMultiview.nextNode,
          ↓reduceIte]
    have NR :=
      (node_retiring_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
      (JoinProgram.codecAt codec key) (slotSt st key hk)
      (slotTr pcall0 cparams crypto codec st tr qy key) n hloc hr).2.2.2.2.2.1
    rw [← hn] at NR
    refine ⟨fun hs => ?_, fun ha => NR.2 ?_⟩
    · rw [NR.1 hs] at hs; exact hs
    · cases l with
      | timeout t => rw [S]; simp only [slotBaseAt, htb]
      | _ => exact ha.elim

theorem honestContextStep_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (h4 : atr.base = tr.base)
    (h : AbstractLog.HonestContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) : HonestDest st tr → AbstractLog.ContextStep
      (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr := by
  rw [AbstractLog.honestContextStep_iff] at h
  rw [h4] at h
  unfold HonestDest
  revert h
  cases tr.base with
  | global _ => intro _ h; exact h.elim
  | local_ dest _ _ =>
    intro hcs hd
    apply hcs
    refine ⟨by rw [ast_nodes_length]; exact hd.1, ?_⟩
    rw [ast_is_some codec st dest hd.1]; exact hd.2

theorem other_unchanged_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (id dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : AbstractSlotMultiview.Node) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (htb : tr.base = .local_ dest ctx l)
    (hid : id ≠ dest) (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (hcs : HonestDest st tr → AbstractLog.ContextStep
      (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) (hk : Dafny.IMap.Mem st.extra key) :
    slotNodeNext pcall0 cparams crypto codec st tr qy id n key hk = n := by
  rcases slotTr_local_shape_t pcall0 cparams crypto codec st tr qy key h2
      dest ctx l htb with
    hb | ⟨kctx, l', hb⟩
  · simp only [slotNodeNext, hb]
  · have hloc :
        match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ _ => True | .global _ => False := by rw [hb]; trivial
    simp only [slotNodeNext, hb, AbstractSlotMultiview.nextNode,
        hid, ↓reduceIte]

theorem logDoneAfter_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hcs' : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    ast.nodes.length = st.nodes.length ∧ ast.nodes[id]!.isSome = true ∧
    st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    logDoneAfter (interpretPrivateCall pcall0 codec) crypto codec ast atr id =
      doneOf st'.nodes[id]!.get! := by
  intro st' ast atr
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := h3; simp only [HonestDest, htb] at this; exact this
  have hl :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  have NS := step_nodes_shape pcall0 cparams crypto codec st tr qy
  have hs' :
      st'.nodes[id]!.isSome = true := by rw [NS.2.2.1 id h4.1]; exact h4.2
  refine ⟨ast_nodes_length codec st, by
      rw [ast_is_some codec st id h4.1]; exact h4.2, NS.2.1, hs', ?_⟩
  have hast : ast.nodes[id]!.get! = interpretNodeAt st.nodes[id]!.get! := by
    rw [ast_nodes_get codec st id h4.1]; simp
        only [h4.2, ↓reduceIte, Option.get!_some]
  have hab : atr.base = .local_ dest ctx l := htb
  have SK : ∀ key, Dafny.IMap.Mem st'.nodes[id]!.get! key ∧
      ∀ hk : Dafny.IMap.Mem st.extra key, (st'.nodes[id]!.get! key).get! =
          slotNodeNext pcall0 cparams crypto codec st tr qy id
          (st.nodes[id]!.get! key).get! key hk := by
    intro key
    obtain ⟨-, -, hmem, hval⟩ :=
        stepNode_key pcall0 cparams crypto codec st tr qy id key hl h4
    have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := h1.2.1 id key h4
    exact ⟨hmem.2 ⟨h1.1 key, hm⟩, fun hk => hval ⟨hk, hm⟩⟩
  unfold logDoneAfter
  rw [hab]
  simp only []
  by_cases hid : id = dest
  · subst hid
    simp only [↓reduceIte]
    unfold AbstractLog.nextNodeLocal
    rw [hab]
    simp only []
    have hres : AbstractLog.commitCtx
        (interpretPrivateCall pcall0 codec) ast.extra.priv
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) atr =
          stepCommit pcall0 crypto codec st tr := by
      unfold AbstractLog.commitCtx stepCommit; rw [hab]; rfl
    rw [hres, hast]
    have hdn : destNode st' tr = some st'.nodes[id]!.get! := by
      have hl' : id < st'.nodes.length := by rw [NS.2.1]; exact h4.1
      simp only [destNode, htb, hl', hs', and_self, ↓reduceIte]
    have hkd : atr.abs.kdone = doneOf st'.nodes[id]!.get! := by
      show
          (let d := destNode st' tr; if d.isSome =
            true then doneOf d.get! else ∅) = _
      simp only [hdn, Option.isSome_some, ↓reduceIte, Option.get!_some]
    ext key
    have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := h1.2.1 id key h4
    have hcn := (SK key).2 (h1.1 key)
    have SR :=
        slot_retiring pcall0 cparams crypto codec st tr atr qy key QM h3 rfl
    have hSR : AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key) ↔
        key ∈ AbstractLog.retired (interpretPrivateCall pcall0 codec)
          ast.time atr := by
      revert SR; dsimp only; rw [htb]; exact fun SR => SR.2.2
    have hkd' : key ∈ atr.abs.kdone ↔
        (st'.nodes[id]!.get! key).get!.ccert.isSome = true := by
      rw [hkd]; simp only [doneOf, Set.mem_ofPred_eq, (SK key).1, true_and]
    by_cases hret :
        key ∈ AbstractLog.retired (interpretPrivateCall pcall0 codec) ast.time
        atr
    · have DR :=
        dest_ccert_ret_t pcall0 cparams crypto codec st tr atr qy key id
        ctx l h1 QM htb rfl rfl hcs' (h1.1 key) (hSR.2 hret)
      simp only [] at DR
      rw [← hcn] at DR
      have hall' : (st'.nodes[id]!.get! key).get!.ccert.isSome = true →
          (match (generalizing := false)
              l with | .timeout _ => true | _ => false) = false := by
        intro hs
        cases l with
        | timeout t =>
          have := DR.2 trivial
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hs
          exact absurd hs (by simp)
        | _ => rfl
      by_cases hc : (stepCommit pcall0 crypto codec st tr).isSome = true
      · simp only [hc, ↓reduceIte, interpretNodeAt, doneOf, Set.mem_union,
          Set.mem_ofPred_eq,
          Set.mem_singleton_iff, (SK key).1, true_and, hm, hret,
            not_true_eq_false, false_or]
        rw [hkd']
        exact ⟨fun h => h.2.2, fun h => ⟨Or.inl (DR.1 h), hall' h, h⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, interpretNodeAt,
          doneOf, Set.mem_ofPred_eq,
          (SK key).1, true_and, hm, hret, not_true_eq_false, false_or]
        rw [hkd']
        exact ⟨fun h => h.2.2, fun h => ⟨DR.1 h, hall' h, h⟩⟩
    · have DC :=
        dest_ccert_t pcall0 cparams crypto codec st tr atr qy key id ctx l
        h1 QM htb hd rfl rfl hcs' (h1.1 key) (fun h => hret (hSR.1 h))
      simp only [] at DC
      rw [← hcn] at DC
      by_cases hc : (stepCommit pcall0 crypto codec st tr).isSome = true
      · simp only [hc, ↓reduceIte, interpretNodeAt, doneOf, Set.mem_union,
          Set.mem_ofPred_eq,
          Set.mem_singleton_iff, (SK key).1, true_and, hm, DC, hret,
            not_false_eq_true, true_or,
          and_true]
        rw [eq_comm (a := key)]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, interpretNodeAt,
          doneOf, Set.mem_ofPred_eq,
          (SK key).1, true_and, hm, DC, false_and, or_false, hret,
            not_false_eq_true, true_or,
          and_true]
  · simp only [hid, ↓reduceIte]
    rw [hast]
    ext key
    have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := h1.2.1 id key h4
    have hU := other_unchanged_t pcall0 cparams crypto codec st tr atr qy
      key id dest ctx l
      (st.nodes[id]!.get! key).get! h1 QM htb hid rfl rfl (fun _ => hcs')
      (h1.1 key)
    simp only [interpretNodeAt, doneOf, Set.mem_ofPred_eq,
        (SK key).1, hm, true_and]
    rw [(SK key).2 (h1.1 key), hU]

theorem all_committed_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True
      | .global _ => False)
    (h5 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      let codeck := JoinProgram.codecAt codec key
      (AbstractSlotMultiview.AllCommittedAfter (pcall0 codeck) crypto codeck
          (slotSt st key hk) (slotTr pcall0 cparams crypto codec st tr qy key) ↔
        AbstractLog.AllCommittedAfter (interpretPrivateCall pcall0 codec)
          crypto codec ast atr key) := by
  have hk := h1.1 key
  refine ⟨hk, ?_⟩
  intro ast atr codeck
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have SU : AbstractSlotMultiview.AllCommittedAfter (pcall0 codeck) crypto
      codeck (slotSt st key hk)
      (slotTr pcall0 cparams crypto codec st tr qy key) ↔
      ∀ id : Nat, id < (slotSt st key hk).nodes.length ∧
        (slotSt st key hk).nodes[id]!.isSome = true →
        (AbstractSlotMultiview.ccertAfter (pcall0 codeck) crypto codeck
          (slotSt st key hk)
          (slotTr pcall0 cparams crypto codec st tr qy key) id
          (slotSt st key hk).nodes[id]!.get!).isSome = true :=
    AbstractSlotMultiview.allCommittedAfter_iff _ _ _ _ _
  have LU : AbstractLog.AllCommittedAfter (interpretPrivateCall pcall0 codec)
      crypto codec ast atr
      key ↔ ∀ id : Nat, id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true →
        key ∈ logDoneAfter (interpretPrivateCall pcall0 codec) crypto
          codec ast atr id :=
    AbstractLog.allCommittedAfter_iff _ _ _ _ _ _
  rw [SU, LU]
  have hlenk : (slotSt st key hk).nodes.length = st.nodes.length := by
    simp [slotSt, ProofBuilder.nodesOverNat]
  have hsk : ∀ id, id < st.nodes.length →
      (slotSt st key hk).nodes[id]!.isSome = st.nodes[id]!.isSome :=
        fun id hid =>
    slot_is_some st key id h1.2.1 hid
  have hiff : ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      ((AbstractSlotMultiview.ccertAfter (pcall0 codeck) crypto codeck
        (slotSt st key hk) (slotTr pcall0 cparams crypto codec st tr qy key) id
        (slotSt st key hk).nodes[id]!.get!).isSome = true ↔
        key ∈ logDoneAfter (interpretPrivateCall pcall0 codec) crypto codec
          ast atr id) := by
    intro id hid
    obtain ⟨hk1, -, CA⟩ :=
        ccertAfter_at pcall0 cparams crypto codec st tr qy key id
        h1 QM h3 hid h4
    obtain ⟨-, -, -, -, LD⟩ :=
        logDoneAfter_at pcall0 cparams crypto codec st tr qy id h1 h2 h3 hid h5
    obtain ⟨-, -, -, -, hmem, hc⟩ := CA
    rw [hc]
    rw [LD]
    simp only [doneOf, Set.mem_ofPred_eq, hmem, true_and]
  constructor
  · intro H id hid
    have hl' :
        id < st.nodes.length := by rw [← ast_nodes_length codec st]; exact hid.1
    have hs : st.nodes[id]!.isSome =
        true := by rw [← ast_is_some codec st id hl']; exact hid.2
    exact (hiff id ⟨hl', hs⟩).1
        (H id ⟨by rw [hlenk]; exact hl', by rw [hsk id hl']; exact hs⟩)
  · intro H id hid
    have hl' : id < st.nodes.length := by rw [← hlenk]; exact hid.1
    have hs : st.nodes[id]!.isSome = true := by rw [← hsk id hl']; exact hid.2
    exact (hiff id ⟨hl', hs⟩).2 (H id ⟨by rw [ast_nodes_length]; exact hl',
      by rw [ast_is_some codec st id hl']; exact hs⟩)

theorem slot_stepped {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let st' := simNext pcall0 cparams crypto codec st tr qy
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      let apcall := interpretPrivateCall pcall0 codec
      let codeck := JoinProgram.codecAt codec key
      let stk := slotSt st key hk
      let trk := slotTr pcall0 cparams crypto codec st tr qy key
      Dafny.IMap.Mem st'.extra key ∧
      ((¬ match trk.base with | .local_ _ _ _ => True | .global _ => False) →
        match st'.extra key with
        | some x' => x' = Dafny.IMap.get st.extra key hk
        | none => True) ∧
      ((match trk.base with | .local_ _ _ _ => True | .global _ => False) →
        (match st'.extra key with
         | some x' => x' = AbstractSlotMultiview.nextExtra (pcall0 codeck)
             crypto codeck stk trk
         | none => True) ∧
        (AbstractLog.ContextStep apcall ast atr →
            AbstractSlotMultiview.ContextStep (pcall0 codeck) stk trk)) := by
  have hk := h1.1 key
  refine ⟨hk, ?_⟩
  intro st' ast atr apcall codeck stk trk
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have hst : st'.extra key =
      some (slotExtraNext pcall0 cparams crypto codec st tr qy key hk) :=
    step_slot_t pcall0 cparams crypto codec st tr qy key
      (honest_not_frozen_t pcall0 cparams crypto codec st tr h3) hk
  have hl :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  refine ⟨by simp [Dafny.IMap.Mem, hst], ?_, ?_⟩
  · intro hnl
    rw [hst]
    rcases slotExtraNext_honest_t pcall0 cparams crypto codec st tr qy key
        h1 QM h3 hk with
      ⟨-, he⟩ | ⟨hb, -⟩
    · exact he
    · exfalso; apply hnl
      revert hb; simp only [trk]
      cases (slotTr pcall0 cparams crypto codec st tr qy key).base <;> simp
  · intro hloc
    refine ⟨?_, ?_⟩
    · rw [hst]
      rcases slotExtraNext_honest_t pcall0 cparams crypto codec st tr qy key
          h1 QM h3 hk with
        ⟨hb, -⟩ | ⟨-, he⟩
      · exfalso; revert hloc; simp only [trk]; rw [hb]; simp
      · exact he
    · intro hcs
      obtain ⟨hk', hcs'⟩ :=
        slot_gate pcall0 cparams crypto codec st tr atr qy key h1 QM rfl rfl
        (fun _ => hcs)
      exact hcs' h3

theorem round_match_local_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (e : Nat)
    (hk : Dafny.IMap.Mem st.extra key) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (hL : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True | .global _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall pcall0 codec
    let trk := slotTr pcall0 cparams crypto codec st tr qy key
    let stk := slotSt st key hk
    (match trk.base with | .local_ _ ctxk _ => ctxk.stop | .global _ =>
                          fun _ => false) =
      (match tr.base with | .local_ _ ctx _ => ctx.stop | .global _ =>
                           fun _ => false) ∧
    (AbstractSlotMultiview.ProposeAt trk e ↔ AbstractLog.ProposeAt
        apcall atr key e) ∧
    (AbstractSlotMultiview.HonestProposeAt stk trk e ↔
      AbstractLog.HonestProposeAt apcall ast atr key e) ∧
    (AbstractSlotMultiview.PerturbAt stk trk e → AbstractLog.PerturbAt apcall
        ast atr key e) ∧
    (AbstractSlotMultiview.HonestProposeAt stk trk e →
      (match trk.base with
       | .local_ _ ctxk _ =>
         match ctxk.interrupt () with
         | .propose val _ => val
         | .noop => default
       | .global _ => default) =
      (match tr.base with
       | .local_ _ ctx _ => AbstractLog.proposalValue (ctx.proposals ()) key
       | .global _ => none)) := by
  intro ast atr apcall trk stk
  obtain ⟨hk', H⟩ :=
      round_match pcall0 cparams crypto codec st tr qy key e h1 h2 h3
  have RL := H.2.2.2
  clear H
  revert RL hL
  simp only [trk, atr]
  rcases (slotTr pcall0 cparams crypto codec st tr qy key).base with
    g' | ⟨d', c', l'⟩
  · intro h; exact h.elim
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro _ _; simp [HonestDest, htb] at h3
  · intro _ RL; exact RL

theorem sent_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    sentOf st'.extra =
      AbstractLog.nextSent (interpretPrivateCall pcall0 codec) ast atr := by
  intro st' ast atr
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hl :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  funext k
  obtain ⟨key, e⟩ := k
  obtain ⟨hk, hmem, hnl, hloc⟩ :=
      slot_stepped pcall0 cparams crypto codec st tr qy key h1 h2 h3
  obtain ⟨hk2, LH, LE, RN, RL⟩ :=
      round_match pcall0 cparams crypto codec st tr qy key e h1 QM h3
  have SR :=
      slot_retiring pcall0 cparams crypto codec st tr atr qy key QM h3 rfl
  have hRet : AbstractSlotMultiview.Retiring st.time
      (slotTr pcall0 cparams crypto codec st tr qy key) ↔
        AbstractLog.Retires (interpretPrivateCall pcall0 codec)
        ast.time atr key := by
    revert SR; dsimp only; rw [htb]; exact fun SR => SR.2.2
  have hx : st.extra key = some (slotSt st key hk).extra :=
      slotSt_extra st key hk
  have hs' : ∀ o : Option ViewValue,
      (if o.isSome = true then some o.get! else none) = o := by
    intro o; cases o <;> simp
  have hsent : ast.extra.sent (key, e) = (slotSt st key hk).extra.sent e := by
    show sentOf st.extra (key, e) = _
    simp only [sentOf, hx, hs']
  rcases hy :
      (simNext pcall0 cparams crypto codec st tr qy).extra key with _ | x'
  · simp [Dafny.IMap.Mem, hy] at hmem
  have hwit : atr.abs.sent (key, e) = x'.sent e := by
    show sentOf (simNext pcall0 cparams crypto codec st tr qy).extra (key, e) =
        _
    simp only [sentOf, hy, hs']
  simp only [AbstractLog.nextSent, hsent, hwit]
  simp only [st', sentOf, hy, hs']
  by_cases hL :
      (match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True | .global _ => False)
  · have he := (hloc hL).1
    rw [hy] at he
    simp only [] at he
    rw [he]
    obtain ⟨-, -, HP, -, HV⟩ :=
      round_match_local_t pcall0 cparams crypto codec st tr qy key e hk h1 QM
      h3 hL
    rcases slotTr_local_shape_t pcall0 cparams crypto codec st tr qy key QM
        dest ctx l htb with
      hb | ⟨kctx, l', hb⟩
    · rw [hb] at hL; exact hL.elim
    simp only [AbstractSlotMultiview.nextExtra]
    rw [← hRet, ← HP]
    have hab : atr.base = .local_ dest ctx l := htb
    have LE' : AbstractLog.leaderOf ast e =
        AbstractSlotMultiview.leader (slotSt st key hk).extra.params
          (slotSt st key hk).nodes.length e :=
      LE.symm
    have HV' := HV
    simp only [hab, LE']
    simp only [hb, htb] at HV'
    generalize hN : AbstractSlotMultiview.nextSent (slotSt st key hk)
      (slotTr pcall0 cparams crypto codec st tr qy key) e = N
    have hNd := hN.symm
    unfold AbstractSlotMultiview.nextSent at hNd
    have ht : (slotSt st key hk).time = st.time := rfl
    simp only [hb, ht] at hNd
    rw [hNd]
    by_cases hs : ((slotSt st key hk).extra.sent e).isSome = true
    · by_cases hRD : AbstractSlotMultiview.Retiring st.time
          (slotTr pcall0 cparams crypto codec st tr qy key) ∧
          dest = AbstractSlotMultiview.leader (slotSt st key hk).extra.params
            (slotSt st key hk).nodes.length e
      · simp only [hs, hRD, not_true_eq_false, and_true, false_or,
          true_and, ↓reduceIte, and_false, or_false]
        split_ifs <;> simp_all
      · simp only [hs, hRD, not_false_eq_true, true_or, true_and, ↓reduceIte]
    · simp only [hs, Bool.false_eq_true, false_and, false_or, ↓reduceIte]
      split_ifs with hc
      · exact congrArg some (HV' hc.1)
      · rfl
  · have he := hnl hL
    rw [hy] at he
    simp only [] at he
    rw [he]
    have hnh := (RN hL).1
    have hnR : ¬ AbstractLog.Retires (interpretPrivateCall pcall0 codec)
        ast.time atr key := by
      intro h
      have := hRet.2 h
      revert this hL
      unfold AbstractSlotMultiview.Retiring
      cases (slotTr pcall0 cparams crypto codec st tr qy key).base <;> simp
    have hg : Dafny.IMap.get st.extra key hk = (slotSt st key hk).extra := rfl
    rw [hg]
    simp only [hnR, false_and, not_false_eq_true, true_or, and_true]
    by_cases hc : ((slotSt st key hk).extra.sent e).isSome = true
    · simp only [hc, true_or, ↓reduceIte]
      exact (Option.some_get! _ hc).symm
    · simp only [hc, false_or, Bool.false_eq_true, ↓reduceIte]
      rw [ite_false_t _ _ hnh]
      simpa using hc

theorem unstable_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (k : SeqNum × Nat) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall pcall0 codec
    k ∈ unstableOf st'.extra ↔ k ∈ AbstractLog.nextUnstable apcall ast atr := by
  intro st' ast atr apcall
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  obtain ⟨key, e⟩ := k
  obtain ⟨hk, hmem, hnl, hloc⟩ :=
      slot_stepped pcall0 cparams crypto codec st tr qy key h1 h2 h3
  have hx : st.extra key = some (slotSt st key hk).extra :=
      slotSt_extra st key hk
  have hU : atr.abs.unstable = unstableOf st'.extra := rfl
  simp only [AbstractLog.nextUnstable, Set.mem_ofPred_eq, hU]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hold : (key, e) ∈ ast.extra.unstable ↔
      e ∈ (slotSt st key hk).extra.unstable := by
    show (key, e) ∈ unstableOf st.extra ↔ _
    simp only [unstableOf, Set.mem_ofPred_eq, hx]
  rw [hold]
  simp only [unstableOf, Set.mem_ofPred_eq] at h
  rcases hy :
      (simNext pcall0 cparams crypto codec st tr qy).extra key with _ | x'
  · simp [Dafny.IMap.Mem, hy] at hmem
  have hy' : st'.extra key = some x' := hy
  rw [hy'] at h
  simp only [] at h
  by_cases hL :
      (match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True | .global _ => False)
  · have he := (hloc hL).1
    rw [hy] at he
    simp only [] at he
    rw [he] at h
    simp only [AbstractSlotMultiview.nextExtra,
      AbstractSlotMultiview.nextUnstable, Set.mem_ofPred_eq] at h
    rcases h.1 with h' | h'
    · exact Or.inl h'
    · right
      intro hks
      apply h'
      obtain ⟨hst, -, -, HPe, -⟩ :=
        round_match_local_t pcall0 cparams crypto codec st tr qy key e hk h1 QM
        h3 hL
      obtain ⟨hstop, hlow, hstab⟩ := hks
      obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
        revert h3; unfold HonestDest; cases tr.base <;> simp
      obtain ⟨d', c', l', hb⟩ : ∃ d c l,
          (slotTr pcall0 cparams crypto codec st tr qy key).base =
            .local_ d c l := by
        revert hL; cases
            (slotTr pcall0 cparams crypto codec st tr qy key).base <;> simp
      refine ⟨?_, ?_, ?_⟩
      · have hstop' : ¬ ctx.stop e = true := by
          have := hstop; simp only [atr, htb] at this; exact this
        rw [hb, htb] at hst
        simp only [] at hst
        simp only [hb]
        rw [hst]; exact hstop'
      · have hlow' : ¬ key < ctx.low := by
          have := hlow; simp only [atr, htb] at this; exact this
        have SR :=
            slot_retiring pcall0 cparams crypto codec st tr atr qy key QM h3 rfl
        revert SR
        dsimp only
        rw [htb, hb]
        intro SR
        dsimp only
        rw [SR.2.1]
        simpa using hlow'
      · rcases hstab with hs | hs
        · exact Or.inl hs
        · exact Or.inr (fun hp => hs (HPe hp))
  · have he := hnl hL
    rw [hy] at he
    simp only [] at he
    rw [he] at h
    exact Or.inl h

theorem unstable_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall pcall0 codec
    unstableOf st'.extra = AbstractLog.nextUnstable apcall ast atr := by
  intro st' ast atr apcall
  ext k
  exact unstable_at pcall0 cparams crypto codec st tr qy k h1 h2 h3 h4

theorem deadline_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (k : SeqNum × Nat) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall pcall0 codec
    deadlineAt st'.extra k = AbstractLog.nextDeadlineAt apcall crypto codec ast
      atr k := by
  intro st' ast atr apcall
  obtain ⟨key, e⟩ := k
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  obtain ⟨hk, hmem, hnl, hloc⟩ :=
      slot_stepped pcall0 cparams crypto codec st tr qy key h1 h2 h3
  obtain ⟨hk2, RM⟩ :=
      round_match pcall0 cparams crypto codec st tr qy key e h1 QM h3
  have RN := RM.2.2.1
  have UM := unstable_match pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hx : st.extra key = some (slotSt st key hk).extra :=
      slotSt_extra st key hk
  have hDO : ∀ (ex : ExtraState P) k, deadlinesOf ex k = deadlineAt ex k := by
    intro ex k; unfold deadlinesOf; cases deadlineAt ex k <;> simp
  have hOpt : ∀ o :
      Option Time, (if o.isSome = true then some o.get! else none) =
      o := by intro o; cases o <;> simp
  have hsent : ast.extra.sent (key, e) = (slotSt st key hk).extra.sent e := by
    show sentOf st.extra (key, e) = _
    simp only [sentOf, hx]
    cases (slotSt st key hk).extra.sent e <;> simp
  have hdead : ast.extra.deadlines (key, e) =
      (if ((slotSt st key hk).extra.deadlines e).isSome = true ∧
          ((slotSt st key hk).extra.sent e).isSome = true then
        some ((slotSt st key hk).extra.deadlines e).get! else none) := by
    show deadlinesOf st.extra (key, e) = _
    rw [hDO]; simp only [deadlineAt, hx]
  have hw : (if (atr.abs.deadlines (key, e)).isSome = true then
      some (atr.abs.deadlines (key, e)).get! else none) =
          deadlineAt st'.extra (key, e) := by
    show (if (deadlinesOf st'.extra (key, e)).isSome = true then
      some (deadlinesOf st'.extra (key, e)).get! else none) = _
    rw [hDO, hOpt]
  rcases hy :
      (simNext pcall0 cparams crypto codec st tr qy).extra key with _ | x'
  · simp [Dafny.IMap.Mem, hy] at hmem
  have hy' : st'.extra key = some x' := hy
  have hW : deadlineAt st'.extra (key, e) =
      if (x'.deadlines e).isSome = true ∧ (x'.sent e).isSome = true then
        some (x'.deadlines e).get! else none := by
    simp only [deadlineAt, hy']
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have SR :=
      slot_retiring pcall0 cparams crypto codec st tr atr qy key QM h3 rfl
  have hRet : AbstractSlotMultiview.Retiring st.time
      (slotTr pcall0 cparams crypto codec st tr qy key)
      ↔ AbstractLog.Retires apcall ast.time atr key := by
    revert SR; dsimp only; rw [htb]; exact fun SR => SR.2.2
  have hOpt' : ∀ o :
      Option Time, (if o.isSome = true then some o.get! else none) =
      o := hOpt
  unfold AbstractLog.nextDeadlineAt
  simp only []
  rw [hw]
  by_cases hRC : AbstractLog.Retires apcall ast.time atr (key, e).1
  ·
    rw [ite_true_t _ _ hRC]
    have hRt := hRC
    have hsRet := hRet.2 hRt
    have hL : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ _ => True | .global _ => False := by
      revert hsRet; unfold AbstractSlotMultiview.Retiring
      cases (slotTr pcall0 cparams crypto codec st tr qy key).base <;> simp
    have he := (hloc hL).1
    rw [hy] at he
    simp only [] at he
    rw [hdead, hW, he]
    simp only [AbstractSlotMultiview.nextExtra,
        AbstractSlotMultiview.nextDeadlines]
    unfold AbstractSlotMultiview.nextDeadlineAt AbstractSlotMultiview.nextSent
    have hsR : AbstractSlotMultiview.Retiring (slotSt st key hk).time
        (slotTr pcall0 cparams crypto codec st tr qy key) := hsRet
    simp only [hsR, true_and, ↓reduceIte, not_true_eq_false,
        and_false, or_false]
    have htime : (slotSt st key hk).time = ast.time := rfl
    have hdelay : (slotSt st key hk).delay = ast.delay := rfl
    rw [htime, hdelay]
    generalize (slotTr pcall0 cparams crypto codec st tr qy key).abs.deadlines
        e = Wt
    generalize (slotSt st key hk).extra.deadlines e = D
    generalize (slotSt st key hk).extra.sent e = S
    generalize ast.time = T
    generalize ast.delay = Dl
    clear * - hOpt'
    simp only [hOpt']
    clear hOpt'
    rcases Wt with _ | w <;> rcases D with _ | d <;> rcases S with _ | s <;>
      simp only [Option.isSome_none, Option.isSome_some,
                                                                        Bool.false_eq_true, and_false,
        false_and, and_true, true_and, ↓reduceIte, Option.get!_some,
        AbstractSlotMultiview.ValidAcquire, AbstractLog.ValidAcquire] <;>
      (try split_ifs) <;> (try simp_all)
  rw [ite_false_t _ _ hRC]
  by_cases hA :
      AbstractLog.AllCommittedAfter apcall crypto codec ast atr (key, e).1 ∨
      (key, e) ∈ AbstractLog.nextUnstable apcall ast atr
  · rw [ite_true_t _ _ hA]
  rw [ite_false_t _ _ hA]
  have hnac : ¬ AbstractLog.AllCommittedAfter apcall crypto codec ast atr key :=
    fun h => hA (Or.inl h)
  have hnun : (key, e) ∉ AbstractLog.nextUnstable apcall ast atr :=
    fun h => hA (Or.inr h)
  rw [hsent, hdead]
  rw [hW]
  by_cases hL :
      (match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True | .global _ => False)
  · have he := (hloc hL).1
    rw [hy] at he
    simp only [] at he
    obtain ⟨hk3, ACM⟩ :=
        all_committed_match pcall0 cparams crypto codec st tr qy key h1 h2 h3 hL
          h4
    have hnsac : ¬ AbstractSlotMultiview.AllCommittedAfter
        (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) :=
          fun h => hnac (ACM.1 h)
    have hnsun : e ∉ x'.unstable := by
      intro h; apply hnun; rw [← UM]
      show match st'.extra key with | some e' => e ∈ e'.unstable | none => False
      rw [hy']; exact h
    rw [he] at hnsun
    obtain ⟨-, -, HP, -, -⟩ :=
      round_match_local_t pcall0 cparams crypto codec st tr qy key e hk h1 QM
      h3 hL
    rw [he]
    simp only [AbstractSlotMultiview.nextExtra,
        AbstractSlotMultiview.nextDeadlines] at hnsun ⊢
    unfold AbstractSlotMultiview.nextSent
    have hsA : ¬ (AbstractSlotMultiview.AllCommittedAfter
          (pcall0 (JoinProgram.codecAt codec key))
          crypto (JoinProgram.codecAt codec key) (slotSt st key hk)
          (slotTr pcall0 cparams crypto codec st tr qy key) ∨
        e ∈ AbstractSlotMultiview.nextUnstable (slotSt st key hk)
          (slotTr pcall0 cparams crypto codec st tr qy key)) := by
      rintro (h | h)
      · exact hnsac h
      · exact hnsun h
    have hnR : ¬ AbstractSlotMultiview.Retiring (slotSt st key hk).time
        (slotTr pcall0 cparams crypto codec st tr qy key) :=
          fun h => hRC (hRet.1 h)
    unfold AbstractSlotMultiview.nextDeadlineAt
    simp only [hnR, false_and, ite_false, hsA, HP]
    have htime : (slotSt st key hk).time = ast.time := rfl
    have hdelay : (slotSt st key hk).delay = ast.delay := rfl
    have hstable : (slotSt st key hk).stable = ast.stable := rfl
    rw [htime, hdelay, hstable]
    generalize (slotTr pcall0 cparams crypto codec st tr qy key).abs.deadlines
        e = Wt
    generalize (slotSt st key hk).extra.deadlines e = D
    generalize (slotSt st key hk).extra.sent e = S
    generalize AbstractLog.HonestProposeAt (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto codec
          st tr qy } key e = H
    generalize ast.time = T
    generalize ast.delay = Dl
    generalize ast.stable = Sb
    clear * - hOpt
    simp only [hOpt]
    clear hOpt
    generalize
        (match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | EnumeratedNetwork.Transition.local_ dest ctx l =>
        match ctx.interrupt () with
        | SlotMultiviewAPI.InterruptR.propose val pay => val
        | SlotMultiviewAPI.InterruptR.noop => default
      | EnumeratedNetwork.Transition.global g => default) = V
    clear * -
    rcases Wt with _ | w <;> rcases D with _ | d <;> rcases S with _ | s <;> cases Sb <;>
      by_cases hH : H <;>
      simp only [hH, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, and_false,
        false_and, and_true, true_and, not_true_eq_false,
          not_false_eq_true, ↓reduceIte,
        false_or, Option.get!_some, AbstractSlotMultiview.ValidAcquire,
        AbstractLog.ValidAcquire, or_self, or_false] <;>
      (try split_ifs) <;> (try simp_all)
  ·
    have he := hnl hL
    rw [hy] at he
    simp only [] at he
    rw [he]
    have hnh := (RN hL).1
    have hg : Dafny.IMap.get st.extra key hk = (slotSt st key hk).extra := rfl
    rw [hg]
    have hnh' : ¬ AbstractLog.HonestProposeAt apcall ast atr (key, e).1
        (key, e).2 := hnh
    generalize (slotSt st key hk).extra.deadlines e = D
    generalize (slotSt st key hk).extra.sent e = S
    rcases D with _ | d <;> rcases S with _ | s <;> simp [hnh']

theorem deadlines_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall pcall0 codec
    deadlinesOf st'.extra = AbstractLog.nextDeadlines apcall crypto codec ast
      atr := by
  intro st' ast atr apcall
  funext k
  have DM := deadline_match pcall0 cparams crypto codec st tr qy k h1 h2 h3 h4
  simp only [] at DM
  simp only [deadlinesOf, AbstractLog.nextDeadlines]
  rw [DM]

theorem honest_slots_t {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : LogAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (htb : tr.base = .local_ dest ctx l)
    (hcs : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall pcall0 codec
    ∀ key, ∃ x x', st.extra key = some x ∧ st'.extra key = some x' ∧
      (key ∉ AbstractLog.retired apcall st.time atr → x.pfs ⊆ x'.pfs) ∧
      (∀ p, p ∈ x'.pfs ∧ p ∉ x.pfs →
        AbstractLog.ValidContextPfAt apcall st.extra atr
          (key, p.1, p.2.1, p.2.2)) ∧
      (key ∉ AbstractLog.retired apcall st.time atr → x.props ⊆ x'.props) ∧
      (∀ p, p ∈ x'.props ∧ p ∉ x.props → AbstractLog.PropAdmitted apcall
          st.extra atr (key, p.1, p.2)) ∧
      (x.decided.isSome = true → x'.decided = x.decided) ∧
      (x.decided.isNone = true ∧ ¬ ToMsg codec tr key →
          x'.decided.isNone = true) ∧
      (x.decided.isNone = true ∧ x'.decided.isSome = true →
        (∃ w : Nat, (pcall0 (JoinProgram.codecAt codec key)).certified
          x'.priv w = some x'.decided.get!) ∧
        (x'.decided.get!.isSome = true → x'.decided.get!.get! ∈ x'.vals)) := by
  intro st' atr apcall key
  have hF := honest_not_frozen_t pcall0 cparams crypto codec st tr h3
  obtain ⟨hk, H⟩ :=
    honest_slot_step pcall0 cparams crypto codec st tr atr qy key
    h1 h2 h3 rfl rfl hcs
  rw [htb] at H
  obtain ⟨-, hp1, hp2, hq1, hq2, -, hd1, hd2, hd3⟩ := H
  exact ⟨_, _, Dafny.IMap.get_eq _ _ hk, step_slot_t pcall0 cparams crypto codec
    st tr qy key hF hk,
    hp1, hp2, hq1, hq2, hd1, hd2, hd3⟩

theorem props_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    propsOf st'.extra =
      AbstractLog.nextProps (interpretPrivateCall pcall0 codec)
      ast atr := by
  intro st' ast atr
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hab : atr.base = .local_ dest ctx l := htb
  have HS :=
      honest_slots_t pcall0 cparams crypto codec st tr qy dest ctx l h1 h2
      h3 htb h4
  have hRd :
      ¬ AbstractLog.Retiring (interpretPrivateCall pcall0 codec) st.time atr →
      ∀ key, key ∉ AbstractLog.retired (interpretPrivateCall pcall0 codec)
        st.time atr := by
    intro hR key hk
    apply hR
    unfold AbstractLog.Retiring
    rw [hab]
    exact Set.nonempty_iff_ne_empty.1 ⟨key, hk⟩
  unfold AbstractLog.nextProps
  ext q
  show q ∈ propsOf st'.extra ↔
    q ∈ (if AbstractLog.Retiring (interpretPrivateCall pcall0 codec) st.time
      atr then
      {p
        | p ∈ propsOf st.extra ∧ p ∈ propsOf st'.extra} else propsOf st.extra) ∪
    {p | p ∈ propsOf st'.extra ∧ _}
  by_cases hR :
      AbstractLog.Retiring (interpretPrivateCall pcall0 codec) st.time atr
  · simp only [hR, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hq
      obtain ⟨num, p, hn, rfl⟩ := hq
      obtain ⟨x, x', hx, hx', -, -, -, hq2, -⟩ := HS num
      have hn' := hn
      rw [hx'] at hn'
      by_cases hin : p ∈ x.props
      · exact Or.inl ⟨⟨num, p, by rw [hx]; exact hin, rfl⟩, ⟨num, p, hn, rfl⟩⟩
      · exact Or.inr ⟨⟨num, p, hn, rfl⟩, hq2 p ⟨hn', hin⟩⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> exact h
  · simp only [hR, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨num, p, hn, rfl⟩
      obtain ⟨x, x', hx, hx', -, -, -, hq2, -⟩ := HS num
      rw [hx'] at hn
      by_cases hin : p ∈ x.props
      · exact Or.inl ⟨num, p, by rw [hx]; exact hin, rfl⟩
      · exact Or.inr ⟨⟨num, p, by rw [hx']; exact hn, rfl⟩, hq2 p ⟨hn, hin⟩⟩
    · rintro (⟨num, p, hn, rfl⟩ | ⟨h, -⟩)
      · obtain ⟨x, x', hx, hx', -, -, hq1, -⟩ := HS num
        rw [hx] at hn
        exact ⟨num, p, by rw [hx']; exact hq1 (hRd hR num) hn, rfl⟩
      · exact h

theorem kept_union_t {α : Type} (R : Prop) {_ : Decidable R} (A A' : Set α)
    (Adm : α → Prop) (hn : ∀ q, q ∈ A' → q ∉ A → Adm q) (hk : ¬ R → A ⊆ A') :
    A' = (if R then {p | p ∈ A ∧ p ∈ A'} else A) ∪ {p | p ∈ A' ∧ Adm p} := by
  ext q
  by_cases hR : R
  · simp only [hR, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hin : q ∈ A
      · exact Or.inl ⟨hin, h⟩
      · exact Or.inr ⟨h, hn q h hin⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> exact h
  · simp only [hR, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hin : q ∈ A
      · exact Or.inl hin
      · exact Or.inr ⟨h, hn q h hin⟩
    · rintro (h | ⟨h, -⟩)
      · exact hk hR h
      · exact h

theorem transition_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hcg :
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec) ast atr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    interpretExtraAt st' = AbstractLog.nextBase (apcall codec) crypto
      codec ast atr := by
  intro st' apcall ast atr
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := h3; simp only [HonestDest, htb] at this; exact this
  have HS :=
      honest_slots_t pcall0 cparams crypto codec st tr qy dest ctx l h1 h2
      h3 htb hcg
  have hab : atr.base = .local_ dest ctx l := htb
  have hand : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true :=
    ⟨by rw [ast_nodes_length]; exact hd.1, by
         rw [ast_is_some codec st dest hd.1]; exact hd.2⟩
  have hNB : AbstractLog.nextBase (apcall codec) crypto codec ast atr =
      AbstractLog.nextExtra (apcall codec) crypto codec ast atr := by
    rw [AbstractLog.nextBase_old]
    rw [hab]
    simp only [hand, not_true_eq_false, ↓reduceIte, and_self]
  rw [hNB]
  have hF := honest_not_frozen_t pcall0 cparams crypto codec st tr h3
  have SE := step_extra pcall0 cparams crypto codec st tr qy
  have UMt := unstable_match pcall0 cparams crypto codec st tr qy h1 h2 h3 hcg
  have DMt := deadlines_match pcall0 cparams crypto codec st tr qy h1 h2 h3 hcg
  have PS := log_priv_step pcall0 cparams crypto codec st tr qy h1 QM h3
  have hpar : interpretParams st'.extra = interpretParams st.extra := by
    have h0 := step_slot_t pcall0 cparams crypto codec st tr qy 0 hF (h1.1 0)
    have hp := step_slot_params pcall0 cparams crypto codec st tr qy 0 (h1.1 0)
    have hx0 := Dafny.IMap.get_eq st.extra 0 (h1.1 0)
    simp only [interpretParams]
    rw [show st'.extra 0 = _ from h0, hx0]
    simp only [hp]
  have hpriv : AbstractLog.nextPriv (apcall codec) ast atr = st'.extra := by
    unfold AbstractLog.nextPriv
    exact ite_true_t _ _ PS
  unfold AbstractLog.nextExtra interpretExtraAt
  simp only []
  rw [hpriv]
  have hRd : ¬ AbstractLog.Retiring (apcall codec) st.time atr →
      ∀ key, key ∉ AbstractLog.retired (apcall codec) st.time atr := by
    intro hR key hk
    apply hR
    unfold AbstractLog.Retiring
    rw [hab]
    exact Set.nonempty_iff_ne_empty.1 ⟨key, hk⟩
  have SMt := sent_match pcall0 cparams crypto codec st tr qy h1 h2 h3 hcg
  have PMt := props_match pcall0 cparams crypto codec st tr qy h1 h2 h3 hcg
  have hvals : AbstractLog.propVals (AbstractLog.nextProps (apcall codec) ast atr) =
      valsOf st'.extra := by
    rw [← PMt]; exact propVals_propsOf _
  congr 1
  ·
    have hSE2 : ∀ key (hk : Dafny.IMap.Mem st.extra key),
        match st'.extra key with
        | some x' =>
          let x := Dafny.IMap.get st.extra key hk
          (x.decided.isSome = true → x'.decided = x.decided) ∧
          (x.decided.isNone = true ∧ ¬ ToMsg codec tr key →
              x'.decided.isNone = true) ∧
          (x.decided.isNone = true ∧ x'.decided.isSome = true →
            (∃ w : Nat, (pcall0 (JoinProgram.codecAt codec key)).certified
              x'.priv w = some x'.decided.get!) ∧
            (x'.decided.get!.isSome = true → x'.decided.get!.get! ∈ x'.vals))
        | none => False := by
      intro key hk
      obtain ⟨x, x', hx, hx', -, -, -, -, hd1, hd2, hd3⟩ :=
          HS key
      rw [hx']
      have hg : Dafny.IMap.get st.extra key hk =
          x := by simp [Dafny.IMap.get, hx]
      simp only [hg]
      exact ⟨hd1, hd2, hd3⟩
    have LG := step_log_inside_gate pcall0 codec st st' tr h1.1 SE.1 hSE2
    rw [LG]
    unfold AbstractLog.nextLog
    simp only [hpriv, hvals]
    rfl
  ·
    unfold AbstractLog.nextPfs
    apply kept_union_t
    · rintro q ⟨num, p, hn, rfl⟩ hnin
      obtain ⟨x, x', hx, hx', -, hp2, -⟩ := HS num
      rw [hx'] at hn
      exact hp2 p ⟨hn, fun hin => hnin ⟨num, p, by rw [hx]; exact hin, rfl⟩⟩
    · intro hR q ⟨num, p, hn, hq⟩
      obtain ⟨x, x', hx, hx', hp1, -⟩ := HS num
      rw [hx] at hn
      exact ⟨num, p, by rw [hx']; exact hp1 (hRd hR num) hn, hq⟩

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex LogImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0 LogImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
          (AbstractLog.nextBase (interpretPrivateCall pcall0 codec) crypto
          codec) (vx.node' crypto codec pcall0)
      vx.Tickp (vx.Qyp crypto codec pcall0)
      (AbstractLog.HonestContextStep (interpretPrivateCall pcall0 codec))
      st tr qy := by
  intro spec cparams vx ⟨hI, hQ, hcs⟩
  have hI' : InvarAt st := hI
  have hQ' : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy := hQ
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy hQ'
  show InvarAt (simNext pcall0 cparams crypto codec st tr qy) ∧
    interpretExtraAt (simNext pcall0 cparams crypto codec st tr qy) = _
  refine ⟨step_invar pcall0 cparams crypto codec st tr qy hI', ?_⟩
  by_cases hg :
      (match tr.base with | .global _ => True | .local_ _ _ _ => False)
  · exact transition_global pcall0 cparams crypto codec st tr qy hg QM
  · by_cases hh : HonestDest st tr
    · exact transition_honest pcall0 cparams crypto codec st tr qy hI' hQ' hh
        (honestContextStep_t pcall0 codec st tr _ rfl hcs hh)
    · have hl :
          match tr.base with | .local_ _ _ _ => True | .global _ => False := by
        revert hg; cases tr.base <;> simp
      exact transition_byzantine pcall0 cparams crypto codec st
          tr qy ⟨hl, hh⟩ QM

end LogRestriction
