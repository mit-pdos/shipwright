import Lib4.Log.Query
import Framework.Std.Lemmas

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogRestriction

noncomputable def slotCtxAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) : SlotMultiviewAPI.Context :=
  match tr.base with
  | .local_ _ ctx _ =>
    if qy.isSome then
      LogImplementation.contextMap (ctx.proposals ()) ctx key
    else
      ProofBuilder.overNatContext0
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) key
  | .global _ =>
    ProofBuilder.overNatContext0
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) key

noncomputable def slotBaseAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum) :
    EnumeratedNetwork.Transition SlotMultiviewAPI.Context Nonce :=
  let kctx := slotCtxAt pcall0 cparams crypto codec tr qy key
  match tr.base with
  | .local_ dest ctx l =>
    match l with
    | .timeout time => .local_ dest kctx (.timeout time)
    | _ =>
      if ToMsg codec tr key then
        .local_ dest kctx l
      else if qy.isSome = true ∧ key ∈ iterOf (ctx.proposals ()) then
        .local_ dest kctx .interrupt
      else
        .global .noop
  | .global _ => .global .noop

def HonestDest {P Nonce : Type} (st : State P) (tr : Transition P Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  | .global _ => False

def QueryMatchesDest {P Nonce : Type} (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : Prop :=
  match tr.base with
  | .local_ _ _ _ => (qy.isSome = true ↔ HonestDest st tr)
  | .global _ => True

theorem wrap_local {M Context NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition NN) :
    ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ dest c l) =
      .local_ dest (if dest < st.nodes.length ∧ st.nodes[dest]!.isSome =
        true then c else ctx0) l := by
  unfold ProofBuilder.wrapTransition
  simp only []
  split
  next h1 =>
    rw [List.getElem!_eq_getElem _ _ h1]
    split <;> rename_i h2 <;> simp [h1, h2] <;> cases l <;> rfl
  · rename_i h1; simp [h1]; cases l <;> rfl

theorem slotTr_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : QueryMatchesDest st tr qy) :
    (slotTr pcall0 cparams crypto codec st tr qy key).abs = tr.abs key ∧
    (match tr.base with
     | .global g => (slotTr pcall0 cparams crypto codec st tr qy key).base =
         .global g
     | .local_ _ _ _ => True) ∧
    (match tr.base with
     | .local_ _ _ _ =>
       (slotTr pcall0 cparams crypto codec st tr qy key).base =
         slotBaseAt pcall0 cparams crypto codec tr qy key
     | .global _ => True) := by
  rcases tr with ⟨base, abs⟩
  refine ⟨rfl, ?_, ?_⟩
  · cases base with
    | global g => rfl
    | local_ _ _ _ => trivial
  · cases base with
    | global g => trivial
    | local_ dest ctx l =>
      simp only [QueryMatchesDest, HonestDest] at h1
      simp only [slotTr, simRtr, JoinNetwork.transitionAt,
        ProofBuilder.restrictTransition, wrap_local, slotBaseAt, slotCtxAt]
      cases qy with
      | none =>
        have hd :
            ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
          intro hc; simpa using h1.2 hc
        simp only [hd, ↓reduceIte]
        cases l with
        | timeout t => rfl
        | message created src msg presigs =>
          simp only [JoinNetwork.baseTransitionAt]
          rcases hdec : codec.dec msg with _ | km <;>
            simp only [ToMsg, hdec,
                                                ProofBuilder.treeOverNatContext0, ↓reduceIte,
              Option.isSome_none, Bool.false_eq_true, false_and] <;>
            split_ifs <;> simp_all
        | interrupt =>
          simp only [JoinNetwork.baseTransitionAt, ToMsg,
            ProofBuilder.treeOverNatContext0,
            ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_and]
          split_ifs <;> simp_all
      | some q =>
        have hd := h1.1 rfl
        simp only [hd, and_self, ↓reduceIte]
        cases l with
        | timeout t =>
          simp [JoinNetwork.baseTransitionAt, LogImplementation.context]
        | message created src msg presigs =>
          simp only [JoinNetwork.baseTransitionAt]
          rcases hdec : codec.dec msg with _ | km <;>
            simp only [ToMsg, hdec, LogImplementation.context,
                                                EnumeratedNetwork.transitionEvent, iterOf,
              Option.isSome_some, true_and, ↓reduceIte] <;>
            congr
        | interrupt =>
          simp only [JoinNetwork.baseTransitionAt, ToMsg,
            LogImplementation.context,
            EnumeratedNetwork.transitionEvent, iterOf, Option.isSome_some,
              true_and, ↓reduceIte]
          congr

theorem slots_map (props : List LogAPI.Proposal) :
    LogImplementation.slots props = props.map Prod.fst := by
  simp [LogImplementation.slots, Dafny.Seq.gen, List.ofFn_getElem_eq_map]

theorem proposalAt_nil (num : SeqNum) :
    LogImplementation.proposalAt [] num = none := by
  rw [LogImplementation.proposalAt]; simp

theorem proposalAt_cons (p : LogAPI.Proposal) (props : List LogAPI.Proposal)
    (num : SeqNum) : LogImplementation.proposalAt (p :: props) num =
      if p.1 = num then some p else LogImplementation.proposalAt props num := by
  rw [LogImplementation.proposalAt]; simp

theorem proposalAt_some (props : List LogAPI.Proposal) (num : SeqNum)
    (h1 : num ∈ LogImplementation.slots props) :
    (LogImplementation.proposalAt props num).isSome = true := by
  rw [slots_map] at h1
  induction props with
  | nil => simp at h1
  | cons p props ih =>
    rw [proposalAt_cons]
    split
    · rfl
    next hp =>
      simp only [List.map_cons, List.mem_cons] at h1
      exact ih (h1.resolve_left (fun h => hp h.symm))

theorem proposalAt_in (props : List LogAPI.Proposal) (num : SeqNum)
    (h1 : (LogImplementation.proposalAt props num).isSome = true) :
    (LogImplementation.proposalAt props num).get!.1 = num ∧
    ∃ i : Nat, i < props.length ∧
      props[i]! = (LogImplementation.proposalAt props num).get! := by
  induction props with
  | nil => simp [proposalAt_nil] at h1
  | cons p props ih =>
    rw [proposalAt_cons] at h1 ⊢
    split
    next hp => exact ⟨hp, 0, by simp, by simp⟩
    next hp =>
      simp only [hp, ↓reduceIte] at h1
      obtain ⟨h1, i, hi, he⟩ := ih h1
      have hi' :
          i + 1 < (p :: props).length := by simp only [List.length_cons]; omega
      refine ⟨h1, i + 1, hi', ?_⟩
      rw [getElem!_pos props i hi] at he
      rw [getElem!_pos (p :: props) (i + 1) hi']
      simpa using he

theorem slots_in (props : List LogAPI.Proposal) (num : SeqNum) :
    num ∈ LogImplementation.slots props ↔ num ∈ AbstractLog.slotsOf props := by
  rw [slots_map, List.mem_map]
  show _ ↔ ∃ i : Nat, i < props.length ∧ props[i]!.1 = num
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨i, hi, by rw [getElem!_pos props i hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨props[i], List.getElem_mem hi, by rw [getElem!_pos props i hi]⟩

def DistinctSlots (props : List LogAPI.Proposal) : Prop :=
  ∀ i j : Nat, i < j ∧ j < props.length → props[i]!.1 ≠ props[j]!.1

theorem setOf_distinct (xs : List SeqNum)
    (h1 : ∀ i j : Nat, i < j ∧ j < xs.length → xs[i]! ≠ xs[j]!) :
    (JoinProgram.setOf_ xs).card = xs.length := by
  simp only [JoinProgram.setOf_, Dafny.Seq.set_]
  apply List.toFinset_card_of_nodup
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h1 i j ⟨hij, hj⟩
  rwa [getElem!_pos xs i hi, getElem!_pos xs j hj] at this

theorem iterOf_distinct (props : List LogAPI.Proposal)
    (h1 : DistinctSlots props) :
    iterOf props = LogImplementation.slots props := by
  have : (JoinProgram.setOf_ (LogImplementation.slots props)).card =
      (LogImplementation.slots props).length := by
    apply setOf_distinct
    intro i j hij
    rw [slots_map] at hij ⊢
    simp only [List.length_map] at hij
    have hi :
        i < (props.map Prod.fst).length := by simp only [List.length_map]; omega
    have hj :
        j < (props.map Prod.fst).length := by simp only [List.length_map]; omega
    rw [getElem!_pos _ i hi, getElem!_pos _ j hj]
    have := h1 i j hij
    rw [getElem!_pos props i (by omega), getElem!_pos props j (by omega)]
        at this
    simpa using this
  simp [iterOf, this]

theorem iterOf_repeated (props : List LogAPI.Proposal)
    (h1 : ¬ DistinctSlots props) : iterOf props = [] := by
  simp only [iterOf]
  split
  next h =>
    exfalso; apply h1
    have hn : (LogImplementation.slots props).Nodup := by
      apply List.nodup_iff_length_dedup_eq.mpr
      simpa [JoinProgram.setOf_, Dafny.Seq.set_, List.card_toFinset]
          using h.symm
    rw [slots_map, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hn
    intro i j hij
    have := hn i j (by simp only [List.length_map]; omega)
      (by simp only [List.length_map]; omega) hij.1
    simp only [List.getElem_map] at this
    rwa [getElem!_pos props i (by omega), getElem!_pos props j (by omega)]
  · rfl

theorem slot_retiring {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : QueryMatchesDest st tr qy)
    (h2 : HonestDest st tr) (h3 : atr.base = tr.base) :
    let trk := slotTr pcall0 cparams crypto codec st tr qy key
    let apcall := interpretPrivateCall pcall0 codec
    match tr.base with
    | .local_ _ ctx l =>
      ((match trk.base with | .local_ _ _ _ => True | .global _ => False) ↔
        ((match l with | .timeout _ => True | _ => False) ∨ ToMsg codec tr key ∨
          key ∈ iterOf (ctx.proposals ()))) ∧
      (match trk.base with
       | .local_ _ ctxk _ => ctxk.retire = decide (key < ctx.low)
       | .global _ => True) ∧
      (AbstractSlotMultiview.Retiring st.time trk ↔ AbstractLog.Retires apcall
          st.time atr key)
    | .global _ => True := by
  intro trk apcall
  have S := slotTr_shape pcall0 cparams crypto codec st tr qy key h1
  have hq0 := h1
  have hh0 := h2
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  dsimp only
  have hq : qy.isSome = true := by
    simp only [QueryMatchesDest, htb] at hq0
    exact hq0.2 (by simpa [HonestDest, htb] using hh0)
  have hbk : trk.base = slotBaseAt pcall0 cparams crypto codec tr qy key := by
    have := S.2.2; rw [htb] at this; exact this
  have hctx : slotCtxAt pcall0 cparams crypto codec tr qy key =
      LogImplementation.contextMap (ctx.proposals ()) ctx key := by
    simp [slotCtxAt, htb, hq]
  have hab : atr.base = .local_ dest ctx l := by rw [h3, htb]
  have hiter : key ∈ iterOf (ctx.proposals ()) ↔
      AbstractLog.DistinctSlots (ctx.proposals ()) ∧
        key ∈ AbstractLog.slotsOf (ctx.proposals ()) := by
    by_cases hd : DistinctSlots (ctx.proposals ())
    · rw [iterOf_distinct _ hd, slots_in]
      exact ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩
    · rw [iterOf_repeated _ hd]
      exact ⟨fun h => by simp at h, fun h => absurd h.1 hd⟩
  have hret : (LogImplementation.contextMap (ctx.proposals ()) ctx key).retire =
      decide (key < ctx.low) := rfl
  unfold AbstractLog.Retires
  rw [hab]
  simp only [slotBaseAt, htb, hctx] at hbk
  unfold AbstractSlotMultiview.Retiring
  rw [hbk]
  cases l with
  | timeout t => simp [hret]
  | interrupt =>
    have hnt : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
    simp only [hnt, hq, true_and, ↓reduceIte]
    by_cases hi : key ∈ iterOf (ctx.proposals ())
    · simp only [hi, ↓reduceIte, hret, decide_eq_true_eq]
      have := hiter.1 hi
      simp [this]
    · simp only [hi, ↓reduceIte]
      rw [hiter] at hi
      simp [hi]
  | message created src msg presigs =>
    have hsl : apcall.slotx msg = some key ↔ ToMsg codec tr key := by
      simp only [apcall, interpretPrivateCall, privateSlotOf, ToMsg, htb]
      cases codec.dec msg <;> simp
    by_cases ht : ToMsg codec tr key
    · simp only [ht, ↓reduceIte, hret, decide_eq_true_eq]
      simp [ht, hsl]
    · simp only [ht, hq, true_and, ↓reduceIte]
      by_cases hi : key ∈ iterOf (ctx.proposals ())
      · simp only [hi, ↓reduceIte, hret, decide_eq_true_eq]
        have := hiter.1 hi
        simp [ht, this, hsl]
      · simp only [hi, ↓reduceIte]
        rw [hiter] at hi
        simp [ht, hi, hsl]

theorem slot_next_params {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce) :
    (AbstractSlotMultiview.nextBase (pcall0 codec) crypto codec stk
        trk).params = stk.extra.params := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => cases g <;> rfl
  | local_ dest ctx l =>
    simp only [AbstractSlotMultiview.nextBase_old]
    split
    · rfl
    · rfl

noncomputable def slotExtraNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h : Dafny.IMap.Mem st.extra key) :
    AbstractSlotMultiview.ExtraState P :=
  let trk := slotTr pcall0 cparams crypto codec st tr qy key
  match trk.base with
  | .global .noop => Dafny.IMap.get st.extra key h
  | _ =>
    AbstractSlotMultiview.nextBase (pcall0 (JoinProgram.codecAt codec key))
      crypto (JoinProgram.codecAt codec key) (slotSt st key h) trk

def FrozenTick {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) : Prop :=
  match tr.base with
  | .global .tick => ¬ (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp st
  | _ => False

theorem extra_key_eq {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (h : Dafny.IMap.Mem st.extra key) :
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
      st (simRtr pcall0 cparams crypto codec st tr qy) key =
      some (slotExtraNext pcall0 cparams crypto codec st tr qy key h) := by
  simp only [simVertex, ProofBuilder.treeOverNatVertex,
      ProofBuilder.treeOverNatVertexExtra]
  simp only [h, ↓reduceDIte, Option.some.injEq]
  unfold ProofBuilder.treeOverNatVertexExtraKey slotExtraNext slotTr
  simp only [AbstractSlotMultiview.spec, slotSt,
      ProofBuilder.treeOverNatContext0]
  split <;> split <;> first | rfl | simp_all

theorem step_extra {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (∀ key, Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key) ∧
    (FrozenTick pcall0 cparams crypto codec st tr → st' = st) ∧
    (¬ FrozenTick pcall0 cparams crypto codec st tr →
      ∀ key (hk : Dafny.IMap.Mem st.extra key),
        match st'.extra key with
        | some x' => x' = slotExtraNext pcall0 cparams crypto codec
            st tr qy key hk
        | none => True) := by
  intro st'
  have hEmem : ∀ key, Dafny.IMap.Mem
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy)) key ↔
        Dafny.IMap.Mem st.extra key := by
    intro key
    simp only [simVertex, ProofBuilder.treeOverNatVertex,
      ProofBuilder.treeOverNatVertexExtra, Dafny.IMap.Mem]
    by_cases hk : (st.extra key).isSome = true <;> simp [hk]
  have hnoop : (match tr.base with | .global .noop => True | _ => False) →
      ∀ key (hk : Dafny.IMap.Mem st.extra key),
        slotExtraNext pcall0 cparams crypto codec st tr qy key hk =
          Dafny.IMap.get st.extra key hk := by
    intro hn key hk
    rcases tr with ⟨base, abs⟩
    cases base with
    | local_ _ _ _ => exact hn.elim
    | global g =>
      cases g with
      | noop =>
        unfold slotExtraNext
        simp only [slotTr, simRtr, ProofBuilder.restrictTransition,
          ProofBuilder.wrapTransition, JoinNetwork.transitionAt,
            JoinNetwork.baseTransitionAt]
      | _ => exact hn.elim
  have hshape : (FrozenTick pcall0 cparams crypto codec st tr → st' = st) ∧
      ((match tr.base with | .global .noop => True | _ => False) → st' = st) ∧
      (¬ FrozenTick pcall0 cparams crypto codec st tr ∧
          ¬ (match tr.base with | .global .noop => True | _ => False) →
        st'.extra =
          ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
              codec pcall0) st
          (simRtr pcall0 cparams crypto codec st tr qy)) := by
    rcases tr with ⟨base, abs⟩
    cases base with
    | global g =>
      cases g with
      | stabilize =>
        simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition, FrozenTick]
      | tick =>
        by_cases ht :
          (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp st <;>
          simp [st', simNext, ProofBuilder.next, simRtr,
            ProofBuilder.restrictTransition, FrozenTick, ht]
      | noop =>
        simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition, FrozenTick]
    | local_ dest ctx l =>
      simp [st', simNext, ProofBuilder.next, simRtr,
        ProofBuilder.restrictTransition, FrozenTick]
  obtain ⟨hf, hn, hx⟩ := hshape
  refine ⟨fun key => ?_, hf, fun hc key hk => ?_⟩
  · by_cases hc1 : FrozenTick pcall0 cparams crypto codec st tr
    · rw [hf hc1]
    · by_cases hc2 : (match tr.base with | .global .noop => True | _ => False)
      · rw [hn hc2]
      · rw [hx ⟨hc1, hc2⟩]; exact hEmem key
  · by_cases hc2 : (match tr.base with | .global .noop => True | _ => False)
    · rw [hn hc2, hnoop hc2 key hk]
      cases he : st.extra key with
      | none => trivial
      | some x => simp [Dafny.IMap.get, he]
    · rw [hx ⟨hc, hc2⟩, extra_key_eq pcall0 cparams crypto codec
          st tr qy key hk]

noncomputable def slotNodeNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (n : AbstractSlotMultiview.Node)
    (key : SeqNum) (h : Dafny.IMap.Mem st.extra key) :
    AbstractSlotMultiview.Node :=
  let trk := slotTr pcall0 cparams crypto codec st tr qy key
  match trk.base with
  | .global .noop => n
  | _ =>
    AbstractSlotMultiview.nextNode (pcall0 (JoinProgram.codecAt codec key))
      crypto (JoinProgram.codecAt codec key) (slotSt st key h) trk id n

theorem nextNodes_get {ES ET N C NN : Type} [Inhabited N]
    (nextNode : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (st : ProofBuilder.AbstractState ES N)
    (tr : AbstractNetwork.Transition C NN ET) (i : Nat)
    (h : i < st.nodes.length) : (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (if st.nodes[i]!.isSome = true then some
                                           (nextNode st tr i st.nodes[i]!.get!)
       else none) := by
  rw [List.getElem!_eq_getElem _ _ (by simpa [ProofBuilder.nextNodes] using h),
      List.getElem!_eq_getElem _ _ h]
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  cases st.nodes[i] <;> simp

theorem step_nodes_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.stable = (st.stable ||
        (match tr.base with | .global .stabilize => true | _ => false)) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length → st'.nodes[id]!.isSome =
        st.nodes[id]!.isSome) ∧
    (match tr.base with
     | .global _ => st'.nodes = st.nodes
     | .local_ _ _ _ => True) := by
  intro st'
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g =>
    cases g with
    | stabilize =>
      simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition]
    | tick =>
      by_cases ht : (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp st <;>
        simp [st', simNext, ProofBuilder.next, simRtr,
            ProofBuilder.restrictTransition, ht]
    | noop =>
      simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition]
  | local_ dest ctx l =>
    simp only [st', simNext, ProofBuilder.next, simRtr,
        ProofBuilder.restrictTransition]
    refine
        ⟨by simp, by simp [ProofBuilder.nextNodes], fun id hid => ?_, trivial⟩
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [nextNodes_get _ _ _ _ hid]
    split <;> simp_all

theorem nodeOf_next_h {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (simNext pcall0 cparams crypto codec st tr qy).nodes.length =
      st.nodes.length ∧
    (simNext pcall0 cparams crypto codec st tr qy).nodes[id]! = some
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
        codec pcall0) st (simRtr pcall0 cparams crypto codec st tr qy) id
          st.nodes[id]!.get!) := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    simp only [simNext, ProofBuilder.next]
    simp only [simRtr, ProofBuilder.restrictTransition,
      Bool.false_eq_true, false_and, ↓reduceIte]
    refine ⟨by simp [ProofBuilder.nextNodes], ?_⟩
    rw [nextNodes_get _ _ _ _ h2.1]
    simp only [h2.2, ↓reduceIte]

theorem node_key_eq {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (key : Nat) (h : Dafny.IMap.Mem st.extra key)
    (x : AbstractSlotMultiview.ExtraState P)
    (hx : x = Dafny.IMap.get st.extra key h) (n : AbstractSlotMultiview.Node) :
    ProofBuilder.treeOverNatVertexNodeKey
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) crypto codec pcall0 st
        (simRtr pcall0 cparams crypto codec st tr qy) id x n key =
    slotNodeNext pcall0 cparams crypto codec st tr qy id n key h := by
  subst hx
  unfold ProofBuilder.treeOverNatVertexNodeKey slotNodeNext slotTr
  simp only [AbstractSlotMultiview.spec, slotSt,
      ProofBuilder.treeOverNatContext0]
  split <;> split <;> first | rfl | simp_all

theorem stepNode_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (key : SeqNum)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[id]!.isSome = true ∧
    (Dafny.IMap.Mem st'.nodes[id]!.get! key ↔
      Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem st.nodes[id]!.get! key) ∧
    (∀ hk : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem st.nodes[id]!.get! key,
      (st'.nodes[id]!.get! key).get! =
        slotNodeNext pcall0 cparams crypto codec st tr qy id
          (st.nodes[id]!.get! key).get! key hk.1) := by
  intro st'
  obtain ⟨hl, hn⟩ := nodeOf_next_h pcall0 cparams crypto codec st tr qy id h1 h2
  have hnode :
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
      st
      (simRtr pcall0 cparams crypto codec st tr qy) id st.nodes[id]!.get! key =
      if h : Dafny.IMap.Mem st.extra key ∧
        Dafny.IMap.Mem st.nodes[id]!.get! key then
        some (ProofBuilder.treeOverNatVertexNodeKey
          (AbstractSlotMultiview.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st
          (simRtr pcall0 cparams crypto codec st tr qy) id
          (Dafny.IMap.get st.extra key h.1)
            (Dafny.IMap.get st.nodes[id]!.get! key h.2) key)
      else none := rfl
  refine ⟨hl, by simp only [st']; rw [hn]; rfl, ?_, fun h => ?_⟩
  · simp only [st']; rw [hn, Option.get!_some]
    show Dafny.IMap.Mem
      (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
          codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy) id st.nodes[id]!.get!) key ↔
        _
    unfold Dafny.IMap.Mem
    rw [hnode]
    by_cases hc : Dafny.IMap.Mem st.extra key ∧
        Dafny.IMap.Mem st.nodes[id]!.get! key
    · simp only [hc, and_self, ↓reduceDIte, Option.isSome_some, true_iff]; exact
          hc
    · simp only [hc, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
          false_iff]; exact hc
  · simp only [st']; rw [hn, Option.get!_some, hnode]
    simp only [h, and_self, ↓reduceDIte, Option.get!_some]
    rw [node_key_eq pcall0 cparams crypto codec st tr qy id key h.1 _ rfl]
    rw [Dafny.IMap.get_eq_get!]

theorem slot_params_kept {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : Dafny.IMap.Mem st.extra key) :
    (slotExtraNext pcall0 cparams crypto codec st tr qy key h1).params =
      (Dafny.IMap.get st.extra key h1).params := by
  unfold slotExtraNext
  dsimp only
  split
  · rfl
  · exact slot_next_params pcall0 crypto _ _ _

theorem step_extra_get {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hf : ¬ FrozenTick pcall0 cparams crypto codec st tr)
    (key : SeqNum) (hk : Dafny.IMap.Mem st.extra key)
    (hk' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
        key) :
    Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra key
      hk' = slotExtraNext pcall0 cparams crypto codec st tr qy key hk := by
  have h := (step_extra pcall0 cparams crypto codec st tr qy).2.2 hf key hk
  unfold Dafny.IMap.get
  split at h
  · rename_i x hx; simp only [hx, Option.get_some]; exact h
  · rename_i hx; simp [Dafny.IMap.Mem, hx] at hk'

theorem step_invar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) :
    InvarAt (simNext pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hS, hN, hA⟩ := h1
  obtain ⟨hmem, hfz, hget⟩ := step_extra pcall0 cparams crypto codec st tr qy
  obtain ⟨_, hlen, hsome, hglob⟩ :=
      step_nodes_shape pcall0 cparams crypto codec st tr qy
  by_cases hf : FrozenTick pcall0 cparams crypto codec st tr
  · rw [hfz hf]; exact ⟨hS, hN, hA⟩
  refine ⟨fun num => (hmem num).2 (hS num), ?_, ?_⟩
  · intro id num ⟨hid, hs⟩
    cases htr : tr.base with
    | local_ dest ctx l =>
      have hloc :
          match tr.base with | .local_ _ _ _ => True | .global _ => False := by
        rw [htr]; trivial
      have hid0 : id < st.nodes.length := by rw [← hlen]; exact hid
      have hs0 :
          st.nodes[id]!.isSome = true := by rw [← hsome id hid0]; exact hs
      obtain ⟨_, _, hm, _⟩ :=
        stepNode_key pcall0 cparams crypto codec st tr qy id num hloc
        ⟨hid0, hs0⟩
      exact hm.2 ⟨hS num, hN id num ⟨hid0, hs0⟩⟩
    | global g =>
      rw [htr] at hglob
      simp only [] at hglob
      rw [hglob] at hid hs ⊢
      exact hN id num ⟨hid, hs⟩
  · obtain ⟨h0, hA⟩ := hA
    refine ⟨(hmem 0).2 h0, fun num => ?_⟩
    have hk := hS num
    have hk' := (hmem num).2 hk
    have e0 := step_extra_get pcall0 cparams crypto codec st tr qy hf 0 h0
        ((hmem 0).2 h0)
    have en := step_extra_get pcall0 cparams crypto codec st tr qy hf num hk hk'
    have hAn : (Dafny.IMap.get st.extra num hk).params =
        (Dafny.IMap.get st.extra 0 h0).params := by
      have := hA num
      unfold Dafny.IMap.get
      split at this
      · rename_i x hx; simp only [hx, Option.get_some]; exact this
      · rename_i hx; simp [Dafny.IMap.Mem, hx] at hk
    split
    next x hx =>
      have : x = Dafny.IMap.get _ num hk' := by
        unfold Dafny.IMap.get; simp only [hx, Option.get_some]
      rw [this, en, e0, slot_params_kept, slot_params_kept]
      exact hAn
    · trivial

theorem step_slot_params {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : Dafny.IMap.Mem st.extra key) :
    (slotExtraNext pcall0 cparams crypto codec st tr qy key h1).params =
      (Dafny.IMap.get st.extra key h1).params :=
  slot_params_kept pcall0 cparams crypto codec st tr qy key h1

theorem ast_facts {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    ast.stable = st.stable ∧
    ast.extra = interpretExtraAt st ∧
    ast.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → ast.nodes[i]! =
        (if st.nodes[i]!.isSome =
            true then some (interpretNodeAt st.nodes[i]!.get!) else none)) :=
  ⟨rfl, rfl, ast_nodes_length codec st, fun i h => ast_nodes_get codec st i h⟩

theorem seqHonest_match {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (h1 : InvarAt st) :
    AbstractSlotMultiview.seqHonest (ProofBuilder.nodesOverNat st.nodes key) =
      AbstractLog.seqHonest
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st).nodes :=
  seqHonest_at_key codec st key h1.2.1

theorem nextNodeLocal_flags_sub {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (dest : NodeID) (ctx : SlotMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractSlotMultiview.ExtraTransition P)
    (n : AbstractSlotMultiview.Node) (p : Nat × ViewValue)
    (hp : p ∈ AbstractSlotMultiview.nextFlags
        ⟨.local_ dest ctx l, abs⟩ dest n) :
    p ∈ (AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk
      ⟨.local_ dest ctx l, abs⟩ n).flags := by
  have hr : (AbstractSlotMultiview.nextNodeRule pcall crypto codec stk
      ⟨.local_ dest ctx l, abs⟩ n).flags = AbstractSlotMultiview.nextFlags
        ⟨.local_ dest ctx l, abs⟩ dest n := by
    simp only [AbstractSlotMultiview.nextNodeRule]
    split_ifs <;> rfl
  show p ∈ (AbstractSlotMultiview.nextNodeRule pcall crypto codec stk
      ⟨.local_ dest ctx l, abs⟩ n).flags
  rw [hr]; exact hp

theorem slotNodeNext_flags_sub {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (n : AbstractSlotMultiview.Node)
    (key : SeqNum) (hk : Dafny.IMap.Mem st.extra key)
    (h : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ d _ _ => d = id
      | .global _ => True)
    (p : Nat × ViewValue)
    (hp : p ∈ AbstractSlotMultiview.nextFlags
        (slotTr pcall0 cparams crypto codec st tr qy key) id n)
    (hn : p ∉ n.flags) :
    p ∈ (slotNodeNext pcall0 cparams crypto codec st tr qy id n key hk).flags :=
        by
  unfold slotNodeNext
  generalize slotTr pcall0 cparams crypto codec st tr qy key = trk at h hp ⊢
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => exact (hn hp).elim
  | local_ dest ctx l =>
    simp only at h
    subst h
    simp only [AbstractSlotMultiview.nextNode, ↓reduceIte]
    exact nextNodeLocal_flags_sub _ _ _ _ _ _ _ _ _ _ hp

theorem flagsOf_mem (m : Node) (key : SeqNum) (w : Nat) (x : ViewValue) :
    (key, w, x) ∈ flagsOf m ↔ Dafny.IMap.Mem m key ∧
      (w, x) ∈ (m key).get!.flags := by
  constructor
  · rintro ⟨n0, p, ⟨hm, hp⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨hm, hp⟩
  · rintro ⟨hm, hp⟩
    exact ⟨key, (w, x), ⟨hm, hp⟩, rfl⟩

theorem toMsg_interrupt {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (d : NodeID) (c : LogAPI.Context) (abs : ExtraTransition P) (key : SeqNum) :
    ToMsg codec (⟨.local_ d c .interrupt, abs⟩ : Transition P Nonce) key ↔
      False := by
  simp [ToMsg]

theorem flaggedAfter_match {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (w : Nat) (x : ViewValue) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True
      | .global _ => False) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
      let atr : AbstractLog.Transition (Private P) Nonce :=
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }
      Partition.sub_ (AbstractSlotMultiview.flaggedAfter (slotSt st key hk)
          (slotTr pcall0 cparams crypto codec st tr qy key) w x)
        (AbstractLog.flaggedAfter ast atr key w x) := by
  have hN := h1.2.1
  have hk := h1.1 key
  refine ⟨hk, ?_⟩
  intro ast atr
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := h3
  have hq : qy.isSome = true := h2.2 h3
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have htrk := (slotTr_shape pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) key h2).2.2
  simp only at htrk
  have hlen1 : (slotSt st key hk).nodes.length = st.nodes.length := by
    simp [slotSt, ProofBuilder.nodesOverNat]
  have hlen2 : ast.nodes.length = st.nodes.length := ast_nodes_length codec st
  rw [Partition.sub_iff]
  refine ⟨by simp only [AbstractSlotMultiview.flaggedAfter,
              AbstractLog.flaggedAfter,
    Dafny.Seq.length_gen, hlen1, hlen2], fun i hi1 hi2 => ?_⟩
  have hi : i < st.nodes.length := by
    simpa [AbstractSlotMultiview.flaggedAfter, hlen1] using hi1
  simp only [AbstractSlotMultiview.flaggedAfter, AbstractLog.flaggedAfter,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  have e1 : (slotSt st key hk).nodes[i]'(by omega) =
      (slotSt st key hk).nodes[i]! :=
    (getElem!_pos (slotSt st key hk).nodes i (by omega)).symm
  have e2 : ast.nodes[i]'(by omega) = ast.nodes[i]! :=
      (getElem!_pos ast.nodes i (by omega)).symm
  simp only [e1, e2]
  by_cases hs : st.nodes[i]!.isSome = true
  · have hm : Dafny.IMap.Mem st.nodes[i]!.get! key := hN i key ⟨hi, hs⟩
    rw [slotNode_at st key i hk hi hs hm]
    have has : ast.nodes[i]!.isSome =
        true := by rw [ast_is_some codec st i hi]; exact hs
    simp only [Option.isSome_some, has, Bool.true_and, Option.get!_some]
    intro hA
    have hA' := of_decide_eq_true hA
    apply decide_eq_true
    revert hA'
    clear hA
    have hflags := ast_flags codec st i hi hs key w x
    simp only [hm, true_and] at hflags
    have hdk :
        match (slotTr pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) key).base with
        | .local_ d _ _ => d = dest
        | .global _ => True := by
      rw [htrk]
      cases l with
      | timeout t => rfl
      | _ => simp only [slotBaseAt]; split_ifs <;> trivial
    have hwit : (w, x) ∈ AbstractSlotMultiview.nextFlags
          (slotTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              (some q) key) dest
          (st.nodes[dest]!.get! key).get! →
            (w, x) ∉ (st.nodes[dest]!.get! key).get!.flags →
        (key, w, x) ∈ atr.abs.flags := by
      intro hw hwn
      obtain ⟨hl', hs', hmem', hget'⟩ :=
        stepNode_key pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) dest key trivial hd
      have hmd : Dafny.IMap.Mem st.nodes[dest]!.get! key := hN dest key hd
      show (key, w, x) ∈ flagsWitness (simNext pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q)) ⟨.local_ dest ctx l, abs⟩
      simp only [flagsWitness, hl', hd.1, hs', and_self, ↓reduceIte]
      rw [flagsOf_mem, hget' ⟨hk, hmd⟩]
      exact ⟨hmem'.2 ⟨hk, hmd⟩, slotNodeNext_flags_sub _ _ _ _ _ _ _ _ _ _
          hk hdk _ hw hwn⟩
    unfold AbstractSlotMultiview.nextFlags at hwit ⊢
    rw [htrk] at hwit ⊢
    by_cases hid : i = dest
    · subst hid
      cases l with
      | message c src msg ps =>
        by_cases hmsg :
            ToMsg codec ⟨.local_ i ctx (.message c src msg ps), abs⟩ key
        · simp only [slotBaseAt, hmsg, ↓reduceIte, AbstractLog.nextFlags, atr]
              at hwit ⊢
          simp only [Set.mem_union, Set.mem_ofPred_eq] at hwit ⊢
          rintro (h | ⟨h, hst⟩)
          · exact Or.inl (hflags.mpr h)
          · by_cases hin : (w, x) ∈ (st.nodes[i]!.get! key).get!.flags
            · exact Or.inl (hflags.mpr hin)
            · exact Or.inr ⟨hwit (Or.inr ⟨h, hst⟩) hin, hst⟩
        · simp only [slotBaseAt, hmsg, ↓reduceIte, AbstractLog.nextFlags, atr]
              at hwit ⊢
          split_ifs <;> simp only [Set.mem_union, Set.mem_ofPred_eq] <;>
          exact fun h => Or.inl (hflags.mpr h)
      | timeout t =>
        simp only [slotBaseAt, AbstractLog.nextFlags, atr]
        exact hflags.mpr
      | interrupt =>
        simp only [slotBaseAt, AbstractLog.nextFlags, atr,
            toMsg_interrupt, ↓reduceIte]
        split_ifs <;> exact hflags.mpr
    · cases l with
      | message c src msg ps =>
        simp only [slotBaseAt, AbstractLog.nextFlags, atr, hid, ↓reduceIte]
        split_ifs <;> simp only [hid, ↓reduceIte] <;> exact hflags.mpr
      | timeout t =>
        simp only [slotBaseAt, AbstractLog.nextFlags, atr]
        exact hflags.mpr
      | interrupt =>
        simp only [slotBaseAt, AbstractLog.nextFlags, atr,
            toMsg_interrupt, ↓reduceIte]
        split_ifs <;> exact hflags.mpr
  · have hn1 : (slotSt st key hk).nodes[i]! = none := by
      show (ProofBuilder.nodesOverNat st.nodes key)[i]! = none
      rw [nodesOverNat_get st.nodes key i hi]
      simp only [hs, Bool.false_eq_true, false_and, ↓reduceIte]
    have hn2 : ast.nodes[i]!.isSome = false := by
      rw [ast_is_some codec st i hi]; simpa using hs
    simp [hn1]

theorem unsealCtx_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P)
    (atr : AbstractLog.Transition (Private P) Nonce)
    (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : atr.base = .local_ dest ctx l)
    (key : SeqNum) (hk : Dafny.IMap.Mem st.extra key)
    (e : Nat) (pf : ViewProof) :
    AbstractLog.unsealCtx (interpretPrivateCall pcall0 codec)
      st.extra atr key e pf = (pcall0 (JoinProgram.codecAt codec key)).unseal_
        (Dafny.IMap.get st.extra key hk).priv
        (LogImplementation.checks key ctx.unseal_ ctx.checkEpoch ctx.merge) e
          pf := by
  simp only [AbstractLog.unsealCtx, hb, interpretPrivateCall, privateUnseal]
  rw [slotSt_extra st key hk]
  rfl

theorem slot_ctx_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (q : Query) (key : SeqNum)
    (h2 : QueryMatchesDest st ⟨.local_ dest ctx l, abs⟩ (some q))
    (d : NodeID) (c : SlotMultiviewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : (slotTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) key).base = .local_ d c l') :
    d = dest ∧ c = LogImplementation.contextMap (ctx.proposals ()) ctx key ∧
      (l' = l ∨ l' = .interrupt) := by
  have htrk := (slotTr_shape pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) key h2).2.2
  simp only at htrk
  rw [htrk] at hb
  cases l with
  | timeout t =>
    simp only [slotBaseAt, slotCtxAt, Option.isSome_some, ↓reduceIte,
      EnumeratedNetwork.Transition.local_.injEq] at hb
    exact ⟨hb.1.symm, hb.2.1.symm, Or.inl hb.2.2.symm⟩
  | interrupt =>
    simp only [slotBaseAt, slotCtxAt, Option.isSome_some, ↓reduceIte,
        toMsg_interrupt] at hb
    split_ifs at hb
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    exact ⟨hb.1.symm, hb.2.1.symm, Or.inl hb.2.2.symm⟩
  | message cr src msg ps =>
    simp only [slotBaseAt, slotCtxAt, Option.isSome_some, ↓reduceIte] at hb
    split_ifs at hb <;> simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    · exact ⟨hb.1.symm, hb.2.1.symm, Or.inl hb.2.2.symm⟩
    · exact ⟨hb.1.symm, hb.2.1.symm, Or.inr hb.2.2.symm⟩

theorem slot_contextStep {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (h6 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) (h7 : Dafny.IMap.Mem st.extra key) :
    AbstractSlotMultiview.ContextStep (pcall0 (JoinProgram.codecAt codec key))
      (slotSt st key h7) (slotTr pcall0 cparams crypto codec st tr qy key) := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  have hq : qy.isSome = true := h2.2 h3
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  rcases atr with ⟨abase, aabs⟩
  simp only at h4 h5
  subst h4 h5
  unfold AbstractSlotMultiview.ContextStep
  split
  next d c l' hb =>
    obtain ⟨hd, hc, _⟩ :=
      slot_ctx_honest pcall0 cparams crypto codec st dest ctx l abs q key h2
      d c l' hb
    subst hc
    have h4 :
        match (slotTr pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) key).base with
        | .local_ _ _ _ => True
        | .global _ => False := by
      rw [hb]; trivial
    obtain ⟨hP, hM, hF, hPr, hRet⟩ := h6
    have hU : ∀ e pf, AbstractLog.unsealCtx (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st).extra.priv
        ⟨.local_ dest ctx l, interpretTransition pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q)⟩ key e pf =
        (pcall0 (JoinProgram.codecAt codec key)).unseal_
          (Dafny.IMap.get st.extra key h7).priv
          (LogImplementation.checks key ctx.unseal_ ctx.checkEpoch ctx.merge) e
            pf :=
      fun e pf => unsealCtx_at pcall0 codec st
        ⟨.local_ dest ctx l, interpretTransition pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q)⟩ dest ctx l rfl key h7 e pf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    ·
      intro p hp
      have := hF (key, p.1, p.2.1, p.2.2)
          ⟨key, p, by rw [slotSt_extra st key h7]; exact hp, rfl⟩
      simp only [AbstractLog.ValidContextPfAt] at this
      rw [hU] at this
      exact this
    ·
      intro p hp
      obtain ⟨pf, hpf⟩ := hPr (key, p.1, p.2)
          ⟨key, p, by rw [slotSt_extra st key h7]; exact hp, rfl⟩
      simp only [AbstractLog.ValidContextPfAt] at hpf
      rw [hU] at hpf
      exact ⟨pf, hpf⟩
    ·
      simp only [AbstractSlotMultiview.ValidContextInterrupt, hb,
        LogImplementation.contextMap, LogImplementation.slotInterrupt]
      split_ifs with hp
      · obtain ⟨hk1, i, hi, hpi⟩ := proposalAt_in (ctx.proposals ()) key hp
        simp only [AbstractLog.ValidContextProposals] at hP
        have := hP i hi
        rw [hpi, hk1, hU] at this
        exact this
      · trivial
    ·
      simp only [AbstractLog.ValidContextMerge] at hM
      unfold AbstractSlotMultiview.ValidContextMerge
      rw [hb]
      intro w e x pf hwe
      dsimp only
      intro hc
      obtain ⟨_, hfa⟩ := flaggedAfter_match pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) key w x h1 h2 h3 h4
      have := hM key w e x pf hwe
      rw [hU] at this
      apply this
      refine ⟨?_, hc.2⟩
      rw [← seqHonest_match codec st key h1]
      have hc1 := hc.1
      exact Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ hfa) hc1
    ·
      rw [AbstractSlotMultiview.retireOk_iff, hb]
      rintro ⟨hdl, hds, hdr⟩
      subst hd
      have hdd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h3
      have hm : Dafny.IMap.Mem st.nodes[d]!.get! key := h1.2.1 d key hdd
      rw [slotNode_at st key d h7 hdd.1 hdd.2 hm] at hdr
      simp only [Option.get!_some] at hdr
      have hr := (AbstractLog.retireOk_iff _ _).1 hRet
          ⟨by rw [ast_nodes_length]; exact hdd.1, by
        rw [ast_is_some codec st d hdd.1]; exact hdd.2⟩ key
        ((ast_retired codec st d hdd.1 hdd.2 key).2 ⟨hm, hdr⟩)
      simp [LogImplementation.contextMap, hr]
  · trivial

theorem slotTr_dest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (key : SeqNum)
    (h2 : QueryMatchesDest st ⟨.local_ dest ctx l, abs⟩ qy) :
    match (slotTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy key).base with
    | .local_ d _ _ => d = dest
    | .global _ => True := by
  have htrk := (slotTr_shape pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy key h2).2.2
  simp only at htrk
  rw [htrk]
  cases l with
  | timeout t => rfl
  | _ => simp only [slotBaseAt]; split_ifs <;> trivial

theorem slot_gate {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (h7 : HonestDest st tr →
      AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) atr) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      (HonestDest st tr → AbstractSlotMultiview.ContextStep
          (pcall0 (JoinProgram.codecAt codec key)) (slotSt st key hk)
            (slotTr pcall0 cparams crypto codec st tr qy key)) :=
  ⟨h1.1 key, fun hh => slot_contextStep pcall0 cparams crypto codec st tr atr qy
    key h1 h2 hh h4 h5 (h7 hh) (h1.1 key)⟩

theorem ite_some_of {α : Type} (c v : Option α) (p : Prop) [Decidable p]
    (hv : v.isSome = true) :
    (if c.isSome = true ∧ p then c else v).isSome = true := by
  split
  · rename_i h; exact h.1
  · exact hv

theorem viewProof_step {P Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P) (priv : P)
    (nk : AbstractSlotMultiview.Node)
    (trk : AbstractSlotMultiview.Transition P Nonce) (evt : Event)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False) :
    (nk.vproof.isSome = true →
      (AbstractSlotMultiview.nextNodeViewProof pcall priv nk trk evt).isSome =
        true) ∧
    (match trk.base with
     | .local_ _ _ (.timeout _) =>
       AbstractSlotMultiview.nextNodeViewProof pcall priv nk trk evt = nk.vproof
     | _ => True) ∧
    (match trk.base with
     | .local_ _ ctx .interrupt =>
       ((AbstractSlotMultiview.nextNodeViewProof pcall priv nk trk evt).isSome =
         true ↔ (nk.vproof.isSome = true ∨
          (match ctx.interrupt () with
           | .propose _ _ => True
           | .noop => False)))
     | _ => True) := by
  refine ⟨fun hv => ?_, ?_, ?_⟩
  · unfold AbstractSlotMultiview.nextNodeViewProof
    exact ite_some_of _ _ _ hv
  · rcases trk with ⟨base, abs⟩
    cases base with
    | global g => trivial
    | local_ dest ctx l =>
      cases l with
      | timeout t => simp [AbstractSlotMultiview.nextNodeViewProof]
      | _ => trivial
  · rcases trk with ⟨base, abs⟩
    cases base with
    | global g => trivial
    | local_ dest ctx l =>
      cases l with
      | interrupt =>
        simp only [AbstractSlotMultiview.nextNodeViewProof]
        cases hi : ctx.interrupt () with
        | propose v pay =>
          simp only [Option.isSome_some, true_and, Option.get!_some,
              iff_true, or_true]
          split
          · rfl
          next h =>
            cases hv : nk.vproof with
            | none => simp [hv] at h
            | some _ => rfl
        | noop => simp
      | _ => trivial

def slotEvent {P Nonce : Type} (crypto : Cryptosystem Nonce)
    (trk : AbstractSlotMultiview.Transition P Nonce) : Event :=
  EnumeratedNetwork.transitionEvent crypto trk.base

theorem node_local_fields {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (nk : AbstractSlotMultiview.Node)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : ¬ AbstractSlotMultiview.Retiring stk.time trk) :
    (match trk.base with
      | .local_ dest _ _ =>
        (AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk
          trk nk).flags = AbstractSlotMultiview.nextFlags trk dest nk
      | .global _ => True) ∧
    (AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk
        trk nk).entered =
        AbstractSlotMultiview.nextEntered pcall stk.extra.priv nk trk
          (slotEvent crypto trk) ∧
    (AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk trk
          nk).retired = nk.retired ∧
    (AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk trk nk).vproof =
        AbstractSlotMultiview.nextNodeViewProof pcall stk.extra.priv nk trk
          (slotEvent crypto trk) ∧
    (match trk.base with
      | .local_ dest ctx _ =>
        let evt := slotEvent crypto trk
        let crt := AbstractSlotMultiview.CommitReceiveTransitionOk codec pcall
          stk.extra.priv dest evt ctx.checks
        (AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk
          trk nk).ccert =
          (if nk.ccert.isNone = true ∧ crt then
             some (match evt with
               | .message msg sigs =>
                   pcall.commit ctx.checks stk.extra.priv dest msg sigs
               | _ => none).get!
           else nk.ccert)
      | .global _ => True) := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    have hR :
        ¬ AbstractSlotMultiview.Retiring stk.time ⟨.local_ dest ctx l, abs⟩ :=
        h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    rotate_left 4
    · simp only [AbstractSlotMultiview.nextNodeLocal,
        AbstractSlotMultiview.nextNodeRule, hR, ↓reduceIte, slotEvent]
      split
      · rename_i hc; simp only [hc, and_self, ↓reduceIte]
        cases l <;> rfl
      · rename_i hc; simp only [hc, ↓reduceIte]
    all_goals
      simp only [AbstractSlotMultiview.nextNodeLocal,
        AbstractSlotMultiview.nextNodeRule, hR, ↓reduceIte, slotEvent]
      split <;> rfl

theorem node_retiring_fields {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (nk : AbstractSlotMultiview.Node)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : AbstractSlotMultiview.Retiring stk.time trk) :
    let nk' := AbstractSlotMultiview.nextNodeLocal pcall crypto codec stk trk nk
    let all : Prop := match trk.base with | .local_ _ _ (.timeout _) =>
                                           True | _ => False
    (match trk.base with
      | .local_ dest _ _ => nk'.flags =
          AbstractSlotMultiview.nextFlags trk dest nk
      | .global _ => True) ∧
    nk'.entered ⊆ nk.entered ∧
    (all → nk'.entered = ∅) ∧
    (nk'.vproof.isSome = true → nk.vproof.isSome = true) ∧
    (all → nk'.vproof.isNone = true) ∧
    ((nk'.ccert.isSome = true → nk'.ccert = nk.ccert) ∧
        (all → nk'.ccert.isNone = true)) ∧
    (nk.retired = true → nk'.retired = true) ∧
    (all ∧ nk.flags ≠ ∅ → nk'.retired = true) := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    have hR :
        AbstractSlotMultiview.Retiring stk.time ⟨.local_ dest ctx l, abs⟩ := h2
    intro nk' all
    have hn : nk' = AbstractSlotMultiview.nextNodeRule pcall crypto codec stk
        ⟨.local_ dest ctx l, abs⟩ nk := rfl
    cases l <;>
    refine ⟨?_, ?_, fun hg => ?_, ?_, fun hg => ?_,
      ⟨fun hs => ?_, fun ha => ?_⟩, fun hg => ?_, fun hg => ?_⟩ <;>
    rw [hn] <;>
    simp_all [all, AbstractSlotMultiview.nextNodeRule]
    all_goals
      split_ifs at * with hc <;>
        first | (simp_all; done) | (rcases hc with hc | hc <;> simp_all)

theorem slot_entry_reported {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (nk : AbstractSlotMultiview.Node)
    (h1 : match trk.base with | .local_ _ _ (.message _ _ _ _) =>
                               True | _ => False)
    (h2 : nk.vproof.isNone = true)
    (h3 : (AbstractSlotMultiview.nextNodeViewProof pcall stk.extra.priv nk trk
      (slotEvent crypto trk)).isSome = true) :
    let evt := slotEvent crypto trk
    match trk.base, evt with
    | .local_ dest ctx _, .message msg sigs =>
      (pcall.entered ctx.checks stk.extra.priv dest msg sigs).isSome = true
    | _, _ => True := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    cases l with
    | message created src msg presigs =>
      simp only [slotEvent, EnumeratedNetwork.transitionEvent] at h3 ⊢
      have hv : nk.vproof = none := by simpa using h2
      simp [AbstractSlotMultiview.nextNodeViewProof, hv] at h3
      by_contra hne
      simp [hne] at h3
    | _ => exact h1.elim

noncomputable def stepCommit {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) : Option (SeqNum × ViewValue) :=
  match tr.base with
  | .local_ dest ctx _ =>
    AbstractLog.commitAt (interpretPrivateCall pcall0 codec) st.extra dest
      (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.unseal_
        ctx.checkEpoch ctx.merge
  | .global _ => none

theorem stepCommit_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : match (slotTr pcall0 cparams crypto codec st tr qy key).base with
      | .local_ _ _ _ => True
      | .global _ => False) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let cres := stepCommit pcall0 crypto codec st tr
      let trk := slotTr pcall0 cparams crypto codec st tr qy key
      let codeck := JoinProgram.codecAt codec key
      let evtk := slotEvent crypto trk
      match tr.base, trk.base with
      | .local_ _ ctx _, .local_ destk ctxk _ =>
        let checks :=
            LogImplementation.checks key ctx.unseal_ ctx.checkEpoch ctx.merge
        ctxk.checks = checks ∧
        (AbstractSlotMultiview.CommitReceiveTransitionOk codeck (pcall0 codeck)
            (Dafny.IMap.get st.extra key hk).priv destk evtk checks ↔
          (cres.isSome = true ∧ cres.get!.1 = key)) ∧
        (cres.isSome = true ∧ cres.get!.1 = key →
          match evtk with
          | .message msg sigs =>
            (pcall0 codeck).commit checks (Dafny.IMap.get st.extra key hk).priv
              destk msg sigs = some cres.get!.2
          | _ => False)
      | _, _ => True := by
  have hk := h1.1 key
  refine ⟨hk, ?_⟩
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  have hq : qy.isSome = true := h2.2 h3
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have htrk := (slotTr_shape pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) key h2).2.2
  simp only at htrk
  simp only [slotEvent, stepCommit]
  rw [htrk]
  cases l with
  | timeout t =>
    simp
      [slotBaseAt, slotCtxAt, AbstractSlotMultiview.CommitReceiveTransitionOk,
      AbstractLog.commitAt, EnumeratedNetwork.transitionEvent,
        LogImplementation.contextMap]
  | interrupt =>
    simp only [slotBaseAt, slotCtxAt, toMsg_interrupt, ↓reduceIte,
        Option.isSome_some, true_and]
    split_ifs
    · simp [AbstractSlotMultiview.CommitReceiveTransitionOk,
        AbstractLog.commitAt, EnumeratedNetwork.transitionEvent,
          LogImplementation.contextMap]
    · trivial
  | message cr src msg ps =>
    simp only [slotBaseAt, slotCtxAt, ↓reduceIte, Option.isSome_some, true_and]
    by_cases hm :
        ToMsg codec ⟨.local_ dest ctx (.message cr src msg ps), abs⟩ key
    · simp only [hm, ↓reduceIte]
      obtain ⟨v, hv, hvk⟩ : ∃ v, codec.dec msg = some v ∧ v.1 = key := by
        simp only [ToMsg] at hm
        split at hm
        · exact ⟨_, ‹_›, hm⟩
        · exact hm.elim
      have hx := slotSt_extra st key hk
      simp only [EnumeratedNetwork.transitionEvent, AbstractLog.commitAt,
        interpretPrivateCall, privateCommit,
        slotCommit, hv, hvk, hx, slotChecks]
      have hdec : ((JoinProgram.codecAt codec key).dec msg).isSome = true := by
        simp [JoinProgram.codecAt, JoinProgram.decoderAt, hv, hvk]
      refine ⟨rfl, ?_, ?_⟩ <;> split_ifs with hc <;>
        simp_all [AbstractSlotMultiview.CommitReceiveTransitionOk, slotSt]
      exact Option.eq_some_get! _ hc.1
    · simp only [hm, ↓reduceIte]
      split_ifs
      · have hcres : ¬
            ((AbstractLog.commitAt (interpretPrivateCall pcall0 codec) st.extra
            dest
            (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx
                  (EnumeratedNetwork.LocalTransition.message cr src msg ps)))
            ctx.unseal_ ctx.checkEpoch ctx.merge).isSome = true ∧
            (AbstractLog.commitAt (interpretPrivateCall pcall0 codec) st.extra
                dest
            (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx
                  (EnumeratedNetwork.LocalTransition.message cr src msg ps)))
            ctx.unseal_ ctx.checkEpoch ctx.merge).get!.1 = key) := by
          simp only [EnumeratedNetwork.transitionEvent, AbstractLog.commitAt,
            interpretPrivateCall, privateCommit, slotCommit]
          cases hv : codec.dec msg with
          | none => simp
          | some v =>
            have hne : v.1 ≠ key := by simpa [ToMsg, hv] using hm
            simp only
            cases st.extra v.1 with
            | none => simp
            | some e => dsimp only; split_ifs <;> simp [hne]
        simp only [EnumeratedNetwork.transitionEvent,
          AbstractSlotMultiview.CommitReceiveTransitionOk, false_iff]
        exact ⟨rfl, hcres, hcres⟩
      · trivial

theorem slot_decides_on_message {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : match trk.base with
      | .local_ _ _ (.message _ _ _ _) => False
      | .local_ _ _ _ => True
      | .global _ => False)
    (h4 : stk.extra.decided.isNone = true) :
    (AbstractSlotMultiview.nextExtra pcall crypto codec stk
        trk).decided.isNone = true := by
  simp only [AbstractSlotMultiview.nextExtra, AbstractSlotMultiview.nextDecided]
  have hd : ¬ stk.extra.decided.isSome = true := by
    cases hx : stk.extra.decided <;> simp_all
  have hm :
      ¬ (match trk.base with | .local_ _ _ (.message _ _ _ _) =>
                                True | _ => False) := by
    rcases trk with ⟨base, abs⟩
    cases base with
    | global g => simp
    | local_ dest ctx l => cases l <;> simp_all
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => exact absurd h.1 hm
  · rfl

theorem slot_decision_admitted {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : stk.extra.decided.isNone = true) :
    let x' := AbstractSlotMultiview.nextExtra pcall crypto codec stk trk
    x'.decided.isSome = true ∧ x'.decided.get!.isSome = true →
      x'.decided.get!.get! ∈ x'.vals := by
  intro x' hx
  have hd : ¬ stk.extra.decided.isSome = true := by
    cases hx : stk.extra.decided <;> simp_all
  simp only [x', AbstractSlotMultiview.nextExtra,
    AbstractSlotMultiview.nextDecided, ↓reduceIte, hd,
    Bool.false_eq_true] at hx ⊢
  revert hx
  split
  · next h => intro hx; simpa using (Classical.choose_spec h.2).2 (by simpa using hx.2)
  · simp

theorem slot_certxMonotonic_refl {P : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (priv : P) : AbstractSlotMultiview.CertxMonotonic pcall priv priv := by
  intro e kind cert _; rfl

theorem slot_nextPriv_monotonic {P Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce) :
    AbstractSlotMultiview.CertxMonotonic pcall stk.extra.priv
      (AbstractSlotMultiview.nextPriv pcall stk trk) := by
  unfold AbstractSlotMultiview.nextPriv
  split
  · assumption
  · exact slot_certxMonotonic_refl pcall stk.extra.priv

theorem kept_sub {α : Type} (c : Prop) [Decidable c] (A B : Set α) :
    (if c then {p | p ∈ A ∧ p ∈ B} else A) ⊆ A := by
  split
  · exact fun _ h => h.1
  · exact fun _ h => h

theorem dite_some_spec {β : Type} [Inhabited β] (p : Prop) [Decidable p]
    (Q : β → Prop) (f : p → β) (hf : ∀ h, Q (f h)) :
    (if h : p then some (f h) else none).isSome = true →
      Q (if h : p then some (f h) else none).get! := by
  intro h
  by_cases hc : p
  · simp only [hc, ↓reduceDIte, Option.get!_some]; exact hf hc
  · simp [hc] at h

theorem nextExtra_facts {P M Nonce : Type}
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractSlotMultiview.State P)
    (trk : AbstractSlotMultiview.Transition P Nonce)
    (d : NodeID) (kctx : SlotMultiviewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ d kctx l') :
    let x := stk.extra
    let x' := AbstractSlotMultiview.nextExtra pcall crypto codec stk trk
    x'.params = x.params ∧
    (¬ AbstractSlotMultiview.Retiring stk.time trk → x.pfs ⊆ x'.pfs) ∧
    (∀ p, p ∈ x'.pfs ∧ p ∉ x.pfs →
      AbstractSlotMultiview.ValidContextPfAt pcall x.priv p kctx.checks) ∧
    (¬ AbstractSlotMultiview.Retiring stk.time trk → x.props ⊆ x'.props) ∧
    (∀ p, p ∈ x'.props ∧ p ∉ x.props →
      AbstractSlotMultiview.PropAdmitted pcall x.priv p kctx.checks) ∧
    AbstractSlotMultiview.CertxMonotonic pcall x.priv x'.priv ∧
    (x.decided.isSome = true → x'.decided = x.decided) ∧
    (x.decided.isNone = true ∧ x'.decided.isSome = true →
      ∃ w : Nat, pcall.certified x'.priv w = some x'.decided.get!) := by
  intro x x'
  simp only [x', x, AbstractSlotMultiview.nextExtra,
    AbstractSlotMultiview.nextPfs,
    AbstractSlotMultiview.nextProps,
    AbstractSlotMultiview.nextDecided, hb]
  refine ⟨trivial, fun hR => ?_, ?_,
    fun hR => ?_, ?_, slot_nextPriv_monotonic pcall stk trk, ?_, ?_⟩
  · simp only [hR, ↓reduceIte]; exact Set.subset_union_left
  · rintro p ⟨hp | hp, hn⟩
    · exact (hn (kept_sub _ _ _ hp)).elim
    · exact hp.2
  · simp only [hR, ↓reduceIte]; exact Set.subset_union_left
  · rintro p ⟨hp | hp, hn⟩
    · exact (hn (kept_sub _ _ _ hp)).elim
    · exact hp.2
  · intro h; simp [h]
  · rintro ⟨hn, hs⟩
    have hd : ¬ stk.extra.decided.isSome = true := by
      cases hx : stk.extra.decided <;> simp_all
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    revert hs
    exact dite_some_spec _ (fun v => ∃ w : Nat, pcall.certified _ w = some v) _
      (fun h => (Classical.choose_spec h.2).1)

theorem slotTr_not_msg {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (key : SeqNum)
    (h2 : QueryMatchesDest st ⟨.local_ dest ctx l, abs⟩ qy)
    (hm : ¬ ToMsg codec ⟨.local_ dest ctx l, abs⟩ key) :
    match (slotTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy key).base with
    | .local_ _ _ (.message _ _ _ _) => False
    | _ => True := by
  have htrk := (slotTr_shape pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy key h2).2.2
  simp only at htrk
  rw [htrk]
  cases l with
  | timeout t => trivial
  | _ => simp only [slotBaseAt, hm, ↓reduceIte]; split_ifs <;> trivial

theorem honest_slot_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (h7 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let x := Dafny.IMap.get st.extra key hk
      let x' := slotExtraNext pcall0 cparams crypto codec st tr qy key hk
      let pk := pcall0 (JoinProgram.codecAt codec key)
      let apcall := interpretPrivateCall pcall0 codec
      match tr.base with
      | .local_ _ _ _ =>
        x'.params = x.params ∧
        (key ∉ AbstractLog.retired apcall st.time atr → x.pfs ⊆ x'.pfs) ∧
        (∀ p, p ∈ x'.pfs ∧ p ∉ x.pfs →
          AbstractLog.ValidContextPfAt apcall st.extra atr
            (key, p.1, p.2.1, p.2.2)) ∧
        (key ∉ AbstractLog.retired apcall st.time atr → x.props ⊆ x'.props) ∧
        (∀ p, p ∈ x'.props ∧ p ∉ x.props →
          AbstractLog.PropAdmitted apcall st.extra atr (key, p.1, p.2)) ∧
        AbstractSlotMultiview.CertxMonotonic pk x.priv x'.priv ∧
        (x.decided.isSome = true → x'.decided = x.decided) ∧
        (x.decided.isNone = true ∧ ¬ ToMsg codec tr key →
            x'.decided.isNone = true) ∧
        (x.decided.isNone = true ∧ x'.decided.isSome = true →
          (∃ w : Nat, pk.certified x'.priv w = some x'.decided.get!) ∧
          (x'.decided.get!.isSome = true → x'.decided.get!.get! ∈ x'.vals))
      | .global _ => True := by
  have hk := h1.1 key
  refine ⟨hk, ?_⟩
  intro x x' pk apcall
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  dsimp only
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := h3
  obtain ⟨hiff, hqv⟩ := h2
  have hq : qy.isSome = true := hiff.1 hd
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hqm : QueryMatchesDest st ⟨.local_ dest ctx l, abs⟩ (some q) :=
    ⟨fun _ => hd, fun _ => rfl⟩
  obtain ⟨hk', _, hlk, hnk, hqk⟩ :=
    slot_query pcall0 cparams crypto codec st dest
    (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q key
      h1 (hqv q rfl) hd
  have hstk : dest < (slotSt st key hk).nodes.length ∧
      (slotSt st key hk).nodes[dest]!.isSome = true :=
        ⟨by rw [hlk]; exact hd.1, by rw [hnk]; rfl⟩
  cases hb : (slotTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) key).base with
  | global g =>
    have hx' : x' = x := by
      simp only [x', slotExtraNext, hb]
      cases g with
      | noop => rfl
      | _ => simp only [AbstractSlotMultiview.nextBase_old, hb, slotSt]; rfl
    rw [hx']
    refine ⟨rfl, fun _ => subset_rfl, fun p h => (h.2 h.1).elim,
      fun _ => subset_rfl, fun p h => (h.2 h.1).elim,
      slot_certxMonotonic_refl _ _, fun _ => rfl, fun h => h.1, ?_⟩
    rintro ⟨hn, hs⟩
    cases hdx : x.decided <;> simp_all
  | local_ d c l' =>
    obtain ⟨hdd, hc, _⟩ :=
      slot_ctx_honest pcall0 cparams crypto codec st dest ctx l abs q key hqm
      d c l' hb
    subst hdd hc
    have hx' : x' = AbstractSlotMultiview.nextExtra pk crypto
        (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
            (some q) key) := by
      simp only [x', slotExtraNext, hb]
      simp only [AbstractSlotMultiview.nextBase_old, hb, hstk]
      rfl
    have hRet : key ∉ AbstractLog.retired apcall st.time atr →
        ¬ AbstractSlotMultiview.Retiring st.time
          (slotTr pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
              (some q) key) := by
      have SR :=
        slot_retiring pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
        atr (some q) key hqm h3 h4
      exact fun hn hr => hn (SR.2.2.1 hr)
    obtain ⟨f1, f7, f8, f9, f10, f11, f13, f14⟩ :=
      nextExtra_facts pk crypto
      (JoinProgram.codecAt codec key) (slotSt st key hk)
      (slotTr pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩ (some q)
          key) d _ l' hb
    have hU : ∀ e pf, AbstractLog.unsealCtx apcall st.extra atr key e pf =
        pk.unseal_ x.priv
          (LogImplementation.checks key ctx.unseal_ ctx.checkEpoch ctx.merge) e
            pf :=
      fun e pf => unsealCtx_at pcall0 codec st atr d ctx l h4 key hk e pf
    rw [hx']
    refine ⟨f1, fun hn => f7 (hRet hn), ?_, fun hn => f9 (hRet hn), ?_, f11,
        f13, ?_, ?_⟩
    · intro p hp
      have hu := f8 p hp
      show (AbstractLog.unsealCtx apcall st.extra atr key p.1 p.2.1).isSome =
          true ∧ _
      rw [hU]
      exact hu
    · intro p hp
      obtain ⟨pf, hu⟩ := f10 p hp
      refine ⟨pf, ?_⟩
      show (AbstractLog.unsealCtx apcall st.extra atr key p.1 pf).isSome =
          true ∧ _
      rw [hU]
      exact hu
    · rintro ⟨hn, hm⟩
      apply slot_decides_on_message pk crypto _ _ _ (by rw [hb]; trivial)
          _ hn
      have := slotTr_not_msg pcall0 cparams crypto codec st d ctx l abs
          (some q) key hqm hm
      rw [hb] at this ⊢
      cases l' <;> simp_all
    · intro h
      exact ⟨f14 h, fun hs => slot_decision_admitted pk crypto
        (JoinProgram.codecAt codec key)
        (slotSt st key hk) _ (by rw [hb]; trivial) h.1 ⟨h.2, hs⟩⟩

end LogRestriction
