import Lib4.Log.Transition

open Runtime (NodeID Signature)
open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogRestriction

theorem nodeOf_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[id]! =
      some ((vx.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!) :=
  nodeOf_next_h pcall0 cparams crypto codec st tr qy id h1 h2

theorem dest_slotNode {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy) :
    match tr.base with
    | .local_ dest ctx l =>
      ∃ hk : Dafny.IMap.Mem st.extra key,
        Dafny.IMap.Mem st.nodes[dest]!.get! key ∧
        (let n := (st.nodes[dest]!.get! key).get!
         let n' :=
           slotNodeNext pcall0 cparams crypto codec st tr qy dest n key hk
         let cres := stepCommit pcall0 crypto codec st tr
         let tomsg := ToMsg codec tr key
         let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
         let trk := slotTr pcall0 cparams crypto codec st tr qy key
         let ret := AbstractSlotMultiview.Retiring st.time trk
         let all : Prop := match l with | .timeout _ => True | _ => False
         let gated := AbstractLog.ContextStep
                                         (interpretPrivateCall pcall0 codec) ast
                                         atr
         ((¬ match trk.base with | .local_ _ _ _ => True | .global _ => False) →
           n' = n ∧ ¬ all ∧ ¬ tomsg) ∧
         (ret ↔ key ∈ AbstractLog.retired
             (interpretPrivateCall pcall0 codec) st.time atr) ∧
         (¬ ret ∧ gated → (n.vproof.isSome = true → n'.vproof.isSome = true)) ∧
         (¬ ret ∧ ¬ tomsg ∧ gated → (n'.vproof.isSome = true ↔
             (n.vproof.isSome = true ∨
                 (¬ all ∧ key ∈ iterOf (ctx.proposals ()))))) ∧
         (¬ ret ∧ gated → (n'.ccert.isSome = true ↔ (n.ccert.isSome = true ∨
                 (cres.isSome = true ∧ cres.get!.1 = key)))) ∧
         (ret ∧ gated → (n'.vproof.isSome = true → n.vproof.isSome = true) ∧
             (all → n'.vproof.isNone = true)) ∧
         (ret ∧ gated → (n'.ccert.isSome = true → n.ccert.isSome = true) ∧
             (all → n'.ccert.isNone = true)) ∧
         (gated → n.flags ⊆ n'.flags) ∧
         (gated → ∀ p, p ∈ n'.flags ∧ p ∉ n.flags → tomsg ∧
             ¬ ctx.stop p.1 = true) ∧
         (gated ∧ tomsg ∧ n.vproof.isNone = true ∧ n'.vproof.isSome = true →
           let evt := EnumeratedNetwork.transitionEvent crypto tr.base
           match evt with
           | .message msg sigs =>
             let ent := (interpretPrivateCall pcall0 codec).entered
               ctx.unseal_ ctx.checkEpoch ctx.merge st.extra dest msg sigs
             ent.isSome = true ∧ ent.get!.1 = key
           | _ => True) ∧
         (gated ∧ n.retired = true → n'.retired = true) ∧
         (gated ∧ ¬ ret → n'.retired = n.retired) ∧
         (gated ∧ ret ∧ all ∧ n.flags ≠ ∅ → n'.retired = true))
    | .global _ => True := by
  have QB := (slotTr_shape pcall0 cparams crypto codec st tr qy key h2).2.2
  have hq0 := h2
  have hh0 := h3
  have SR := slot_retiring pcall0 cparams crypto codec st tr atr qy key h2 h3 h4
  have hcresT : (stepCommit pcall0 crypto codec st tr).isSome = true →
      (stepCommit pcall0 crypto codec st tr).get!.1 = key →
        ToMsg codec tr key := by
    intro hs hc; rw [← hc]; exact stepCommit_toMsg_t pcall0
        crypto codec st tr hs
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at hh0; exact hh0
  have hq : qy.isSome = true := by
    simp only [QueryMatchesDest, htb]
        at hq0; exact hq0.2 (by simp only [HonestDest, htb]; exact hd)
  have hk := h1.1 key
  have hm := h1.2.1 dest key hd
  refine ⟨hk, hm, ?_⟩
  intro n n' cres tomsg ast trk ret all gated
  revert SR
  dsimp only
  rw [htb]
  rintro ⟨SR1, SR2, SR3⟩
  rw [htb] at QB
  simp only [] at QB
  have hctx : slotCtxAt pcall0 cparams crypto codec tr qy key =
      LogImplementation.contextMap (ctx.proposals ()) ctx key := by
    simp [slotCtxAt, htb, hq]
  have hGlob : (slotTr pcall0 cparams crypto codec st tr qy key).base =
      .global .noop → n' = n := by intro hb; simp only [n', slotNodeNext, hb]
  rcases slotTr_local_shape_t pcall0 cparams crypto codec st tr qy key h2
      dest ctx l htb with
    hb | ⟨kctx, l', hb⟩
  ·
    have hn := hGlob hb
    have hnL :
        ¬ match trk.base with | .local_ _ _ _ => True | .global _ => False := by
      simp only [trk, hb]; exact not_false
    have hnr : ¬ ret := by
      simp only [ret, AbstractSlotMultiview.Retiring, trk, hb]; exact not_false
    have hnot : ¬ ((match (generalizing := false)
        l with | .timeout _ => True | _ => False) ∨ ToMsg codec tr key ∨
        key ∈ iterOf (ctx.proposals ())) := fun h => hnL (SR1.2 h)
    simp only [not_or] at hnot
    obtain ⟨hnall, hntm, hni⟩ := hnot
    refine ⟨fun _ => ⟨hn, hnall, hntm⟩, SR3, fun _ => by rw [hn]; exact id,
      fun _ => by rw [hn]; simp [hni], fun _ => ?_, fun h => absurd h.1 hnr,
      fun h => absurd h.1 hnr, fun _ => by rw [hn], fun _ p hp =>
                                            absurd hp.1
                                            (by rw [hn]; exact hp.2),
      fun h => absurd h.2.1 hntm, fun h => by rw [hn]; exact h.2, fun _ => by rw
                                                                               [hn],
      fun h => absurd h.2.1 hnr⟩
    rw [hn]
    constructor
    · exact Or.inl
    · rintro (h | ⟨hs, hc⟩)
      · exact h
      · exact absurd (hcresT hs hc) hntm
  ·
    have hloc :
        match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ _ => True | .global _ => False := by rw [hb]; trivial
    have hn : n' = AbstractSlotMultiview.nextNodeLocal
        (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n := by
      simp only [n', slotNodeNext, hb, AbstractSlotMultiview.nextNode,
          ↓reduceIte]
    have hshape :
        kctx = LogImplementation.contextMap (ctx.proposals ()) ctx key ∧
        ((∃ t, l = .timeout t ∧ l' = .timeout t) ∨ (tomsg ∧ l' = l) ∨
         (¬ tomsg ∧ l' = .interrupt ∧ key ∈ iterOf (ctx.proposals ()))) := by
      have hb' := hb
      rw [QB] at hb'
      cases l with
      | timeout t =>
        simp only [slotBaseAt, htb, hctx] at hb'
        cases hb'
        exact ⟨rfl, Or.inl ⟨t, rfl, rfl⟩⟩
      | _ =>
        simp only [slotBaseAt, htb, hctx] at hb'
        split_ifs at hb' with h1' h2'
        all_goals first
          | (cases hb'; exact ⟨rfl, Or.inr (Or.inl ⟨h1', rfl⟩)⟩)
          | (cases hb'; exact ⟨rfl, Or.inr (Or.inr ⟨h1', rfl, h2'.2⟩)⟩)
    obtain ⟨hkc, hsh⟩ := hshape
    have hAll :
        (match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ (.timeout _) => True | _ => False) ↔ all := by
      rw [hb]
      rcases hsh with ⟨t, rfl, rfl⟩ | ⟨ht, hl'⟩ | ⟨ht, hl', -⟩
      · exact Iff.rfl
      · subst hl'
        cases l' with
        | timeout t => exact Iff.rfl
        | _ => exact Iff.rfl
      · subst hl'
        cases l with
        | timeout t =>
          have := hb; rw [QB] at this
          simp only [slotBaseAt, htb] at this
          cases this
        | _ => exact Iff.rfl
    have hflags : n'.flags = AbstractSlotMultiview.nextFlags
          (slotTr pcall0 cparams crypto codec st tr qy key) dest n →
        n.flags ⊆ n'.flags ∧ ∀ p, p ∈ n'.flags ∧ p ∉ n.flags → tomsg ∧
          ¬ ctx.stop p.1 = true := by
      intro hf
      rw [hf]
      unfold AbstractSlotMultiview.nextFlags
      rw [hb]
      rcases hsh with ⟨t, rfl, rfl⟩ | ⟨ht, hl'⟩ | ⟨ht, hl', -⟩
      · exact ⟨subset_rfl, fun p hp => absurd hp.1 hp.2⟩
      · subst hl'
        cases l' with
        | message c s m ps =>
          simp only [↓reduceIte]
          refine ⟨Set.subset_union_left, fun p hp => ?_⟩
          rcases hp.1 with h | h
          · exact absurd h hp.2
          · exact ⟨ht, by rw [hkc] at h; exact h.2⟩
        | _ => exact ⟨subset_rfl, fun p hp => absurd hp.1 hp.2⟩
      · subst hl'; exact ⟨subset_rfl, fun p hp => absurd hp.1 hp.2⟩
    by_cases hr : ret
    · have NR :=
        node_retiring_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n hloc hr
      rw [← hn] at NR
      obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := NR
      have hfl : gated → n'.flags = AbstractSlotMultiview.nextFlags
          (slotTr pcall0 cparams crypto codec st tr qy key) dest n := by
        intro hg; have := R1; rw [hb] at this; exact this
      refine ⟨fun h => absurd hloc h, SR3, fun h => absurd hr h.1,
        fun h => absurd hr h.1, fun h => absurd hr h.1, fun hg =>
          ⟨R4, fun ha => R5 (hAll.2 ha)⟩,
        fun hg => ⟨fun hs => ?_, fun ha => R6.2 (hAll.2 ha)⟩,
        fun hg => (hflags (hfl hg)).1, fun hg =>
          (hflags (hfl hg)).2, fun h => ?_,
        fun h => R7 h.2, fun h => absurd hr h.2,
        fun h => R8 ⟨hAll.2 h.2.2.1, h.2.2.2⟩⟩
      · have := R6.1 hs
        rw [this] at hs; exact hs
      · obtain ⟨hg, -, hnv, hsv⟩ := h
        have := R4 hsv
        rw [Option.isNone_iff_eq_none] at hnv
        rw [hnv] at this; exact absurd this (by simp)
    · have NL :=
        node_local_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n hloc hr
      rw [← hn] at NL
      obtain ⟨L1, L2, L3, L4, L5⟩ := NL
      have hfl : gated → n'.flags = AbstractSlotMultiview.nextFlags
          (slotTr pcall0 cparams crypto codec st tr qy key) dest n := by
        intro hg; have := L1; rw [hb] at this; exact this
      have VS := viewProof_step (pcall0 (JoinProgram.codecAt codec key))
        (slotSt st key hk).extra.priv
        n (slotTr pcall0 cparams crypto codec st tr qy key)
        (slotEvent crypto (slotTr pcall0 cparams crypto codec st tr qy key))
          hloc
      refine
        ⟨fun h => absurd hloc h, SR3, fun hg => ?_, fun hg => ?_, fun hg => ?_,
        fun h => absurd h.1 hr, fun h => absurd h.1 hr,
        fun hg => (hflags (hfl hg)).1, fun hg =>
          (hflags (hfl hg)).2, fun h => ?_,
        fun h => by rw [L3]; exact h.2, fun h => L3,
        fun h => absurd h.2.1 hr⟩
      · rw [L4]; exact VS.1
      · obtain ⟨-, hnt, hg⟩ := hg
        rw [L4]
        rcases hsh with ⟨t, rfl, rfl⟩ | ⟨ht, -⟩ | ⟨-, hl', hi⟩
        · have VS2 := VS.2.1
          rw [hb] at VS2
          simp only [] at VS2
          rw [VS2]
          exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd trivial h'.1)⟩
        · exact absurd ht hnt
        · have VS3 := VS.2.2
          rw [hb, hl'] at VS3
          simp only [] at VS3
          have SI := (slotInterrupt_t (ctx.proposals ()) ctx key hi).1
          rw [hkc] at VS3
          have hnall : ¬ all := by
            intro ha
            cases l with
            | timeout t =>
              have := hb; rw [QB] at this
              simp only [slotBaseAt, htb] at this
              cases this
              cases hl'
            | _ => exact ha
          rw [VS3]
          exact iff_of_true (Or.inr SI) (Or.inr ⟨hnall, hi⟩)
      · exact dest_ccert_t pcall0 cparams crypto codec st tr atr qy key dest ctx
          l h1 h2 htb hd h4 h5 hg.2 hk hr
      · obtain ⟨hg, ht, hnv, hsv⟩ := h
        rw [L4] at hsv
        rcases hsh with ⟨t, rfl, rfl⟩ | ⟨-, hl'⟩ | ⟨ht', -⟩
        · simp [tomsg, ToMsg, htb] at ht
        · cases l with
          | message created src msg presigs =>
            subst hl'
            have ER :=
              slot_entry_reported (pcall0 (JoinProgram.codecAt codec key))
              crypto (JoinProgram.codecAt codec key) (slotSt st key hk)
              (slotTr pcall0 cparams crypto codec st tr qy key) n
                (by rw [hb]; trivial) hnv hsv
            simp only [slotEvent, EnumeratedNetwork.transitionEvent, hb] at ER
            have ht' : ToMsg codec tr key := ht
            simp only [ToMsg, htb] at ht'
            simp only [EnumeratedNetwork.transitionEvent, interpretPrivateCall,
                privateEntered]
            revert ht'
            rcases codec.dec msg with _ | v
            · intro h; exact h.elim
            intro hv
            simp only []
            rw [hv, slotSt_extra st key hk]
            simp only []
            have hck : slotChecks ctx.unseal_ ctx.checkEpoch ctx.merge key =
                kctx.checks := by rw [hkc]; rfl
            rw [hck]
            revert ER
            rcases (pcall0 (JoinProgram.codecAt codec key)).entered kctx.checks
              (slotSt st key hk).extra.priv dest msg
                (EnumeratedNetwork.signMessages crypto presigs src) with _ | x
            · simp
            · simp
          | _ => simp [tomsg, ToMsg, htb] at ht
        · exact absurd ht ht'

def EntryAdmitted {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce)
    (key : SeqNum) (e : Nat) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    (key ∈ AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr ∧
        e = ctx.epoch) ∨
    (match evt with
     | .message msg sigs =>
       let ent := (interpretPrivateCall pcall0 codec).entered ctx.unseal_
         ctx.checkEpoch ctx.merge st.extra dest msg sigs
       ent.isSome = true ∧ ent.get!.1 = key ∧ ent.get!.2.1 = e
     | _ => False)
  | .global _ => False

def SlotStartT {Nonce : Type} (kctx : SlotMultiviewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (e : Nat) : Prop :=
  match l' with
  | .interrupt =>
      (match kctx.interrupt () with | .propose _ _ => True | .noop => False) ∧
      kctx.epoch = e
  | _ => False

def SlotMsgEntT {P Nonce : Type} (pk : AbstractSlotMultiview.PrivateCall P)
    (priv : P) (crypto : Cryptosystem Nonce) (dest : NodeID)
    (kctx : SlotMultiviewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (e : Nat) : Prop :=
  match EnumeratedNetwork.transitionEvent crypto
      (.local_ dest kctx l' : EnumeratedNetwork.Transition
          SlotMultiviewAPI.Context Nonce) with
  | .message msg sigs =>
    (pk.entered kctx.checks priv dest msg sigs).isSome = true ∧
    (pk.entered kctx.checks priv dest msg sigs).get!.1 = e
  | _ => False

theorem entered_log_t {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (key : SeqNum)
    (hk : Dafny.IMap.Mem st.extra key)
    (props : List LogAPI.Proposal) (ctx : LogAPI.Context) (dest : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (hv : match codec.dec msg with | some v => v.1 = key | none => False) :
    (interpretPrivateCall pcall0 codec).entered ctx.unseal_ ctx.checkEpoch
        ctx.merge st.extra dest msg sigs =
      ((pcall0 (JoinProgram.codecAt codec key)).entered
        (LogImplementation.contextMap props ctx key).checks
          (slotSt st key hk).extra.priv dest msg
        sigs).map (fun x => (key, x.1, x.2)) := by
  simp only [interpretPrivateCall, privateEntered]
  revert hv
  rcases codec.dec msg with _ | v
  · intro h; exact h.elim
  intro hv
  simp only []
  rw [hv, slotSt_extra st key hk]
  simp only []
  have hck : slotChecks ctx.unseal_ ctx.checkEpoch ctx.merge key =
      (LogImplementation.contextMap props ctx key).checks := rfl
  rw [hck]
  cases (pcall0 (JoinProgram.codecAt codec key)).entered
    (LogImplementation.contextMap props ctx key).checks
      (slotSt st key hk).extra.priv dest msg
    sigs <;> rfl

theorem dest_slot_entered {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (h7 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) atr) :
    match tr.base with
    | .local_ dest _ l =>
      ∃ hk : Dafny.IMap.Mem st.extra key,
        Dafny.IMap.Mem st.nodes[dest]!.get! key ∧
        (let n := (st.nodes[dest]!.get! key).get!
         let n' :=
           slotNodeNext pcall0 cparams crypto codec st tr qy dest n key hk
         let trk := slotTr pcall0 cparams crypto codec st tr qy key
         (¬ AbstractSlotMultiview.Retiring st.time trk →
             n.entered ⊆ n'.entered) ∧
         (AbstractSlotMultiview.Retiring st.time trk → n'.entered ⊆ n.entered ∧
           ((match l with | .timeout _ => True | _ => False) →
               n'.entered = ∅)) ∧
         (∀ e, e ∈ n'.entered ∧ e ∉ n.entered →
           EntryAdmitted pcall0 crypto codec st tr atr key e))
    | .global _ => True := by
  have QB := (slotTr_shape pcall0 cparams crypto codec st tr qy key h2).2.2
  have hq0 := h2
  have hh0 := h3
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have PA := proposed_at_t pcall0 codec tr atr key hl0 h4
  have hEA : ∀ e, EntryAdmitted pcall0 crypto codec st tr atr key e ↔
      match tr.base with
      | .local_ dest ctx _ =>
        (key ∈ AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr ∧
            e = ctx.epoch) ∨
        (match EnumeratedNetwork.transitionEvent crypto tr.base with
         | .message msg sigs =>
           let ent := (interpretPrivateCall pcall0 codec).entered ctx.unseal_
             ctx.checkEpoch ctx.merge st.extra dest msg sigs
           ent.isSome = true ∧ ent.get!.1 = key ∧ ent.get!.2.1 = e
         | _ => False)
      | .global _ => False := fun e => Iff.rfl
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  rw [htb] at QB PA
  simp only [] at QB PA
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at hh0; exact hh0
  have hq : qy.isSome = true := by
    simp only [QueryMatchesDest, htb]
        at hq0; exact hq0.2 (by simp only [HonestDest, htb]; exact hd)
  have hk := h1.1 key
  have hm := h1.2.1 dest key hd
  refine ⟨hk, hm, ?_⟩
  intro n n'
  have hctx : slotCtxAt pcall0 cparams crypto codec tr qy key =
      LogImplementation.contextMap (ctx.proposals ()) ctx key := by
    simp [slotCtxAt, htb, hq]
  have hGlob : (slotTr pcall0 cparams crypto codec st tr qy key).base =
      .global .noop → n' = n := by intro hb; simp only [n', slotNodeNext, hb]
  have hNew :
      ∀ (kctx : SlotMultiviewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce),
      (slotTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ dest kctx l' →
      (¬ AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key) →
        n.entered ⊆ n'.entered) ∧
      (AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key) →
        n'.entered ⊆ n.entered ∧
        ((match (slotTr pcall0 cparams crypto codec st tr qy key).base with
          | .local_ _ _ (.timeout _) => True | _ => False) → n'.entered = ∅)) ∧
      ∀ e, e ∈ n'.entered ∧ e ∉ n.entered → SlotStartT kctx l' e ∨
        SlotMsgEntT (pcall0 (JoinProgram.codecAt codec key))
          (slotSt st key hk).extra.priv crypto dest kctx l' e := by
    intro kctx l' hb
    have hloc :
        match (slotTr pcall0 cparams crypto codec st tr qy key).base with
        | .local_ _ _ _ => True | .global _ => False := by rw [hb]; trivial
    have hn : n' = AbstractSlotMultiview.nextNodeLocal
        (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n := by
      simp only [n', slotNodeNext, hb, AbstractSlotMultiview.nextNode,
          ↓reduceIte]
    by_cases hr : AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key)
    · have NR :=
        node_retiring_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n hloc hr
      rw [← hn] at NR
      obtain ⟨-, R2, R3, -⟩ := NR
      exact ⟨fun h => absurd hr h, fun _ => ⟨R2, fun ha => R3 ha⟩,
        fun e he => absurd (R2 he.1) he.2⟩
    · have NL :=
        node_local_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) (slotSt st key hk)
        (slotTr pcall0 cparams crypto codec st tr qy key) n hloc hr
      rw [← hn] at NL
      have hE : n'.entered = n.entered ∪
          {e | e ∈ (slotTr pcall0 cparams crypto codec st tr qy key).abs.entered ∧
            (SlotStartT kctx l' e ∨
             SlotMsgEntT (pcall0 (JoinProgram.codecAt codec key))
               (slotSt st key hk).extra.priv crypto dest kctx l' e)} := by
        rw [NL.2.1]
        unfold AbstractSlotMultiview.nextEntered AbstractSlotMultiview.ProposeAt
        simp only [slotEvent]
        rw [hb]
        cases l' <;> rfl
      rw [hE]
      refine ⟨fun _ => Set.subset_union_left, fun h => absurd h hr, ?_⟩
      rintro e ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h.2
  have hGlobR : (slotTr pcall0 cparams crypto codec st tr qy key).base =
      .global .noop →
      ¬ AbstractSlotMultiview.Retiring st.time
        (slotTr pcall0 cparams crypto codec st tr qy key) := by
    intro hb; unfold AbstractSlotMultiview.Retiring; rw [hb]; exact not_false
  cases l with
  | timeout t =>
    have hb : (slotTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ dest (LogImplementation.contextMap (ctx.proposals ()) ctx key)
          (.timeout t) := by
      rw [QB]; simp only [slotBaseAt, htb, hctx]
    obtain ⟨hs1, hs2, hnew⟩ := hNew _ _ hb
    refine
        ⟨hs1, fun hr => ⟨(hs2 hr).1, fun _ => (hs2 hr).2 (by rw [hb]; trivial)⟩,
        fun e he => ?_⟩
    rcases hnew e he with h | h
    · exact h.elim
    · exact h.elim
  | interrupt =>
    have hnt : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
    by_cases hi : key ∈ iterOf (ctx.proposals ())
    · have hb : (slotTr pcall0 cparams crypto codec st tr qy key).base =
          .local_ dest (LogImplementation.contextMap (ctx.proposals ()) ctx key)
            .interrupt := by
        rw [QB]; simp only [slotBaseAt, htb, hctx, hq, hi, true_and,
            ToMsg, ↓reduceIte]
      obtain ⟨hs1, hs2, hnew⟩ := hNew _ _ hb
      refine ⟨hs1, fun hr => ⟨(hs2 hr).1, fun ha => ha.elim⟩, fun e he => ?_⟩
      rcases hnew e he with h | h
      · rw [hEA, htb]
        exact Or.inl ⟨(PA.2 hnt).2 ⟨not_false, hi⟩, h.2.symm⟩
      · exact h.elim
    · have hb : (slotTr pcall0 cparams crypto codec st tr qy key).base =
          .global .noop := by
        rw [QB]; simp only [slotBaseAt, htb, hq, hi, true_and,
            ToMsg, ↓reduceIte]
      rw [hGlob hb]
      exact ⟨fun _ => subset_refl _, fun hr => absurd hr (hGlobR hb),
          fun e he => absurd he.1 he.2⟩
  | message created src msg presigs =>
    by_cases ht : ToMsg codec tr key
    · have hb : (slotTr pcall0 cparams crypto codec st tr qy key).base =
          .local_ dest (LogImplementation.contextMap (ctx.proposals ()) ctx key)
            (.message created src msg presigs) := by
        rw [QB]; simp only [slotBaseAt, htb, hctx, ht, ↓reduceIte]
      obtain ⟨hs1, hs2, hnew⟩ := hNew _ _ hb
      refine ⟨hs1, fun hr => ⟨(hs2 hr).1, fun ha => ha.elim⟩, fun e he => ?_⟩
      rcases hnew e he with h | h
      · exact h.elim
      · rw [hEA, htb]
        right
        simp only [SlotMsgEntT, EnumeratedNetwork.transitionEvent] at h ⊢
        have ht' := ht
        simp only [ToMsg, htb] at ht'
        rw [entered_log_t pcall0 codec st key hk (ctx.proposals ()) ctx
            dest msg _ ht']
        revert h
        cases (pcall0 (JoinProgram.codecAt codec key)).entered
          (LogImplementation.contextMap (ctx.proposals ()) ctx key).checks
          (slotSt st key hk).extra.priv dest msg
            (EnumeratedNetwork.signMessages crypto presigs src) <;> simp
    · by_cases hi : key ∈ iterOf (ctx.proposals ())
      · have hb : (slotTr pcall0 cparams crypto codec st tr qy key).base =
            .local_ dest
              (LogImplementation.contextMap (ctx.proposals ()) ctx key)
              .interrupt := by
          rw [QB]; simp only [slotBaseAt, htb, hctx, hq, hi, true_and,
              ht, ↓reduceIte]
        obtain ⟨hs1, hs2, hnew⟩ := hNew _ _ hb
        refine ⟨hs1, fun hr => ⟨(hs2 hr).1, fun ha => ha.elim⟩, fun e he => ?_⟩
        rcases hnew e he with h | h
        · rw [hEA, htb]
          exact Or.inl ⟨(PA.2 ht).2 ⟨not_false, hi⟩, h.2.symm⟩
        · exact h.elim
      · have hb : (slotTr pcall0 cparams crypto codec st tr qy key).base =
            .global .noop := by
          rw [QB]; simp only [slotBaseAt, htb, hq, hi, true_and, ht, ↓reduceIte]
        rw [hGlob hb]
        exact ⟨fun _ => subset_refl _, fun hr => absurd hr (hGlobR hb),
          fun e he => absurd he.1 he.2⟩

theorem other_slotNode {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractLog.Transition (Private P) Nonce) (qy : Option Query)
    (id : NodeID) (key : SeqNum) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : atr.base = tr.base)
    (h5 : atr.abs = interpretTransition pcall0 cparams crypto codec st tr qy)
    (h6 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      (match tr.base with | .local_ dest _ _ => id ≠
                           dest | .global _ => False)) :
    ∃ hk : Dafny.IMap.Mem st.extra key, Dafny.IMap.Mem st.nodes[id]!.get! key ∧
      (let n := (st.nodes[id]!.get! key).get!
       let n' := slotNodeNext pcall0 cparams crypto codec st tr qy id n key hk
       let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
         interpretNode st
       n'.vproof = n.vproof ∧
       n'.flags = n.flags ∧
       n'.entered = n.entered ∧
       n'.retired = n.retired ∧
       ((HonestDest st tr → AbstractLog.ContextStep
           (interpretPrivateCall pcall0 codec) ast atr) → n' = n)) := by
  obtain ⟨hid, hs, hne⟩ := h6
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; cases tr.base <;> simp
  have hne' : id ≠ dest := by rw [htb] at hne; exact hne
  have hk := h1.1 key
  refine ⟨hk, h1.2.1 id key ⟨hid, hs⟩, ?_⟩
  intro n n' ast
  have hpart : n'.vproof = n.vproof ∧ n'.flags = n.flags ∧
      n'.entered = n.entered ∧ n'.retired = n.retired := by
    rcases slotTr_local_shape_t pcall0 cparams crypto codec st tr qy key h2
        dest ctx l htb with
      hb | ⟨kctx, l', hb⟩
    · simp only [n', slotNodeNext, hb, and_self]
    · simp only [n', slotNodeNext, hb, AbstractSlotMultiview.nextNode,
          hne', ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial⟩
  exact ⟨hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2, fun hcs =>
    other_unchanged_t pcall0 cparams crypto codec st tr atr qy key id dest ctx l
      n h1 h2 htb hne' h4 h5 hcs hk⟩

theorem startedWitness_t {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (st' : State P)
    (tr : Transition P Nonce) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l)
    (h : (startedWitness codec st' tr).isSome = true) :
    ToMsg codec tr (startedWitness codec st' tr).get! ∧ (st'.nodes[dest]!.get!
        (startedWitness codec st' tr).get!).get!.vproof.isSome = true := by
  revert h
  unfold startedWitness ToMsg
  rw [htb]
  cases l with
  | message created src msg presigs =>
    simp only []
    cases codec.dec msg with
    | none => simp
    | some v =>
      simp only []
      split_ifs with hc
      · intro _; exact ⟨rfl, hc.2.2.2⟩
      · simp
  | _ => simp

theorem startedWitness_of_t {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (st' : State P)
    (tr : Transition P Nonce) (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l)
    (key : SeqNum) (h1 : ToMsg codec tr key)
    (h2 : dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true)
    (h3 : Dafny.IMap.Mem st'.nodes[dest]!.get! key)
    (h4 : (st'.nodes[dest]!.get! key).get!.vproof.isSome = true) :
    startedWitness codec st' tr = some key := by
  revert h1
  unfold startedWitness ToMsg
  rw [htb]
  cases l with
  | message created src msg presigs =>
    simp only []
    cases codec.dec msg with
    | none => simp
    | some v =>
      intro hv
      simp only [] at hv ⊢
      rw [hv, ite_true_t _ _ ⟨h2.1, h2.2, h3, h4⟩]
  | _ => simp

theorem logDoneAfter_dest_t {P M Nonce : Type}
    (apcall : AbstractLog.PrivateCall (Private P))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (ast : AbstractLog.State (Private P))
    (atr : AbstractLog.Transition (Private P) Nonce)
    (dest : NodeID) (ctx : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h : atr.base = .local_ dest ctx l) :
    logDoneAfter apcall crypto codec ast atr dest =
      (AbstractLog.nextNodeLocal apcall crypto codec ast atr
          ast.nodes[dest]!.get!).done := by
  unfold logDoneAfter
  rw [h]
  simp only [↓reduceIte]

noncomputable def destAfter {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : Node :=
  let st' := simNext pcall0 cparams crypto codec st tr qy
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome =
        true then st'.nodes[dest]!.get!
    else fun _ => none
  | .global _ => fun _ => none

noncomputable def destRule {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : AbstractLog.Node :=
  let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
    interpretNode st
  let atr : AbstractLog.Transition (Private P) Nonce :=
    { base := tr.base, abs := interpretTransition pcall0 cparams crypto
        codec st tr qy }
  match tr.base with
  | .local_ dest _ _ =>
    AbstractLog.nextNodeLocal (interpretPrivateCall pcall0 codec)
      crypto codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
  | .global _ => default

theorem destAfter_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h3 : HonestDest st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let node1 := destAfter pcall0 cparams crypto codec st tr qy
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get! = node1 ∧
      (∀ key : SeqNum, ∃ hk : Dafny.IMap.Mem st.extra key,
        Dafny.IMap.Mem st.nodes[dest]!.get! key ∧ Dafny.IMap.Mem node1 key ∧
        (node1 key).get! =
          slotNodeNext pcall0 cparams crypto codec st tr qy dest
            (st.nodes[dest]!.get! key).get! key hk) ∧
      atrabs.kdone = doneOf node1 ∧
      atrabs.kactive = activeOf node1 ∧
      atrabs.kentered = enteredOf node1 ∧
      atrabs.retired = retiredOf node1 ∧
      atrabs.flags = flagsOf node1 ∧
      atrabs.entered = enteredOf node1 ∧
      atrabs.started = startedWitness codec st' tr
    | .global _ => True := by
  intro st' node1 atrabs
  have hh0 := h3
  have NS := step_nodes_shape pcall0 cparams crypto codec st tr qy
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have SKK := fun (dest : NodeID)
      (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
      (key : SeqNum) =>
    stepNode_key pcall0 cparams crypto codec st tr qy dest key hl0 hd
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at hh0; exact hh0
  have hlen : st'.nodes.length = st.nodes.length := NS.2.1
  have hs' :
      st'.nodes[dest]!.isSome = true := by rw [NS.2.2.1 dest hd.1]; exact hd.2
  have hl' : dest < st'.nodes.length := by rw [hlen]; exact hd.1
  have hn1 : node1 = st'.nodes[dest]!.get! := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome =
            true then st'.nodes[dest]!.get!
        else fun _ => none
      | .global _ => fun _ => none) = _
    rw [htb]
    exact ite_true_t _ _ ⟨hl', hs'⟩
  have hDN : destNode st' tr = some st'.nodes[dest]!.get! := by
    unfold destNode; rw [htb]; exact ite_true_t _ _ ⟨hl', hs'⟩
  rw [hn1]
  refine ⟨hlen, hs', rfl, fun key => ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · obtain ⟨-, -, hmem, hval⟩ := SKK dest hd key
    have hm := h1.2.1 dest key hd
    exact ⟨h1.1 key, hm, hmem.2 ⟨h1.1 key, hm⟩, hval ⟨h1.1 key, hm⟩⟩
  · show
        (let d := destNode st' tr; if d.isSome =
          true then doneOf d.get! else ∅) = _
    simp only [hDN, Option.isSome_some, ↓reduceIte, Option.get!_some]
  · show
        (let d := destNode st' tr; if d.isSome =
          true then activeOf d.get! else ∅) = _
    simp only [hDN, Option.isSome_some, ↓reduceIte, Option.get!_some]
  · show
        (let d := destNode st' tr; if d.isSome =
          true then enteredOf d.get! else ∅) = _
    simp only [hDN, Option.isSome_some, ↓reduceIte, Option.get!_some]
  · show destRetired st' tr = _
    unfold destRetired; rw [htb]; exact ite_true_t _ _ ⟨hl', hs'⟩
  · show flagsWitness st' tr = _
    unfold flagsWitness; rw [htb]; exact ite_true_t _ _ ⟨hl', hs'⟩
  · show enteredWitness st' tr = _
    unfold enteredWitness; rw [htb]; exact ite_true_t _ _ ⟨hl', hs'⟩

theorem dest_active {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hg0 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }) :
    activeOf (destAfter pcall0 cparams crypto codec st tr qy) =
      (destRule pcall0 cparams crypto codec st tr qy).active := by
  have hh0 := h3
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have DK := destAfter_key pcall0 cparams crypto codec st tr qy h1 h3
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := hh0; simp only [HonestDest, htb] at this; exact this
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  revert DK
  dsimp only
  rw [htb]
  intro DK
  obtain ⟨hlen, hs', hn1, SK, Hkd, Hka, Hke, Hret, Hfl, Hen, Hst⟩ := DK
  generalize hN1 : destAfter pcall0 cparams crypto codec st tr qy = node1 at *
  set ast :=
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st
    with hast_def
  set atr : AbstractLog.Transition (Private P) Nonce :=
    { base := tr.base, abs := interpretTransition pcall0 cparams crypto
        codec st tr qy }
    with hatr_def
  have hab : atr.base = .local_ dest ctx l := htb
  have hR : destRule pcall0 cparams crypto codec st tr qy =
      AbstractLog.nextNodeLocal (interpretPrivateCall pcall0 codec)
        crypto codec ast atr (interpretNodeAt st.nodes[dest]!.get!) := by
    show (match tr.base with
      | .local_ dest _ _ => AbstractLog.nextNodeLocal
                             (interpretPrivateCall pcall0 codec) crypto
          codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
      | .global _ => default) = _
    rw [htb]
  have hM : ∀ key, Dafny.IMap.Mem st.nodes[dest]!.get! key :=
      fun key => h1.2.1 dest key hd
  have hM1 : ∀ key, Dafny.IMap.Mem node1 key := fun key => (SK key).2.2.1
  have hV : ∀ key, (node1 key).get! =
      slotNodeNext pcall0 cparams crypto codec st tr qy dest
      (st.nodes[dest]!.get! key).get! key (h1.1 key) :=
        fun key => (SK key).2.2.2
  rw [hR]
  unfold AbstractLog.nextNodeLocal
  rw [hab]
  simp only []
  have hcs' := hg0
  have hg : AbstractLog.ContextStep
      (interpretPrivateCall pcall0 codec) ast atr := hcs'
  have hKA : atr.abs.kactive = activeOf node1 := Hka
  rw [hKA]
  ext key
  have DN := dest_slotNode pcall0 cparams crypto codec st tr atr qy key
      h1 QM h3 rfl rfl
  rw [htb] at DN
  obtain ⟨hk, hm, -, D2, D3, D4, -, D6, -, -, -, D10, -⟩ := DN
  rw [← hV key] at D3 D4 D6 D10
  have PA := proposed_at_t pcall0 codec tr atr key hl0 rfl
  rw [htb] at PA
  obtain ⟨PA1, PA2⟩ := PA
  simp only [] at PA2
  have hSt : atr.abs.started = startedWitness codec
    (simNext pcall0 cparams crypto codec st tr qy) tr := rfl
  rw [hSt]
  simp only [activeOf, interpretNodeAt, Set.mem_union, Set.mem_ofPred_eq,
      hM1 key, hM key, true_and]
  have hl' :
      dest < (simNext pcall0 cparams crypto codec st tr qy).nodes.length := by
    rw [hlen]; exact hd.1
  by_cases hR : AbstractSlotMultiview.Retiring st.time
      (slotTr pcall0 cparams crypto codec st tr qy key)
  · have hRl := D2.1 hR
    obtain ⟨D6a, D6b⟩ := D6 ⟨hR, hg⟩
    constructor
    · intro h
      refine ⟨Or.inl (Or.inl (D6a h)), Or.inr ⟨?_, h⟩⟩
      cases l with
      | timeout t =>
        have := D6b trivial
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at h
        simp at h
      | _ => rfl
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact absurd hRl h
      · exact h
  · have hnR : key ∉ AbstractLog.retired (interpretPrivateCall pcall0 codec)
        ast.time atr := fun h => hR (D2.2 h)
    simp only [hnR, not_false_eq_true, true_or, and_true]
    cases l with
    | message created src msg presigs =>
      by_cases ht : ToMsg codec tr key
      · have hnp := PA1 ht
        simp only [hnp, or_false]
        constructor
        · intro hs
          by_cases hn : ((st.nodes[dest]!.get! key).get!).vproof.isSome = true
          · exact Or.inl hn
          · right
            have hnone : ((st.nodes[dest]!.get! key).get!).vproof.isNone =
                true := by simpa using hn
            have E6 := D10 ⟨hg, ht, hnone, hs⟩
            simp only [EnumeratedNetwork.transitionEvent] at E6
            have hSW : startedWitness codec
                (simNext pcall0 cparams crypto codec st tr qy) tr =
                some key :=
              startedWitness_of_t codec _ tr dest ctx _ htb key ht ⟨hl', hs'⟩
                (by rw [hn1]; exact hM1 key) (by rw [hn1]; exact hs)
            rw [hSW]
            split_ifs with hc
            · exact Set.mem_singleton _
            · exfalso; apply hc
              exact ⟨⟨rfl, (slotx_toMsg_t pcall0 codec tr key dest ctx created
                src msg presigs htb).2 ht⟩, E6.1, E6.2⟩
        · rintro (h | h)
          · exact D3 ⟨hR, hg⟩ h
          · split_ifs at h with hc
            · have hk' : key = (startedWitness codec
                  (simNext pcall0 cparams crypto codec st tr qy) tr).get! := h
              have SWT := startedWitness_t codec _ tr dest ctx _ htb hc.1.1
              rw [hn1, ← hk'] at SWT
              exact SWT.2
            · exact h.elim
      · rw [D4 ⟨hR, ht, hg⟩, PA2 ht]
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · exfalso
            split_ifs at h with hc
            · have hk' : key = (startedWitness codec
                  (simNext pcall0 cparams crypto codec st tr qy) tr).get! := h
              have SWT := startedWitness_t codec _ tr dest ctx _ htb hc.1.1
              rw [← hk'] at SWT
              exact ht SWT.1
            · exact h
    | timeout t =>
      have ht : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
      simp only [Set.mem_empty_iff_false, false_and, ↓reduceIte, or_false]
      rw [D4 ⟨hR, ht, hg⟩, PA2 ht]
    | interrupt =>
      have ht : ¬ ToMsg codec tr key := by simp [ToMsg, htb]
      simp only [Set.mem_empty_iff_false, false_and, ↓reduceIte, or_false]
      rw [D4 ⟨hR, ht, hg⟩, PA2 ht]

theorem dest_done {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hg0 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }) :
    doneOf (destAfter pcall0 cparams crypto codec st tr qy) =
      (destRule pcall0 cparams crypto codec st tr qy).done := by
  have hh0 := h3
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have DK := destAfter_key pcall0 cparams crypto codec st tr qy h1 h3
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := hh0; simp only [HonestDest, htb] at this; exact this
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  revert DK
  dsimp only
  rw [htb]
  intro DK
  obtain ⟨hlen, hs', hn1, SK, Hkd, Hka, Hke, Hret, Hfl, Hen, Hst⟩ := DK
  generalize hN1 : destAfter pcall0 cparams crypto codec st tr qy = node1 at *
  set ast :=
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st
    with hast_def
  set atr : AbstractLog.Transition (Private P) Nonce :=
    { base := tr.base, abs := interpretTransition pcall0 cparams crypto
        codec st tr qy }
    with hatr_def
  have hab : atr.base = .local_ dest ctx l := htb
  have hR : destRule pcall0 cparams crypto codec st tr qy =
      AbstractLog.nextNodeLocal (interpretPrivateCall pcall0 codec)
        crypto codec ast atr (interpretNodeAt st.nodes[dest]!.get!) := by
    show (match tr.base with
      | .local_ dest _ _ => AbstractLog.nextNodeLocal
                             (interpretPrivateCall pcall0 codec) crypto
          codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
      | .global _ => default) = _
    rw [htb]
  have hM : ∀ key, Dafny.IMap.Mem st.nodes[dest]!.get! key :=
      fun key => h1.2.1 dest key hd
  have hM1 : ∀ key, Dafny.IMap.Mem node1 key := fun key => (SK key).2.2.1
  have hV : ∀ key, (node1 key).get! =
      slotNodeNext pcall0 cparams crypto codec st tr qy dest
      (st.nodes[dest]!.get! key).get! key (h1.1 key) :=
        fun key => (SK key).2.2.2
  obtain ⟨-, -, -, -, LD⟩ :=
      logDoneAfter_at pcall0 cparams crypto codec st tr qy dest h1 h2 h3 hd hg0
  have hast : ast.nodes[dest]!.get! = interpretNodeAt st.nodes[dest]!.get! := by
    rw [ast_nodes_get codec st dest hd.1]; simp
        only [hd.2, ↓reduceIte, Option.get!_some]
  rw [logDoneAfter_dest_t _ crypto codec ast atr dest ctx l hab, hast, hn1]
      at LD
  rw [hR]
  exact LD.symm

theorem destFlags {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hg0 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }) :
    flagsOf (destAfter pcall0 cparams crypto codec st tr qy) =
      (destRule pcall0 cparams crypto codec st tr qy).flags := by
  have hh0 := h3
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have DK := destAfter_key pcall0 cparams crypto codec st tr qy h1 h3
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := hh0; simp only [HonestDest, htb] at this; exact this
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  revert DK
  dsimp only
  rw [htb]
  intro DK
  obtain ⟨hlen, hs', hn1, SK, Hkd, Hka, Hke, Hret, Hfl, Hen, Hst⟩ := DK
  generalize hN1 : destAfter pcall0 cparams crypto codec st tr qy = node1 at *
  set ast :=
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st
    with hast_def
  set atr : AbstractLog.Transition (Private P) Nonce :=
    { base := tr.base, abs := interpretTransition pcall0 cparams crypto
        codec st tr qy }
    with hatr_def
  have hab : atr.base = .local_ dest ctx l := htb
  have hR : destRule pcall0 cparams crypto codec st tr qy =
      AbstractLog.nextNodeLocal (interpretPrivateCall pcall0 codec)
        crypto codec ast atr (interpretNodeAt st.nodes[dest]!.get!) := by
    show (match tr.base with
      | .local_ dest _ _ => AbstractLog.nextNodeLocal
                             (interpretPrivateCall pcall0 codec) crypto
          codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
      | .global _ => default) = _
    rw [htb]
  have hM : ∀ key, Dafny.IMap.Mem st.nodes[dest]!.get! key :=
      fun key => h1.2.1 dest key hd
  have hM1 : ∀ key, Dafny.IMap.Mem node1 key := fun key => (SK key).2.2.1
  have hV : ∀ key, (node1 key).get! =
      slotNodeNext pcall0 cparams crypto codec st tr qy dest
      (st.nodes[dest]!.get! key).get! key (h1.1 key) :=
        fun key => (SK key).2.2.2
  rw [hR]
  unfold AbstractLog.nextNodeLocal
  rw [hab]
  simp only []
  have hcs' := hg0
  have DF :
      ∀ key, (st.nodes[dest]!.get! key).get!.flags ⊆ (node1 key).get!.flags ∧
      ∀ p, p ∈ (node1 key).get!.flags ∧
        p ∉ (st.nodes[dest]!.get! key).get!.flags →
        ToMsg codec tr key ∧ ¬ ctx.stop p.1 = true := by
    intro key
    have DN := dest_slotNode pcall0 cparams crypto codec st tr atr qy key
        h1 QM h3 rfl rfl
    rw [htb] at DN
    obtain ⟨hk, hm, -, -, -, -, -, -, -, D8, D9, -⟩ := DN
    rw [hV key]
    exact ⟨D8 hcs', D9 hcs'⟩
  have hFW : atr.abs.flags = flagsOf node1 := Hfl
  unfold AbstractLog.nextFlags
  rw [hab]
  have hmemF : ∀ (nd : Node) (q : SeqNum × Nat × ViewValue),
      (∀ k, Dafny.IMap.Mem nd k) →
        (q ∈ flagsOf nd ↔ (q.2.1, q.2.2) ∈ (nd q.1).get!.flags) := by
    intro nd q hmk
    simp only [flagsOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n0, p, ⟨-, hp⟩, rfl⟩; exact hp
    · intro hp; exact ⟨q.1, (q.2.1, q.2.2), ⟨hmk _, hp⟩, rfl⟩
  cases l with
  | message created src msg presigs =>
    simp only [↓reduceIte, hFW, interpretNodeAt]
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmemF _ q hM1, hmemF _ q hM]
    constructor
    · intro hp
      by_cases hin : (q.2.1, q.2.2) ∈ (st.nodes[dest]!.get! q.1).get!.flags
      · exact Or.inl hin
      · exact Or.inr ⟨hp, ((DF q.1).2 _ ⟨hp, hin⟩).2⟩
    · rintro (h | ⟨h, -⟩)
      · exact (DF q.1).1 h
      · exact h
  | _ =>
    simp only [interpretNodeAt]
    ext q
    simp only [hmemF _ q hM1, hmemF _ q hM]
    constructor
    · intro hp
      by_contra hin
      have := ((DF q.1).2 _ ⟨hp, hin⟩).1
      simp [ToMsg, htb] at this
    · intro h; exact (DF q.1).1 h

theorem destEntered {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hg0 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }) :
    enteredOf (destAfter pcall0 cparams crypto codec st tr qy) =
      (destRule pcall0 cparams crypto codec st tr qy).entered := by
  have hh0 := h3
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have DK := destAfter_key pcall0 cparams crypto codec st tr qy h1 h3
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := hh0; simp only [HonestDest, htb] at this; exact this
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  revert DK
  dsimp only
  rw [htb]
  intro DK
  obtain ⟨hlen, hs', hn1, SK, Hkd, Hka, Hke, Hret, Hfl, Hen, Hst⟩ := DK
  generalize hN1 : destAfter pcall0 cparams crypto codec st tr qy = node1 at *
  set ast :=
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st
    with hast_def
  set atr : AbstractLog.Transition (Private P) Nonce :=
    { base := tr.base, abs := interpretTransition pcall0 cparams crypto
        codec st tr qy }
    with hatr_def
  have hab : atr.base = .local_ dest ctx l := htb
  have hR : destRule pcall0 cparams crypto codec st tr qy =
      AbstractLog.nextNodeLocal (interpretPrivateCall pcall0 codec)
        crypto codec ast atr (interpretNodeAt st.nodes[dest]!.get!) := by
    show (match tr.base with
      | .local_ dest _ _ => AbstractLog.nextNodeLocal
                             (interpretPrivateCall pcall0 codec) crypto
          codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
      | .global _ => default) = _
    rw [htb]
  have hM : ∀ key, Dafny.IMap.Mem st.nodes[dest]!.get! key :=
      fun key => h1.2.1 dest key hd
  have hM1 : ∀ key, Dafny.IMap.Mem node1 key := fun key => (SK key).2.2.1
  have hV : ∀ key, (node1 key).get! =
      slotNodeNext pcall0 cparams crypto codec st tr qy dest
      (st.nodes[dest]!.get! key).get! key (h1.1 key) :=
        fun key => (SK key).2.2.2
  rw [hR]
  unfold AbstractLog.nextNodeLocal
  rw [hab]
  simp only []
  have hcs' := hg0
  have hEW : atr.abs.entered = enteredOf node1 := Hen
  have hKE : atr.abs.kentered = enteredOf node1 := Hke
  rw [hEW, hKE]
  ext ⟨key, e⟩
  have DE :=
      dest_slot_entered pcall0 cparams crypto codec st tr atr qy key h1 QM h3
      rfl rfl hcs'
  rw [htb] at DE
  obtain ⟨hk, hm, DE1, DE2, DE3⟩ := DE
  rw [← hV key] at DE1 DE2 DE3
  have DN := dest_slotNode pcall0 cparams crypto codec st tr atr qy key
      h1 QM h3 rfl rfl
  rw [htb] at DN
  obtain ⟨-, -, -, D2, -⟩ := DN
  simp only [enteredOf, interpretNodeAt, Set.mem_union, Set.mem_ofPred_eq,
    hM1 key, hM key, true_and]
  have hadm : ∀ e', e' ∈ (node1 key).get!.entered →
      e' ∉ (st.nodes[dest]!.get! key).get!.entered →
      (key ∈ AbstractLog.proposed (interpretPrivateCall pcall0 codec) atr ∧
          e' = ctx.epoch) ∨
      ((match EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest ctx l) with
        | Runtime.Event.message msg sigs =>
          (interpretPrivateCall pcall0 codec).entered ctx.unseal_
            ctx.checkEpoch ctx.merge ast.extra.priv dest msg sigs
        | _ => none).isSome = true ∧
       ((match EnumeratedNetwork.transitionEvent crypto
           (EnumeratedNetwork.Transition.local_ dest ctx l) with
        | Runtime.Event.message msg sigs =>
          (interpretPrivateCall pcall0 codec).entered ctx.unseal_
            ctx.checkEpoch ctx.merge ast.extra.priv dest msg sigs
        | _ => none).get!.1,
        (match EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx l) with
        | Runtime.Event.message msg sigs =>
          (interpretPrivateCall pcall0 codec).entered ctx.unseal_
            ctx.checkEpoch ctx.merge ast.extra.priv dest msg sigs
        | _ => none).get!.2.1) = (key, e')) := by
    intro e' h hin
    have EA := DE3 e' ⟨h, hin⟩
    unfold EntryAdmitted at EA
    rw [htb] at EA
    simp only [] at EA
    rcases EA with EA | EA
    · exact Or.inl EA
    · right
      revert EA
      generalize EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) = ev
      cases ev <;> simp only [false_implies, Prod.mk.injEq]
      exact id
  by_cases hR : AbstractSlotMultiview.Retiring st.time
      (slotTr pcall0 cparams crypto codec st tr qy key)
  · have hRl := D2.1 hR
    obtain ⟨hsub, hall0⟩ := DE2 hR
    constructor
    · intro h
      refine ⟨Or.inl (hsub h), Or.inr ⟨?_, h⟩⟩
      cases l with
      | timeout t =>
        have := hall0 trivial
        rw [this] at h
        exact absurd h (Set.notMem_empty _)
      | _ => rfl
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact absurd hRl h
      · exact h
  · have hnR : key ∉ AbstractLog.retired (interpretPrivateCall pcall0 codec)
        ast.time atr := fun h => hR (D2.2 h)
    simp only [hnR, not_false_eq_true, true_or, and_true]
    constructor
    · intro h
      by_cases hin : e ∈ (st.nodes[dest]!.get! key).get!.entered
      · exact Or.inl hin
      · exact Or.inr ⟨h, hadm e h hin⟩
    · rintro (h | ⟨h, -⟩)
      · exact DE1 hR h
      · exact h

theorem destRetired_field {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hg0 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy }) :
    retiredOf (destAfter pcall0 cparams crypto codec st tr qy) =
      (destRule pcall0 cparams crypto codec st tr qy).retired := by
  have hh0 := h3
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  have DK := destAfter_key pcall0 cparams crypto codec st tr qy h1 h3
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := hh0; simp only [HonestDest, htb] at this; exact this
  have hl0 :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [htb]; trivial
  revert DK
  dsimp only
  rw [htb]
  intro DK
  obtain ⟨hlen, hs', hn1, SK, Hkd, Hka, Hke, Hret, Hfl, Hen, Hst⟩ := DK
  generalize hN1 : destAfter pcall0 cparams crypto codec st tr qy = node1 at *
  set ast :=
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st
    with hast_def
  set atr : AbstractLog.Transition (Private P) Nonce :=
    { base := tr.base, abs := interpretTransition pcall0 cparams crypto
        codec st tr qy }
    with hatr_def
  have hab : atr.base = .local_ dest ctx l := htb
  have hR : destRule pcall0 cparams crypto codec st tr qy =
      AbstractLog.nextNodeLocal (interpretPrivateCall pcall0 codec)
        crypto codec ast atr (interpretNodeAt st.nodes[dest]!.get!) := by
    show (match tr.base with
      | .local_ dest _ _ => AbstractLog.nextNodeLocal
                             (interpretPrivateCall pcall0 codec) crypto
          codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
      | .global _ => default) = _
    rw [htb]
  have hM : ∀ key, Dafny.IMap.Mem st.nodes[dest]!.get! key :=
      fun key => h1.2.1 dest key hd
  have hM1 : ∀ key, Dafny.IMap.Mem node1 key := fun key => (SK key).2.2.1
  have hV : ∀ key, (node1 key).get! =
      slotNodeNext pcall0 cparams crypto codec st tr qy dest
      (st.nodes[dest]!.get! key).get! key (h1.1 key) :=
        fun key => (SK key).2.2.2
  rw [hR]
  unfold AbstractLog.nextNodeLocal
  rw [hab]
  simp only []
  have hcs' := hg0
  ext key
  have DN := dest_slotNode pcall0 cparams crypto codec st tr atr qy key
      h1 QM h3 rfl rfl
  rw [htb] at DN
  obtain ⟨hk, hm, -, D2, -, -, -, -, -, -, -, -, D11, D12, D13⟩ := DN
  rw [← hV key] at D11 D12 D13
  simp only [retiredOf, interpretNodeAt, Set.mem_union, Set.mem_ofPred_eq,
    hM1 key, hM key, true_and]
  have hg : AbstractLog.ContextStep
      (interpretPrivateCall pcall0 codec) ast atr := hcs'
  have hAR : key ∈ atr.abs.retired ↔ (node1 key).get!.retired = true := by
    have : atr.abs.retired = retiredOf node1 := Hret
    rw [this]; simp only [retiredOf, Set.mem_ofPred_eq, hM1 key, true_and]
  rw [hAR]
  constructor
  · intro h
    by_cases hr : (st.nodes[dest]!.get! key).get!.retired = true
    · exact Or.inl hr
    · right
      by_cases hR : AbstractSlotMultiview.Retiring st.time
          (slotTr pcall0 cparams crypto codec st tr qy key)
      · exact ⟨D2.1 hR, Or.inr h⟩
      · exact absurd (by rw [← D12 ⟨hg, hR⟩]; exact h) hr
  · rintro (h | ⟨hR, h | h⟩)
    · exact D11 ⟨hg, h⟩
    · obtain ⟨ha, f, hf, hfk⟩ := h
      apply D13 ⟨hg, D2.2 hR, ?_, ?_⟩
      · cases l <;> simp_all
      · obtain ⟨n0, q, ⟨-, hq⟩, rfl⟩ := hf
        simp only at hfk
        subst hfk
        intro he; rw [he] at hq; exact hq
    · exact h

theorem transition_node_dest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (hg0 : AbstractLog.ContextStep (interpretPrivateCall pcall0 codec)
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
    match tr.base with
    | .local_ dest _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      interpretNodeAt st'.nodes[dest]!.get! =
        AbstractLog.nextNode ((interpretPrivateCall pcall0) codec) crypto
          codec ast atr dest (interpretNodeAt st.nodes[dest]!.get!)
    | .global _ => True := by
  intro st' ast atr
  have DK := destAfter_key pcall0 cparams crypto codec st tr qy h1 h3
  have DA := dest_active pcall0 cparams crypto codec st tr qy h1 h2 h3 hg0
  have DD := dest_done pcall0 cparams crypto codec st tr qy h1 h2 h3 hg0
  have DF := destFlags pcall0 cparams crypto codec st tr qy h1 h2 h3 hg0
  have DE := destEntered pcall0 cparams crypto codec st tr qy h1 h2 h3 hg0
  have DR := destRetired_field pcall0 cparams crypto codec st tr qy h1 h2 h3 hg0
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; unfold HonestDest; cases tr.base <;> simp
  have hR : destRule pcall0 cparams crypto codec st tr qy =
      AbstractLog.nextNode ((interpretPrivateCall pcall0) codec) crypto
        codec ast atr dest (interpretNodeAt st.nodes[dest]!.get!) := by
    show (match tr.base with
      | .local_ dest _ _ => AbstractLog.nextNodeLocal
                             (interpretPrivateCall pcall0 codec) crypto
          codec ast atr (interpretNodeAt st.nodes[dest]!.get!)
      | .global _ => default) = _
    have hab : atr.base = .local_ dest ctx l := htb
    unfold AbstractLog.nextNode
    rw [htb]
    simp
  revert DK
  dsimp only
  rw [htb]
  intro DK
  obtain ⟨hlen, hs', hn1, -⟩ := DK
  refine ⟨hlen, hs', ?_⟩
  rw [hn1, ← hR]
  unfold interpretNodeAt
  rw [DA, DD, DF, DE, DR]

theorem transition_node_other {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      (match tr.base with | .local_ dest _ _ => id ≠ dest | .global _ => False))
    (hcs : HonestDest st tr → AbstractLog.ContextStep
      (interpretPrivateCall pcall0 codec)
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
    st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    interpretNodeAt st'.nodes[id]!.get! =
      AbstractLog.nextNode ((interpretPrivateCall pcall0) codec) crypto
        codec ast atr id (interpretNodeAt st.nodes[id]!.get!) := by
  intro st' ast atr
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  obtain ⟨hid, hs, hne⟩ := h4
  have NS := step_nodes_shape pcall0 cparams crypto codec st tr qy
  have hlen : st'.nodes.length = st.nodes.length := NS.2.1
  have hs' : st'.nodes[id]!.isSome = true := by rw [NS.2.2.1 id hid]; exact hs
  refine ⟨hlen, hs', ?_⟩
  obtain ⟨dest, ctx, l, htb⟩ : ∃ d c l, tr.base = .local_ d c l := by
    revert h3; cases tr.base <;> simp
  have hab : atr.base = .local_ dest ctx l := htb
  have hne' : id ≠ dest := by rw [htb] at hne; exact hne
  have hM : ∀ key, Dafny.IMap.Mem st.nodes[id]!.get! key :=
      fun key => h1.2.1 id key ⟨hid, hs⟩
  have SK : ∀ key, Dafny.IMap.Mem st'.nodes[id]!.get! key ∧
      (st'.nodes[id]!.get! key).get! =
        slotNodeNext pcall0 cparams crypto codec st tr qy id
        (st.nodes[id]!.get! key).get! key (h1.1 key) := by
    intro key
    obtain ⟨-, -, hmem, hval⟩ :=
      stepNode_key pcall0 cparams crypto codec st tr qy id key h3 ⟨hid, hs⟩
    exact ⟨hmem.2 ⟨h1.1 key, hM key⟩, hval ⟨h1.1 key, hM key⟩⟩
  have OS : ∀ key,
      let n := (st.nodes[id]!.get! key).get!
      let n' := (st'.nodes[id]!.get! key).get!
      n'.vproof = n.vproof ∧ n'.flags = n.flags ∧ n'.entered = n.entered ∧
      n'.retired = n.retired ∧
      ((HonestDest st tr → AbstractLog.ContextStep
          (interpretPrivateCall pcall0 codec) ast atr) → n' = n) := by
    intro key
    obtain ⟨hk, hm, H⟩ :=
      other_slotNode pcall0 cparams crypto codec st tr atr qy id
      key h1 QM h3 rfl rfl ⟨hid, hs, hne⟩
    rw [(SK key).2]
    exact H
  have hA : activeOf st'.nodes[id]!.get! = activeOf st.nodes[id]!.get! := by
    ext key
    simp only [activeOf, Set.mem_ofPred_eq, (SK key).1, hM key,
        true_and, (OS key).1]
  have hFl : flagsOf st'.nodes[id]!.get! = flagsOf st.nodes[id]!.get! := by
    ext q
    simp only [flagsOf, Set.mem_ofPred_eq, (SK _).1, hM _, true_and]
    constructor
    · rintro ⟨n0, p, hp, rfl⟩; exact
          ⟨n0, p, by rw [← (OS n0).2.1]; exact hp, rfl⟩
    · rintro ⟨n0, p, hp, rfl⟩; exact ⟨n0, p, by rw [(OS n0).2.1]; exact hp, rfl⟩
  have hE : enteredOf st'.nodes[id]!.get! = enteredOf st.nodes[id]!.get! := by
    ext k
    simp only [enteredOf, Set.mem_ofPred_eq, (SK _).1, hM _,
        true_and, (OS _).2.2.1]
  have hR : retiredOf st'.nodes[id]!.get! = retiredOf st.nodes[id]!.get! := by
    ext k
    simp only [retiredOf, Set.mem_ofPred_eq, (SK _).1, hM _, true_and,
        (OS _).2.2.2.1]
  unfold AbstractLog.nextNode
  rw [hab]
  simp only [hne', ↓reduceIte]
  have hD : doneOf st'.nodes[id]!.get! = doneOf st.nodes[id]!.get! := by
    ext key
    simp only [doneOf, Set.mem_ofPred_eq, (SK key).1, hM key, true_and,
        (OS key).2.2.2.2 hcs]
  simp only [interpretNodeAt, hA, hFl, hE, hR, hD]

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex LogImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0 LogImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
          (AbstractLog.nextBase (interpretPrivateCall pcall0 codec) crypto
          codec) (vx.node' crypto codec pcall0)
      (AbstractLog.nextNode (interpretPrivateCall pcall0 codec) crypto codec)
      vx.Tickp (vx.Qyp crypto codec pcall0)
      (AbstractLog.HonestContextStep (interpretPrivateCall pcall0 codec))
      st tr qy id := by
  intro spec cparams vx ⟨hI, hQ, hid, hs, hcs⟩
  have hI' : InvarAt st := hI
  have hQ' : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy := hQ
  have hn : st.nodes[id]!.get hs = st.nodes[id]!.get! := by
    rw [Option.get_eq_get!]
  simp only [hn]
  have NO := nodeOf_next_h pcall0 cparams crypto codec st tr qy id
  have TD := transition_node_dest pcall0 cparams crypto codec st tr qy hI' hQ'
  have TO :=
      transition_node_other pcall0 cparams crypto codec st tr qy id hI' hQ'
  have hcs' := honestContextStep_t pcall0 codec st tr _ rfl hcs
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
  have NO' := NO trivial ⟨hid, hs⟩
  show interpretNode codec _ id ((vx.node' crypto codec pcall0) st
    (simRtr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) id
      st.nodes[id]!.get!) = _
  have hnode : (vx.node' crypto codec pcall0) st
      (simRtr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) id
        st.nodes[id]!.get! =
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).nodes[id]!.get! := by
    rw [NO'.2]; rfl
  rw [hnode]
  simp only [interpretNode]
  by_cases hdi : id = dest
  · subst hdi
    exact (TD ⟨hid, hs⟩ (hcs' ⟨hid, hs⟩)).2.2
  · exact (TO trivial ⟨hid, hs, hdi⟩ hcs').2.2

end LogRestriction
