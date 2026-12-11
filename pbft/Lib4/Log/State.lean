import Lib4.Log.Side

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace LogRestriction

theorem computeParams_identity (aparams : List (Option LogAPI.Parameters))
    (key : Nat) : JoinNetwork.computeParams
      (ProofBuilder.mapParams Function_.identity aparams)
      LogImplementation.pp key = aparams := by
  rw [mapParams_identity, computeParams_pp]

theorem initAt_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option LogAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit LogImplementation.pp
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ hk : Dafny.IMap.Mem st.extra key, ProofBuilder.KeyInNodes st.nodes key ∧
      AbstractSlotMultiview.Init (slotSt st key hk) := by
  obtain ⟨hk, hn, hi⟩ := h1 key
  refine ⟨hk, hn, ?_⟩
  rw [computeParams_identity] at hi
  exact hi.2

theorem initAt_pin {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option LogAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit LogImplementation.pp
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ hk : Dafny.IMap.Mem st.extra key, ProofBuilder.Params.PublicAt
        SlotMultiviewAPI.Parameters.toPublicParameters
        (slotSt st key hk).extra.params aparams := by
  obtain ⟨hk, -, hi⟩ := h1 key
  refine ⟨hk, ?_⟩
  rw [computeParams_identity] at hi
  exact hi.1

theorem opt_get_bang {α : Type} [Inhabited α] (l : List (Option α)) (i : Nat)
    (h : i < l.length)
    (hs : (l[i]'h).isSome = true) : l[i]!.get! = (l[i]'h).get hs := by
  rw [Option.get_eq_get!, getElem!_pos l i h]

theorem nodesOverNat_get {N : Type} [Inhabited N]
    (nodes : List (Option (Nat → Option N)))
    (key id : Nat) (h : id < nodes.length) :
    (ProofBuilder.nodesOverNat nodes key)[id]! =
      if nodes[id]!.isSome = true ∧ Dafny.IMap.Mem nodes[id]!.get! key then
        some (nodes[id]!.get! key).get!
      else
        none := by
  rw [getElem!_pos _ _ (by simpa [ProofBuilder.nodesOverNat] using h)]
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen,
      getElem!_pos nodes id h]
  cases hn : nodes[id] with
  | none => simp
  | some m =>
    by_cases hm : Dafny.IMap.Mem m key
    · simp [hm, Dafny.IMap.get]; exact Option.get_eq_get! _
    · simp [hm]

theorem initNode_at_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option LogAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit LogImplementation.pp
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    Dafny.IMap.Mem st.nodes[id]!.get! key ∧
    (st.nodes[id]!.get! key).get! = AbstractSlotMultiview.initNode := by
  obtain ⟨hk, hn, hi⟩ := initAt_key pcall0 aparams crypto codec st key h1
  obtain ⟨hlen, hs⟩ := h2
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := by
    have hs' : (st.nodes[id]'hlen).isSome =
        true := by rw [← getElem!_pos st.nodes id hlen]; exact hs
    rw [opt_get_bang st.nodes id hlen hs']; exact hn id hlen hs'
  refine ⟨hm, ?_⟩
  have hl : id < (slotSt st key hk).nodes.length := by
    simp [slotSt, ProofBuilder.nodesOverNat, hlen]
  have hg := nodesOverNat_get st.nodes key id hlen
  simp only [hs, hm, and_self, ↓reduceIte] at hg
  have := (AbstractSlotMultiview.initNodes_iff _).1 hi.1 id
      ⟨hl, by simp [slotSt, hg]⟩
  simpa [slotSt, hg] using this

theorem seqHonest_nodesOverNat_get {N : Type} [Inhabited N]
    (nodes : List (Option (Nat → Option N))) (key i : Nat)
    (h : i < nodes.length) : (AbstractSlotMultiview.seqHonest
      (ProofBuilder.nodesOverNat nodes key))[i]! =
      (nodes[i]!.isSome && decide (Dafny.IMap.Mem nodes[i]!.get! key)) := by
  have hl : i < (ProofBuilder.nodesOverNat nodes key).length := by
    simpa [ProofBuilder.nodesOverNat] using h
  rw [getElem!_pos
    (AbstractSlotMultiview.seqHonest (ProofBuilder.nodesOverNat nodes key)) i
    (by simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hl)]
  simp only [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map]
  rw [← getElem!_pos (ProofBuilder.nodesOverNat nodes key) i hl,
      nodesOverNat_get nodes key i h]
  by_cases hc : nodes[i]!.isSome = true ∧ Dafny.IMap.Mem nodes[i]!.get! key
  · simp only [hc.1, hc.2, and_self, ↓reduceIte, Option.isSome_some,
        decide_true, Bool.and_self]
  · simp only [hc, ↓reduceIte]
    simp only [Option.isSome_none, Bool.false_eq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
    by_cases hs : nodes[i]!.isSome = true
    · exact Or.inr (fun hm => hc ⟨hs, hm⟩)
    · exact Or.inl (by simpa using hs)

theorem init_params_agree {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option LogAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams)
    (h1 : ProofBuilder.TreeOverNatInit LogImplementation.pp
        (AbstractSlotMultiview.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    SlotParamsAgree st.extra := by
  obtain ⟨hk0, hn0, hi0⟩ := initAt_key pcall0 aparams crypto codec st 0 h1
  refine ⟨hk0, ?_⟩
  have hpos : Partition.count
      (AbstractSlotMultiview.seqHonest (slotSt st 0 hk0).nodes) > 0 := hi0.2.1
  obtain ⟨i, hi, hti⟩ := (Partition.count1 _).1 hpos
  have hil : i < st.nodes.length := by
    simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes, slotSt,
        ProofBuilder.nodesOverNat] using hi
  have hti' : (AbstractSlotMultiview.seqHonest
      (ProofBuilder.nodesOverNat st.nodes 0))[i]! = true := by
    rw [getElem!_pos
        (AbstractSlotMultiview.seqHonest (ProofBuilder.nodesOverNat st.nodes 0))
        i hi]
    exact hti
  rw [seqHonest_nodesOverNat_get st.nodes 0 i hil] at hti'
  have hsi : st.nodes[i]!.isSome = true := by
    simp only [Bool.and_eq_true] at hti'; exact hti'.1
  obtain ⟨a, ha⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).1
    (honestNode_iff_guard.2 ⟨hil, hsi⟩)
  obtain ⟨hk0', hpin0⟩ := initAt_pin pcall0 aparams crypto codec st 0 h1
  intro num
  cases he : st.extra num with
  | none => trivial
  | some e =>
    obtain ⟨hk, hpin⟩ := initAt_pin pcall0 aparams crypto codec st num h1
    have hge : Dafny.IMap.get st.extra num hk = e := by
      simp [Dafny.IMap.get, he]
    have e1 := hpin i a ha
    have e0 := hpin0 i a ha
    simp only [slotSt, hge] at e1
    simp only [slotSt] at e0
    show e.params = (Dafny.IMap.get st.extra 0 hk0).params
    exact e1.symm.trans e0

theorem ast_nodes_get {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (i : Nat) (h : i < st.nodes.length) :
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes[i]! =
      if st.nodes[i]!.isSome =
        true then some (interpretNodeAt st.nodes[i]!.get!) else none := by
  show (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! = _
  rw [getElem!_pos (ProofBuilder.semiInterpretNodes interpretNode codec st) i
    (by simpa [ProofBuilder.semiInterpretNodes] using h)]
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, getElem!_pos st.nodes i h]
  cases st.nodes[i] <;> rfl

theorem seqHonest_at_key {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (h1 : SlotsInNodes st.nodes) :
    AbstractSlotMultiview.seqHonest (ProofBuilder.nodesOverNat st.nodes key) =
      AbstractLog.seqHonest
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
            st).nodes := by
  apply List.ext_getElem
  · simp [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractLog.seqHonest, ProofBuilder.nodesOverNat,
      ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
  · intro i ha hb
    have hi : i < st.nodes.length := by
      simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes,
          ProofBuilder.nodesOverNat] using ha
    rw [← getElem!_pos _ i ha, ← getElem!_pos _ i hb, seqHonest_nodesOverNat_get
        st.nodes key i hi]
    rw [getElem!_pos
      (AbstractLog.seqHonest (ProofBuilder.semiInterpretStateExtra codec
      interpretExtra interpretNode st).nodes) i hb]
    simp only [AbstractLog.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
    have hl : i <
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes.length := by
      simpa
        [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
        using hi
    rw [← getElem!_pos _ i hl, ast_nodes_get codec st i hi]
    by_cases hs : st.nodes[i]!.isSome = true
    · have := h1 i key ⟨hi, hs⟩
      simp [hs, this]
    · simp [hs]

theorem tickOk_at_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (h1 : ProofBuilder.TreeOverNatQueryTickOk
      (AbstractSlotMultiview.spec (Private := P) (Message := M)
      (Nonce := Nonce)) st) :
    AbstractLog.TickOk
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) := by
  intro k hk
  change (deadlinesOf st.extra k).isSome = true at hk
  change st.time ≤ (deadlinesOf st.extra k).get!
  unfold deadlinesOf at hk ⊢
  by_cases hd : (deadlineAt st.extra k).isSome = true
  · simp only [hd, ↓reduceIte, Option.get!_some]
    unfold deadlineAt at hd ⊢
    cases he : st.extra k.1 with
    | none => simp [he] at hd
    | some e =>
      simp only [he] at hd ⊢
      by_cases hc : (e.deadlines k.2).isSome = true ∧ (e.sent k.2).isSome = true
      · simp only [hc, and_self, ↓reduceIte, Option.get!_some]
        have hm : Dafny.IMap.Mem st.extra k.1 := by simp [Dafny.IMap.Mem, he]
        have ht := h1 k.1 hm
        change AbstractSlotMultiview.TickOk (slotSt st k.1 hm) at ht
        have hx :
            (slotSt st k.1 hm).extra = e := by simp [slotSt, Dafny.IMap.get, he]
        unfold AbstractSlotMultiview.TickOk at ht
        rw [hx] at ht
        exact ht k.2 hc.1
      · simp [hc] at hd
  · simp [hd] at hk

theorem state_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) (st : State P) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    ProofBuilder.TransparentSemiReducedConditionsStateAt
      crypto codec interpretExtra interpretNode (Invar pcall0)
      (ProofBuilder.InitAt cparams
        (ProofBuilder.TreeOverNatInit LogImplementation.pp spec pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractLog.sig
          (Codec.Bytes (Message M) → AbstractLog.PrivateCall (Private P))
          (Private P) (Message M)) aparams
        AbstractLog.Init)
      (ProofBuilder.TreeOverNatQueryTickOk spec)
      AbstractLog.TickOk
      st := by
  intro spec cparams
  refine ⟨fun hi => ?_, fun ⟨_, htick⟩ => tickOk_at_aux pcall0 cparams crypto
      codec st htick⟩
  have hpat : ProofBuilder.honestNodes st.nodes =
      ProofBuilder.honestNodes aparams :=
    hi.1.trans (ProofBuilder.honestNodes_mapParams _ _)
  have hinit := hi.2.2
  have hagree := init_params_agree pcall0 aparams crypto codec st hpat hinit
  have hinS : SlotsInState st.extra :=
      fun num => (initAt_key pcall0 aparams crypto codec st num hinit).1
  have hinN : SlotsInNodes st.nodes := fun id num h =>
    (initNode_at_key pcall0 aparams crypto codec st id num hinit h).1
  have hE : ∀ num e, st.extra num = some e →
      e.decided.isNone = true ∧ e.pfs = ∅ ∧
      e.sent = (fun _ => none) ∧ e.unstable = ∅ ∧
      e.deadlines = (fun _ => none) ∧ e.props = ∅ := by
    intro num e he
    obtain ⟨hk, _, hi⟩ := initAt_key pcall0 aparams crypto codec st num hinit
    have hx :
        (slotSt st num hk).extra = e := by simp [slotSt, Dafny.IMap.get, he]
    obtain ⟨_, _, h4, h6, h11, h12, h13, h14⟩ := hi
    rw [hx] at h4 h6 h11 h12 h13 h14
    exact ⟨h4, h6, h11, h12, h13, h14⟩
  refine ⟨⟨hinS, hinN, hagree⟩, ?_, ?_⟩
  ·
    obtain ⟨hk0, -, -⟩ := initAt_key pcall0 aparams crypto codec st 0 hinit
    obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 hk0
    obtain ⟨hk0', hpin0⟩ := initAt_pin pcall0 aparams crypto codec st 0 hinit
    have hx :
        (slotSt st 0 hk0').extra = e0 := by simp [slotSt, Dafny.IMap.get, he0]
    rw [hx] at hpin0
    show ProofBuilder.Params.PublicAt
      SlotMultiviewAPI.Parameters.toPublicParameters
      (interpretParams st.extra) aparams
    simpa only [interpretParams, he0] using hpin0
  obtain ⟨hk0, -, hi0⟩ := initAt_key pcall0 aparams crypto codec st 0 hinit
  have hsh := seqHonest_at_key codec st 0 hinN
  have hlen :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes.length = st.nodes.length := by
    simp [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [AbstractLog.initNodes_iff]
    intro id ⟨hl, hs⟩
    rw [hlen] at hl
    rw [ast_nodes_get codec st id hl] at hs ⊢
    have hs' : st.nodes[id]!.isSome = true := by
      by_contra hc; simp only [hc, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_none] at hs
    simp only [hs', ↓reduceIte, Option.get!_some]
    have hn : ∀ num, Dafny.IMap.Mem st.nodes[id]!.get! num ∧
        (st.nodes[id]!.get! num).get! = AbstractSlotMultiview.initNode :=
          fun num =>
      initNode_at_key pcall0 aparams crypto codec st id num hinit ⟨hl, hs'⟩
    simp only [interpretNodeAt, AbstractLog.Node.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext x <;>
      simp [doneOf, activeOf, flagsOf, enteredOf, retiredOf, (hn _).2,
        AbstractSlotMultiview.initNode]
  ·
    rw [← hsh]
    exact hi0.2.1
  · funext num
    show logOf st.extra num = none
    unfold logOf
    cases he : st.extra num with
    | none => rfl
    | some e =>
      have := (hE num e he).1
      simp only [Option.isNone_iff_eq_none] at this
      simp [this]
  · ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨num, p, hm, -⟩
    cases he : st.extra num with
    | none => simp [he] at hm
    | some e => simp [he, (hE num e he).2.1] at hm
  · funext k
    show sentOf st.extra k = none
    unfold sentOf
    cases he : st.extra k.1 with
    | none => rfl
    | some e => simp [(hE k.1 e he).2.2.1]
  · ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hm
    change
        (match st.extra k.1 with | some e => k.2 ∈ e.unstable | none => False)
        at hm
    cases he : st.extra k.1 with
    | none => simp [he] at hm
    | some e => simp [he, (hE k.1 e he).2.2.2.1] at hm
  · funext k
    show deadlinesOf st.extra k = none
    unfold deadlinesOf deadlineAt
    cases he : st.extra k.1 with
    | none => rfl
    | some e => simp [(hE k.1 e he).2.2.2.2.1]
  · ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨num, p, hm, -⟩
    cases he : st.extra num with
    | none => simp [he] at hm
    | some e => simp [he, (hE num e he).2.2.2.2.2] at hm

theorem tickOk_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (h1 : ProofBuilder.TreeOverNatQueryTickOk
      (AbstractSlotMultiview.spec (Private := P) (Message := M)
      (Nonce := Nonce)) st) :
    AbstractLog.TickOk
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) :=
  tickOk_at_aux pcall0 cparams crypto codec st h1

end LogRestriction
