import Lib4.SlotMultiview.Side
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID Event)
open ProtocolDefinitions (ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem computeParams_at (aparams : List (Option SlotMultiviewAPI.Parameters))
    (key : Nat) :
    let cp := JoinNetwork.computeParams
      (ProofBuilder.mapParams Function_.identity aparams)
      SlotMultiviewImplementation.pp key
    cp.length = aparams.length ∧
    ∀ i : Nat, i < aparams.length →
      cp[i]! = (if aparams[i]!.isSome = true then
        some (SlotMultiviewImplementation.pp key aparams[i]!.get!) else
          none) := by
  intro cp
  refine ⟨by simp [cp, JoinNetwork.computeParams, ProofBuilder.mapParams],
              fun i hi => ?_⟩
  have hl : i < cp.length := by
    simp [cp, JoinNetwork.computeParams, ProofBuilder.mapParams, hi]
  rw [getElem!_pos cp i hl, getElem!_pos aparams i hi]
  simp only [cp, JoinNetwork.computeParams, ProofBuilder.mapParams,
      Dafny.Seq.getElem_gen]
  rcases h : aparams[i] with _ | p <;> simp [h, Function_.identity, id_eq]

theorem some_of_honest {N : Type} (nodes : List (Option N)) (id : Nat)
    (h : id < nodes.length ∧ nodes[id]!.isSome = true) :
    ∃ m, nodes[id]! = some m ∧ nodes[id]'h.1 = some m := by
  have hb := getElem!_pos nodes id h.1
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h.2
  exact ⟨m, hm, hb ▸ hm⟩

theorem nodesOverNat_bang {N : Type} (nodes : List (Option (Nat → Option N)))
    (k i : Nat) : (ProofBuilder.nodesOverNat nodes k)[i]! =
      (match nodes[i]! with
       | some m => if h :
           Dafny.IMap.Mem m k then some (Dafny.IMap.get m k h) else none
       | none => none) := by
  by_cases hi : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
        getElem!_pos nodes i hi]
    simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    rcases nodes[i] with _ | m
    · rfl
    · by_cases hk : Dafny.IMap.Mem m k <;> simp [hk]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
        getElem!_neg nodes i hi]
    rfl

theorem nodesOverNat_some {N : Type} (nodes : List (Option (Nat → Option N)))
    (k i : Nat)
    (m : Nat → Option N) (hm : nodes[i]! = some m) (hk : Dafny.IMap.Mem m k) :
    (ProofBuilder.nodesOverNat nodes k)[i]! = some (Dafny.IMap.get m k hk) := by
  rw [nodesOverNat_bang, hm]; simp [hk]

theorem initAt_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ h : Dafny.IMap.Mem st.extra key, ProofBuilder.KeyInNodes st.nodes key ∧
      AbstractEphemeralBroadcast.Init (Private := P) (epochSt st key h) := by
  obtain ⟨h, hk, hi⟩ := h1 key
  exact ⟨h, hk, hi.2⟩

theorem initAt_pin {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ h : Dafny.IMap.Mem st.extra key, ProofBuilder.Params.PublicAt
        (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters)
        (epochSt st key h).extra.params
        (JoinNetwork.computeParams
          (ProofBuilder.mapParams Function_.identity aparams)
          SlotMultiviewImplementation.pp key) := by
  obtain ⟨h, -, hi⟩ := h1 key
  exact ⟨h, hi.1⟩

theorem initNode_at_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st)
    (h2 : HonestAt st id) :
    ∃ hn : Dafny.IMap.Mem st.nodes[id]!.get! key,
      ((Dafny.IMap.get st.nodes[id]!.get! key hn).vproof.isNone = true ∧
        (Dafny.IMap.get st.nodes[id]!.get! key hn).pcert.isNone = true) ∧
      ((Dafny.IMap.get st.nodes[id]!.get! key hn).ccert.isNone = true ∧
        (Dafny.IMap.get st.nodes[id]!.get! key hn).precv.isNone = true) ∧
      ((Dafny.IMap.get st.nodes[id]!.get! key hn).cvote.isNone = true ∧
        (Dafny.IMap.get st.nodes[id]!.get! key hn).retired = false) := by
  obtain ⟨h, hk, hi⟩ :=
      initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st key h1
  obtain ⟨m, hm, hm'⟩ := some_of_honest st.nodes id h2
  have hmk : Dafny.IMap.Mem m key := by
    have := hk id h2.1 (by rw [hm']; rfl); simpa [hm'] using this
  have hen := nodesOverNat_some st.nodes key id m hm hmk
  have hin := ((AbstractEphemeralBroadcast.initNodes_iff _).1 hi.1) id
    ⟨by simpa [epochSt, ProofBuilder.nodesOverNat] using h2.1,
    by simp only [epochSt]; rw [hen]; rfl⟩
  simp only [epochSt] at hin; rw [hen] at hin
  simp only [hm, Option.get!_some]
  exact ⟨hmk, ⟨hin.1, hin.2.1⟩, ⟨hin.2.2.1, hin.2.2.2.1⟩, hin.2.2.2.2.1,
    by simpa using hin.2.2.2.2.2⟩

theorem nodesOverNat_is_some {N : Type} (nodes : List (Option (Nat → Option N)))
    (k i : Nat) (h : (ProofBuilder.nodesOverNat nodes k)[i]!.isSome = true) :
    ∃ m, nodes[i]! = some m ∧ ∃ hk : Dafny.IMap.Mem m k,
      (ProofBuilder.nodesOverNat nodes k)[i]! =
        some (Dafny.IMap.get m k hk) := by
  rw [nodesOverNat_bang] at h ⊢
  rcases hm : nodes[i]! with _ | m
  · simp [hm] at h
  · simp only [hm] at h ⊢
    by_cases hk : Dafny.IMap.Mem m k
    · exact ⟨m, rfl, hk, by simp [hk]⟩
    · simp [hk] at h

theorem csend_flag_at {P : Type} (priv : Private P) (e : Nat)
    (h1 : (csend priv e).isSome = true) :
    ∃ (id : NodeID) (m : Node), id < priv.nodes.length ∧
      priv.nodes[id]! = some m ∧
      ∃ hk : Dafny.IMap.Mem m e,
        (Dafny.IMap.get m e hk).cvote = csend priv e := by
  unfold csend at h1 ⊢
  rw [AbstractEphemeralBroadcast.computeCommitSend_eq] at h1 ⊢
  dsimp only at h1 ⊢
  have hns : nodesAt priv e = ProofBuilder.nodesOverNat priv.nodes e := rfl
  generalize SeqUtil.find (SpecLibrary.honestMajorities
    (Partition.count (AbstractEphemeralBroadcast.seqHonest (nodesAt priv e)))
    (AbstractEphemeralBroadcast.nodesCommitSends (nodesAt priv e))) = id at h1 ⊢
  rw [hns] at h1 ⊢
  split_ifs at h1 ⊢ with h
  · obtain ⟨hl, hs⟩ := h
    obtain ⟨m, hm, hk, he⟩ := nodesOverNat_is_some _ _ _ hs
    have hl' :
        id < priv.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hl
    refine ⟨id, m, hl', hm, hk, ?_⟩
    rw [he]; rfl
  · simp at h1

theorem csend_none_without_flags {P : Type} (priv : Private P) (e : Nat)
    (h1 : ∀ id : NodeID, id < priv.nodes.length ∧
      priv.nodes[id]!.isSome = true →
      ∀ h : Dafny.IMap.Mem priv.nodes[id]!.get! e,
        (Dafny.IMap.get priv.nodes[id]!.get! e h).cvote.isNone = true) :
    (SlotMultiviewRestriction.csend priv e).isNone = true := by
  rcases hc : SlotMultiviewRestriction.csend priv e with _ | v
  · rfl
  · obtain ⟨id, m, hl, hm, hk, hp⟩ := csend_flag_at priv e (by simp [hc])
    have := h1 id ⟨hl, by rw [hm]; rfl⟩
    simp only [hm, Option.get!_some] at this
    have := this hk
    simp_all

theorem init_honestParams {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st)
    (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams)
    (key i : Nat) (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true)
    (hk : Dafny.IMap.Mem st.extra key) :
    i < aparams.length ∧ aparams[i]!.isSome = true ∧
    (Dafny.IMap.get st.extra key hk).params =
      { leader0 := aparams[i]!.get!.leader0, view := key } := by
  obtain ⟨h, hpin⟩ :=
      initAt_pin (Nonce := Nonce) pcall0 aparams crypto codec st key h1
  obtain ⟨a, ha⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).1
    (honestNode_iff_guard.2 ⟨hi, hs⟩)
  have hga : aparams[i]! = some a := honestNode_iff_getElem!.1 ha
  have hp := hpin i _
    ((ProofBuilder.Params.honestNode_computeParams_identity _ key aparams i _).2
        ⟨a, ha, rfl⟩)
  refine ⟨ha.lt, by rw [hga]; rfl, ?_⟩
  rw [hga, Option.get!_some]
  have hp' : (SlotMultiviewImplementation.pp key a).toPublicParameters =
      (Dafny.IMap.get st.extra key hk).params := hp
  rw [← hp']
  rfl

theorem init_honest_exists {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
  obtain ⟨h, -, hinit⟩ :=
      initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st 0 h1
  have hc : Partition.count
      (AbstractEphemeralBroadcast.seqHonest (epochSt st 0 h).nodes) > 0 :=
    hinit.2.1
  obtain ⟨i, hi, hh⟩ := (Partition.count1 _).1 hc
  simp only [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map] at hi hh
  have hil : i <
      st.nodes.length := by simpa [epochSt, ProofBuilder.nodesOverNat] using hi
  refine ⟨i, hil, ?_⟩
  have hs : (ProofBuilder.nodesOverNat st.nodes 0)[i]!.isSome = true := by
    rw [getElem!_pos _ i (by simpa [ProofBuilder.nodesOverNat] using hil)];
        exact hh
  obtain ⟨m, hm, -⟩ := nodesOverNat_is_some _ _ _ hs
  rw [hm]; rfl

theorem init_params {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st)
    (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams) :
    ParamsInv st.extra := by
  obtain ⟨i, hi, hs⟩ :=
      init_honest_exists (Nonce := Nonce) pcall0 aparams crypto codec st h1
  intro e he
  obtain ⟨h0, -, -⟩ :=
      initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st 0 h1
  refine ⟨h0, ?_⟩
  rw [(init_honestParams (Nonce := Nonce) pcall0 aparams crypto codec st h1 hpat
    e i hi hs he).2.2,
    (init_honestParams (Nonce := Nonce) pcall0 aparams crypto codec st h1 hpat 0
        i hi hs h0).2.2]

theorem init_extra_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st)
    (e : Nat) (h : Dafny.IMap.Mem st.extra e) :
    (Dafny.IMap.get st.extra e h).send = none ∧
      (Dafny.IMap.get st.extra e h).pstable = true ∧
      (Dafny.IMap.get st.extra e h).deadline = none := by
  obtain ⟨h', -, hinit⟩ :=
      initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st e h1
  obtain ⟨-, -, hs, hp, hd⟩ := hinit
  simp only [epochSt, Option.isNone_iff_eq_none] at hs hp hd
  exact ⟨hs, hp, hd⟩

theorem semi_nodes_bang {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      st.nodes[i]!.map interpretNodeAt := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_pos st.nodes i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    rcases st.nodes[i] with _ | m <;> rfl
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_neg st.nodes i hi]
    rfl

theorem semi_nodes_length {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by
  simp [ProofBuilder.semiInterpretNodes]

theorem seqHonest_eq {N N' : Type} (a : List (Option N)) (b : List (Option N'))
    (hl : a.length = b.length)
    (h : ∀ i, i < a.length → (a[i]!.isSome = b[i]!.isSome)) :
    AbstractSlotMultiview.seqHonest a =
      AbstractEphemeralBroadcast.seqHonest b := by
  apply List.ext_getElem (by simp [AbstractSlotMultiview.seqHonest,
                              EnumeratedNetwork.honestNodes,
    AbstractEphemeralBroadcast.seqHonest, hl])
  intro i h1 h2
  have hi : i < a.length := by
    simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes] using h1
  have := h i hi
  rw [getElem!_pos a i hi, getElem!_pos b i (by omega)] at this
  simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractEphemeralBroadcast.seqHonest] using this

private theorem init_csend_none {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∀ e, csend (interpretPrivate st) e = none := by
  have hnode := fun id (hid : HonestAt st id) e =>
    initNode_at_key (Nonce := Nonce) pcall0 aparams crypto codec st id e h1 hid
  intro e
  have := csend_none_without_flags (interpretPrivate st) e (fun id hid hm => by
    obtain ⟨_, _, _, hp, _⟩ := hnode id hid e
    exact hp)
  simpa using this

private theorem init_invar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st)
    (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams) :
    InvarAt st := by
  have hex : ∀ e, Dafny.IMap.Mem st.extra e := fun e =>
    (initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st e h1).1
  have hext := init_extra_at (Nonce := Nonce) pcall0 aparams crypto codec st h1
  have hnode := fun id (hid : HonestAt st id) e =>
    initNode_at_key (Nonce := Nonce) pcall0 aparams crypto codec st id e h1 hid
  exact ⟨hex, fun id e hid => (hnode id hid e).1,
    init_params (Nonce := Nonce) pcall0 aparams crypto codec st h1 hpat⟩

private theorem init_pi {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0
        (ProofBuilder.mapParams Function_.identity aparams) st) :
    PI st := by
  have hext := init_extra_at (Nonce := Nonce) pcall0 aparams crypto codec st h1
  have hnode := fun id (hid : HonestAt st id) e =>
    initNode_at_key (Nonce := Nonce) pcall0 aparams crypto codec st id e h1 hid
  have hcs := init_csend_none (Nonce := Nonce) pcall0 aparams crypto codec st h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id e hid he hn
    obtain ⟨_, ⟨_, hp'⟩, _, hc', _⟩ := hnode id hid e
    exact ⟨fun hp => by simp_all, fun hc => by simp_all⟩
  · intro id e hid hn hc
    obtain ⟨_, _, ⟨hc', _⟩, _⟩ := hnode id hid e
    simp_all
  · intro w w' ⟨hw, _⟩
    simp [hcs w] at hw
  · intro id e hid hn hc
    obtain ⟨_, _, ⟨hc', _⟩, _⟩ := hnode id hid e
    simp_all
  · intro id e hid hn hp
    obtain ⟨_, ⟨_, hp'⟩, _⟩ := hnode id hid e
    simp_all
  · intro e he hs
    have := (hext e he).1
    simp_all
  · intro id e hid hn _
    obtain ⟨_, -, -, hc', -⟩ := hnode id hid e
    simp only [Option.isNone_iff_eq_none] at hc'
    simp only [hc', Option.isSome_none, Bool.false_eq_true, false_implies]

theorem state_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) (st : State P) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    ProofBuilder.TransparentSemiReducedConditionsStateAt
      crypto codec interpretExtra interpretNode (Invar pcall0)
      (ProofBuilder.InitAt cparams
        (ProofBuilder.TreeOverNatInit SlotMultiviewImplementation.pp spec
            pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractSlotMultiview.sig
          (Codec.Bytes (Nat × M) →
              AbstractSlotMultiview.PrivateCall (Private P))
          (Private P) (Message M))
        aparams AbstractSlotMultiview.Init)
      (ProofBuilder.TreeOverNatQueryTickOk spec)
      AbstractSlotMultiview.TickOk
      st := by
  intro spec cparams
  refine ⟨fun hi' => ?_, fun ⟨_, h2⟩ => ?_⟩
  swap
  · intro e he
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
      interpretExtraAt, deadlinesOf] at he ⊢
    split at he
    next hm =>
      split at he
      next hd =>
        simp only [hm, hd, dite_true, ite_true, Option.get!_some]
        exact h2 e hm hd
      · simp at he
    · simp at he
  ·
    have h1 := hi'.2.2
    have hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams := by
      have := hi'.1
      rw [ProofBuilder.honestNodes_mapParams] at this
      exact this
    have hex : ∀ e, Dafny.IMap.Mem st.extra e := fun e =>
      (initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st e h1).1
    have hext :=
        init_extra_at (Nonce := Nonce) pcall0 aparams crypto codec st h1
    have hnode := fun id (hid : HonestAt st id) e =>
      initNode_at_key (Nonce := Nonce) pcall0 aparams crypto
          codec st id e h1 hid
    have hcs :=
        init_csend_none (Nonce := Nonce) pcall0 aparams crypto codec st h1
    have hinv :=
        init_invar (Nonce := Nonce) pcall0 aparams crypto codec st h1 hpat
    have hdep : depOf (interpretPrivate st) = none := by
      unfold depOf
      split
      next hw =>
        obtain ⟨w, hw⟩ := hw
        simp [CertifiedAt, hcs w] at hw
      · rfl
    have hpi := init_pi (Nonce := Nonce) pcall0 aparams crypto codec st h1
    obtain ⟨i, hi, hs⟩ :=
        init_honest_exists (Nonce := Nonce) pcall0 aparams crypto codec st h1
    obtain ⟨h0, hk0, hinit0⟩ :=
        initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st 0 h1
    have hp0 :=
        (init_honestParams (Nonce := Nonce) pcall0 aparams crypto codec st h1
        hpat 0 i hi hs h0)
    have hsh : AbstractSlotMultiview.seqHonest
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
        AbstractEphemeralBroadcast.seqHonest (epochSt st 0 h0).nodes := by
      apply seqHonest_eq _ _
          (by simp [semi_nodes_length, epochSt, ProofBuilder.nodesOverNat])
      intro j hj
      rw [semi_nodes_length] at hj
      rw [semi_nodes_bang]
      simp only [epochSt]
      rcases hm : st.nodes[j]! with _ | m
      · rw [nodesOverNat_bang, hm]; rfl
      · have hmk : Dafny.IMap.Mem m 0 := by
          have := (hnode j ⟨hj, by rw [hm]; rfl⟩ 0).1
          simpa [hm] using this
        rw [nodesOverNat_some _ _ _ m hm hmk]; rfl
    have hpin : ProofBuilder.Params.PublicAt
        SlotMultiviewAPI.Parameters.toPublicParameters
        (interpretParams st) aparams := by
      intro j a ha
      obtain ⟨_, hpin0⟩ :=
          initAt_pin (Nonce := Nonce) pcall0 aparams crypto codec st 0 h1
      have hp : (SlotMultiviewImplementation.pp 0 a).toPublicParameters =
          (Dafny.IMap.get st.extra 0 h0).params :=
        hpin0 j _ ((ProofBuilder.Params.honestNode_computeParams_identity _
          0 aparams j _).2 ⟨a, ha, rfl⟩)
      have hip : interpretParams st =
          { leader0 := (Dafny.IMap.get st.extra 0 h0).params.leader0 } := by
        simp [interpretParams, h0]
      rw [hip]
      exact SlotMultiviewAPI.PublicParameters.ext
        (congrArg EphemeralBroadcastAPI.PublicParameters.leader0 hp)
    have hsend : ∀ e (h : Dafny.IMap.Mem st.extra e),
        (Dafny.IMap.get st.extra e h).send = none := fun e h => (hext e h).1
    refine ⟨⟨hinv, hpi⟩, hpin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [AbstractSlotMultiview.initNodes_iff]
      intro id ⟨hid, hsid⟩
      simp only [ProofBuilder.semiInterpretStateExtra] at hid hsid ⊢
      rw [semi_nodes_length] at hid
      rw [semi_nodes_bang] at hsid ⊢
      rcases hm : st.nodes[id]! with _ | m
      · simp [hm] at hsid
      · have hh : HonestAt st id := ⟨hid, by rw [hm]; rfl⟩
        have hn := hnode id hh
        simp only [hm, Option.get!_some] at hn
        simp only [Option.map_some, Option.get!_some, interpretNodeAt,
          AbstractSlotMultiview.initNode]
        have hne : ∀ e, ¬ EnteredAt m e := by
          rintro e ⟨he, hv⟩
          obtain ⟨_, ⟨hv', _⟩, _⟩ := hn e
          simp_all
        have hnc : ∀ e, ¬ CommittedAt m e := by
          rintro e ⟨he, hv⟩
          obtain ⟨_, _, hc', _⟩ := hn e
          simp_all
        refine AbstractSlotMultiview.Node.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr
            ⟨?_, ?_, ?_, ?_, ?_⟩
        · unfold vproofOf
          split
          · rename_i hw; obtain ⟨w, hw⟩ := hw; exact absurd hw (hne w)
          · rfl
        · unfold ccertOf
          split
          · rename_i hw; obtain ⟨w, hw⟩ := hw; exact absurd hw (hnc w)
          · rfl
        · ext ⟨e, v⟩
          simp only [flagsOf, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, iff_false]
          rintro ⟨he, hp⟩
          obtain ⟨_, _, _, hp', _⟩ := hn e
          simp_all
        · ext e
          simp only [enteredOfNode, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, iff_false]
          exact hne e
        · simp only [decide_eq_false_iff_not]
          rintro ⟨e, he, hr⟩
          obtain ⟨_, _, _, _, hr'⟩ := hn e
          simp_all
    · simp only [ProofBuilder.semiInterpretStateExtra]
      rw [hsh]
      have := hinit0.2.1
      simpa [epochSt, ProofBuilder.nodesOverNat] using this
    · simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraAt, decidedOf, hdep]
      rfl
    · ext p
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraAt, pfsOf,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨h, hs⟩ | ⟨id, hid, h, hn⟩)
      · simp [hsend _ h] at hs
      · obtain ⟨_, ⟨hv, -⟩, ⟨-, hp⟩, -⟩ := hnode id hid p.1
        rcases hn with ⟨hv', -⟩ | hp'
        · simp_all
        · simp_all
    · funext e
      simp [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraAt, sentOf, hsend]
    · ext e
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraAt,
        unstableOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, hp⟩
      simp [(hext e h).2.1] at hp
    · funext e
      simp [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraAt, deadlinesOf, hext]
    · ext ⟨e, v⟩
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraAt,
        propsOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, hs, -⟩
      simp [hsend e h] at hs

theorem depOf_is {P : Type} (priv : Private P) :
    ((depOf priv).isSome = true ↔ ∃ w : Nat, CertifiedAt priv w) ∧
    ((depOf priv).isSome = true → CertifiedAt priv (depOf priv).get! ∧
      ∀ j : Nat, j < (depOf priv).get! → ¬ CertifiedAt priv j) := by
  unfold depOf
  split
  next h =>
    obtain ⟨⟨-, -, c⟩, d⟩ :=
      leastCertifiedFrom_spec priv 0 _ ⟨Nat.zero_le _, Classical.choose_spec h⟩
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun _ =>
        ⟨c, fun j hj => d j ⟨Nat.zero_le _, hj⟩⟩⟩
  next h =>
    exact ⟨⟨fun h' => by simp at h', fun h' => absurd h' h⟩,
        fun h' => by simp at h'⟩

theorem vproofOf_is (node : Node) :
    ((vproofOf node).isSome = true ↔ ∃ w : Nat, EnteredAt node w) ∧
    ((vproofOf node).isSome = true →
      let e := (vproofOf node).get!.1
      EnteredAt node e ∧
      (vproofOf node).get!.2 = (node e).get!.vproof.get!.1 ∧
      ∀ j : Nat, j < e → ¬ EnteredAt node j) := by
  unfold vproofOf
  split
  next h =>
    obtain ⟨⟨-, -, c⟩, d⟩ :=
        leastEnteredFrom_spec node 0 _ ⟨Nat.zero_le _, Classical.choose_spec h⟩
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun _ =>
        ⟨c, rfl, fun j hj => d j ⟨Nat.zero_le _, hj⟩⟩⟩
  next h =>
    exact ⟨⟨fun h' => by simp at h', fun h' => absurd h' h⟩,
        fun h' => by simp at h'⟩

theorem ccertOf_is (node : Node) :
    ((ccertOf node).isSome = true ↔ ∃ w : Nat, CommittedAt node w) ∧
    ((ccertOf node).isSome = true →
      ∃ e : Nat, CommittedAt node e ∧
        (ccertOf node).get! = (node e).get!.ccert.get!.2) := by
  unfold ccertOf
  split
  next h =>
    obtain ⟨⟨-, -, c⟩, -⟩ :=
      leastCommittedFrom_spec node 0 _ ⟨Nat.zero_le _, Classical.choose_spec h⟩
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun _ => ⟨_, c, rfl⟩⟩
  next h =>
    exact ⟨⟨fun h' => by simp at h', fun h' => absurd h' h⟩,
        fun h' => by simp at h'⟩

theorem csend_is_flag {P : Type} (priv : Private P) (e : Nat)
    (h1 : (SlotMultiviewRestriction.csend priv e).isSome = true) :
    ∃ id : NodeID, id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true ∧
      ∃ h : Dafny.IMap.Mem priv.nodes[id]!.get! e,
        (Dafny.IMap.get priv.nodes[id]!.get! e h).cvote =
          SlotMultiviewRestriction.csend priv e := by
  obtain ⟨id, m, hl, hm, hk, he⟩ := csend_flag_at priv e h1
  refine ⟨id, hl, by rw [hm]; rfl, ?_⟩
  simp only [hm, Option.get!_some]
  exact ⟨hk, he⟩

theorem csend_is_proposal {P : Type} (st : State P) (e : Nat)
    (h1 : Dafny.IMap.Mem st.extra e) (h2 : FlagsAreProposals st)
    (h3 : (SlotMultiviewRestriction.csend (interpretPrivate st) e).isSome =
        true) : (Dafny.IMap.get st.extra e h1).send.isSome = true ∧
    SlotMultiviewRestriction.csend (interpretPrivate st) e =
      some (Dafny.IMap.get st.extra e h1).send.get!.1 := by
  obtain ⟨id, m, hl, hm, hk, he⟩ := csend_flag_at (interpretPrivate st) e h3
  have := h2 id e ⟨hl, by simp only [interpretPrivate] at hm; rw [hm]; rfl⟩ h1
  simp only [interpretPrivate] at hm
  simp only [hm, Option.get!_some] at this
  have hp : (Dafny.IMap.get m e hk).cvote.isSome = true := by rw [he]; exact h3
  obtain ⟨hs, hv⟩ := (this hk).2 hp
  refine ⟨hs, ?_⟩
  rw [← he, ← hv]
  cases hc : (Dafny.IMap.get m e hk).cvote with
  | none => simp [hc] at hp
  | some v => simp

theorem decided_is_csend {P : Type} (priv : Private P) (w : Nat)
    (h1 : CsendsAgree priv) (h2 : (csend priv w).isSome = true) :
    decidedOf priv = csend priv w := by
  obtain ⟨⟨-, hd⟩, hc⟩ := depOf_is priv
  have hs := hd ⟨w, h2⟩
  obtain ⟨hcd, -⟩ := hc hs
  simp only [decidedOf, hs, ↓reduceIte]
  exact h1 _ _ ⟨hcd, h2⟩

theorem epoch_query {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (key : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy) :
    ∃ h : Dafny.IMap.Mem st.extra key,
      (epochSt st key h).nodes.length = st.nodes.length ∧
      (HonestAt st id →
        ∃ hn : Dafny.IMap.Mem st.nodes[id]!.get! key,
          (epochSt st key h).nodes[id]! =
            some (Dafny.IMap.get st.nodes[id]!.get! key hn)) ∧
      AbstractEphemeralBroadcast.QueryValid (Private := P) (Message := M)
        (Nonce := Nonce) (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key) (epochSt st key h) id
        (JoinProgram.eventFor key codec.dec evt) (qy.fn key) := by
  obtain ⟨h, hq⟩ := h2 key
  refine ⟨h, by simp [epochSt, ProofBuilder.nodesOverNat], fun hid => ?_, hq⟩
  have hn := h1.2.1 id key hid
  refine ⟨hn, ?_⟩
  obtain ⟨m, hm, -⟩ := some_of_honest st.nodes id hid
  simp only [hm, Option.get!_some] at hn ⊢
  exact nodesOverNat_some st.nodes key id m hm hn

theorem privCC_matches {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy) :
    ∀ (ep k : Nat) (c : ValueCertificate),
      privCC pcall0 codec (interpretPrivate st) ep k c = implCC qy ep k c := by
  intro ep k c
  obtain ⟨h, -, -, hq⟩ :=
      epoch_query pcall0 cparams crypto codec st id evt qy ep h1 h2
  have hp := hq.2.2.2.2.2.2.2.2.1 c
  have hc := hq.2.2.2.2.2.2.2.2.2.1 c
  simp
      only [privCC, privCertAt, implCC, SlotMultiviewImplementation.checkCertAt]
  split
  · rename_i hn; exact absurd h hn
  · split
    · exact hp.symm
    · exact hc.symm

theorem priv_unseal_matches {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (checks : SlotMultiviewAPI.Checks) (epoch : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy) :
    (∀ pay, privUnsealAt pcall0 codec (interpretPrivate st) checks epoch pay =
      SlotMultiviewImplementation.unsealAt qy epoch checks pay ()) ∧
    AbstractEphemeralBroadcast.UnsealEquivalence
      (privUnsealQ pcall0 codec (interpretPrivate st) checks epoch)
      (SlotMultiviewImplementation.unsealImpl qy epoch checks) ∧
    AbstractEphemeralBroadcast.CheckViewProofEquivalence
      (EphemeralBroadcastAPI.checkViewProof
        (privUnsealQ pcall0 codec (interpretPrivate st) checks epoch))
      (EphemeralBroadcastAPI.checkViewProof
        (SlotMultiviewImplementation.unsealImpl qy epoch checks)) := by
  have hcc := privCC_matches pcall0 cparams crypto codec st id evt qy h1 h2
  have hpay :
      ∀ pay, privUnsealAt pcall0 codec (interpretPrivate st) checks epoch pay =
      SlotMultiviewImplementation.unsealAt qy epoch checks pay () := by
    intro pay
    rw [unsealImpl_value]
    exact unseal_with_ext _ _ checks checks epoch pay hcc
        (checksEquivalent_refl checks)
  have hu : privUnsealQ pcall0 codec (interpretPrivate st) checks epoch =
      SlotMultiviewImplementation.unsealImpl qy epoch checks := by
    funext pay; ext u : 2
    exact hpay pay
  rw [hu]
  exact ⟨hpay, fun _ => rfl, fun _ => rfl⟩

theorem commit_receive_unsealEquivalent {P M : Type} (codec : Codec.Bytes M)
    (u : PreprepareAPI.UnsealQ) (u' : PreprepareAPI.UnsealQ)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (csend : Option ViewValue) (size : NodeID)
    (priv : P) (node : AbstractEphemeralBroadcast.Node) (id : NodeID)
    (evt : Event) (h1 : AbstractEphemeralBroadcast.UnsealEquivalence u u')
    (h2 : AbstractEphemeralBroadcast.CheckViewProofEquivalence
      (EphemeralBroadcastAPI.checkViewProof u)
      (EphemeralBroadcastAPI.checkViewProof u'))
    (h3 : AbstractEphemeralBroadcast.PrivateCallViewProofEquivalence
        pcall.vproof)
    (h4 : AbstractEphemeralBroadcast.PrivateCallPhaseEquivalence pcall.phase) :
    (AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u pcall csend
        size priv node id evt ↔
      AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u' pcall csend
        size priv node id evt) := by
  cases evt with
  | message msg sigs =>
    have hp := h4 _ _ priv id msg sigs h2
    have hv := h3 u u' priv id msg sigs h1
    simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk,
      AbstractEphemeralBroadcast.CheckViewProof, hp, hv]
    rw [h1 (pcall.vproof u' priv id msg sigs).get!]
  | _ => simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk]

theorem certified_facts {P : Type} (st : State P) (h1 : InvarAt st)
    (h2 : PI st) :
    (let priv := interpretPrivate st
     ∀ (w : Nat) (v : ViewValue), csend priv w = some v →
       (decidedOf priv).isSome = true ∧ v = (decidedOf priv).get! ∧
       (v.isSome = true → v.get! ∈ valsOf st.extra)) ∧
    (let priv := interpretPrivate st
     (decidedOf priv).isSome = true ∧ (decidedOf priv).get!.isSome = true →
       (decidedOf priv).get!.get! ∈ valsOf st.extra) := by
  have hval : ∀ e, (csend (interpretPrivate st) e).isSome = true →
      ∀ v, (csend (interpretPrivate st) e).get! = some v →
        v ∈ valsOf st.extra := by
    intro e hs v hv
    have he := h1.1 e
    obtain ⟨hse, hce⟩ := csend_is_proposal st e he h2.1 hs
    refine ⟨e, he, hse, ?_⟩
    rw [hce] at hv
    exact hv
  refine ⟨fun w v hp => ?_, fun ⟨hd, hdv⟩ => ?_⟩
  · have hs : (csend (interpretPrivate st) w).isSome = true := by simp [hp]
    have hdc := decided_is_csend (interpretPrivate st) w h2.2.2.1 hs
    rw [hdc, hp]
    refine ⟨rfl, rfl, fun hv => hval w hs _ ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
    rw [hp, hx]; rfl
  · simp only [decidedOf] at hd hdv ⊢
    split at hd
    next hdep =>
      simp only [hdep, ↓reduceIte] at hdv ⊢
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hdv
      exact hval _ hd _ (by rw [hx]; rfl)
    · simp at hd

theorem nowCommit_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (checks : SlotMultiviewAPI.Checks) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id)
    (h4 : PI st)
    (h5 : ¬ RetiredOf st.nodes[id]!.get!) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    AbstractSlotMultiview.NowCommitOkAt codec
      (interpretPrivateCall pcall0 codec) ast id evt
      ((SlotMultiviewImplementation.interface codec evt qy).nowCommit checks)
        checks := by
  intro ast
  obtain ⟨ -, -, hagree, -, -, -, -⟩ := h4
  cases evt with
  | message msg sigs =>
    rcases hdec : codec.dec msg with _ | ⟨e, m0⟩
    · have hnc : SlotMultiviewImplementation.nowCommitHelper codec
          (.message msg sigs) qy checks =
          none := by simp [SlotMultiviewImplementation.nowCommitHelper, hdec]
      simp only [AbstractSlotMultiview.NowCommitOkAt,
        SlotMultiviewImplementation.interface,
        SlotMultiviewImplementation.nowCommitImpl, hnc]
      refine ⟨by simp, by simp, by simp, ?_⟩
      rintro node - ⟨-, hcrt⟩
      simp [AbstractSlotMultiview.CommitReceiveTransitionOk, hdec] at hcrt
    · obtain ⟨h, hlen, hhon, hq⟩ :=
        epoch_query pcall0 cparams crypto codec st id
          (.message msg sigs) qy e h1 h2
      obtain ⟨hn, hnode⟩ := hhon h3
      have hevt : JoinProgram.eventFor e codec.dec (.message msg sigs) =
          .message msg sigs := by simp [JoinProgram.eventFor, hdec]
      rw [hevt] at hq
      have hnc : SlotMultiviewImplementation.nowCommitHelper codec
          (.message msg sigs) qy checks =
          (qy.fn e).nowCommit (EphemeralBroadcastAPI.checkViewProof
            (SlotMultiviewImplementation.unsealImpl qy e checks)) := by
        simp [SlotMultiviewImplementation.nowCommitHelper, hdec]
      have hhonk : id < (epochSt st e h).nodes.length ∧
          (epochSt st e h).nodes[id]!.isSome = true :=
            ⟨hlen ▸ h3.1, by rw [hnode]; rfl⟩
      have hnr : ¬ (epochSt st e h).nodes[id]!.get!.retired = true := by
        rw [hnode]; exact fun hr => h5 ⟨e, hn, hr⟩
      have hok :=
        (hq.2.1 _ (honestNode_iff_get!.2 ⟨hhonk.1, hhonk.2, rfl⟩)).2.2.1
        hnr (SlotMultiviewImplementation.unsealImpl qy e checks)
      simp only [hnode, Option.get!_some] at hok
      simp only [AbstractEphemeralBroadcast.NowCommitOkAt,
        AbstractEphemeralBroadcast.proxy_old,
        AbstractEphemeralBroadcast.summarize] at hok
      obtain ⟨hiff, hval⟩ := hok
      have hcs :
          AbstractEphemeralBroadcast.computeCommitSend (epochSt st e h).nodes =
          csend (interpretPrivate st) e := rfl
      rw [hcs, hlen] at hiff
      rw [hcs] at hval
      obtain ⟨hpay, hue, hce⟩ :=
        priv_unseal_matches pcall0 cparams crypto codec st id
        (.message msg sigs) qy checks e h1 h2
      have heqv :=
        commit_receive_unsealEquivalent (JoinProgram.codecAt codec e) _ _
        (pcall0 (JoinProgram.codecAt codec e)) (csend (interpretPrivate st) e)
          st.nodes.length
        (Dafny.IMap.get st.extra e h).priv
          (Dafny.IMap.get st.nodes[id]!.get! e hn) id
        (.message msg sigs) hue hce hq.2.2.2.2.2.2.2.2.2.2.2.1
          hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      generalize (qy.fn e).nowCommit (EphemeralBroadcastAPI.checkViewProof
        (SlotMultiviewImplementation.unsealImpl qy e checks)) =
          nc at hnc hiff hval
      have hcres :
          commitOf pcall0 codec checks (interpretPrivate st) id msg sigs =
          if nc.isSome = true then csend (interpretPrivate st) e else none := by
        unfold commitOf
        rw [hdec]
        dsimp only
        split
        · split
          next hcrt =>
            have hcr : nc.isSome = true := (heqv.trans hiff.symm).1 hcrt
            simp [hcr]
          next hcrt =>
            have hcr : ¬ nc.isSome = true :=
                fun hh => hcrt ((heqv.trans hiff.symm).2 hh)
            simp [hcr]
        next hc => exact absurd ⟨h, h3.1, h3.2, hn⟩ hc
      have hcsv : nc.isSome = true → csend (interpretPrivate st) e =
          some nc.get! := by
        intro hs
        obtain ⟨hc1, hc2, -⟩ := hval hs
        rw [hc2]; exact (Option.some_get! _ hc1).symm
      simp only [AbstractSlotMultiview.NowCommitOkAt,
        SlotMultiviewImplementation.interface,
        SlotMultiviewImplementation.nowCommitImpl, hnc]
      refine ⟨fun hs => ⟨?_, ?_⟩, fun ⟨hs, hv⟩ => ?_, fun hs => ?_,
          fun node hnode ⟨_, hcrt⟩ => ?_⟩
      · show commitOf pcall0 codec checks (interpretPrivate st) id msg sigs =
            some nc.get!
        rw [hcres, hcsv hs]; simp [hs]
      · simp [AbstractSlotMultiview.CheckViewProof,
            interpretPrivateCall, privateVproof]
      · obtain ⟨-, -, hse, hsv⟩ := hval hs
        refine ⟨e, h, hse, ?_⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hv
        simp only [epochSt] at hsv
        rw [← hsv, hy]; rfl
      · show decidedOf (interpretPrivate st) = some nc.get!
        rw [decided_is_csend (interpretPrivate st) e hagree
            (by rw [hcsv hs]; rfl), hcsv hs]
      · obtain ⟨-, hcm, -⟩ := hcrt
        change (commitOf pcall0 codec checks (interpretPrivate st) id msg
          sigs).isSome = true at hcm
        rw [hcres] at hcm
        by_contra hcr
        simp [hcr] at hcm
  | _ =>
    simp [AbstractSlotMultiview.NowCommitOkAt,
      SlotMultiviewImplementation.interface,
      SlotMultiviewImplementation.nowCommitImpl,
        SlotMultiviewImplementation.nowCommitHelper,
      AbstractSlotMultiview.CommitReceiveTransitionOk]

end SlotMultiviewRestriction
