import Lib4.EphemeralLog.Side
import Framework.Link.AbstractProof

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

theorem params_from_pin (nparams : List (Option EphemeralLogAPI.Parameters))
    (p : AbstractEphemeralBroadcast.Parameters)
    (p' : AbstractEphemeralBroadcast.Parameters)
    (h1 : ProofBuilder.Params.PublicAt
      (fun q : EphemeralBroadcastAPI.Parameters => q.toPublicParameters) p
        nparams) (h2 : ProofBuilder.Params.PublicAt
      (fun q : EphemeralBroadcastAPI.Parameters => q.toPublicParameters) p'
        nparams)
    (h3 : ∃ (i : Nat) (a : EphemeralLogAPI.Parameters),
        HonestNode nparams i a) : p = p' := by
  obtain ⟨i, a, ha⟩ := h3
  exact (h1 i a ha).symm.trans (h2 i a ha)

theorem nodesOverNat_at (nodes : List (Option Node)) (k : SeqNum)
    (id : Nat) (hid : id < nodes.length) (hs : nodes[id]!.isSome)
    (hm : Dafny.IMap.Mem nodes[id]!.get! k) :
    id < (ProofBuilder.nodesOverNat nodes k).length ∧
    (ProofBuilder.nodesOverNat nodes k)[id]! =
      some (nodes[id]!.get! k).get! := by
  have hlen : id < (ProofBuilder.nodesOverNat nodes k).length := by
    simpa [ProofBuilder.nodesOverNat] using hid
  refine ⟨hlen, ?_⟩
  rw [getElem!_pos (ProofBuilder.nodesOverNat nodes k) id hlen]
  rw [getElem!_pos nodes id hid] at hs hm ⊢
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.gen, Fin.getElem_fin,
      List.getElem_ofFn]
  cases hn : nodes[id] with
  | none => rw [hn] at hs; simp at hs
  | some m =>
    rw [hn] at hm
    simp only [Option.get!_some] at hm ⊢
    simp only [hm, Dafny.IMap.get, dite_true]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
    simp [hv]

theorem keyInNodes_at (nodes : List (Option Node)) (k : SeqNum)
    (h : ProofBuilder.KeyInNodes nodes k) (id : Nat) (hid : id < nodes.length)
    (hs : nodes[id]!.isSome) : Dafny.IMap.Mem nodes[id]!.get! k := by
  rw [getElem!_pos nodes id hid] at hs ⊢
  have := h id hid hs
  cases hn : nodes[id] with
  | none => rw [hn] at hs; simp at hs
  | some m => simp only [hn, Option.get_some] at this; simpa using this

theorem seqHonest_nodesOverNat (nodes : List (Option Node))
    (k : SeqNum) (h : ProofBuilder.KeyInNodes nodes k) :
    AbstractEphemeralBroadcast.seqHonest (ProofBuilder.nodesOverNat nodes k) =
      AbstractEphemeralBroadcast.seqHonest nodes := by
  apply List.ext_getElem
      (by simp [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes,
           ProofBuilder.nodesOverNat])
  intro i h1 h2
  simp only [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes,
    ProofBuilder.nodesOverNat, Dafny.Seq.gen,
    Fin.getElem_fin, List.getElem_ofFn, List.getElem_map]
  have hi : i < nodes.length := by
    simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes] using h2
  split
  next m hn =>
    have := h i hi (by simp [hn])
    simp only [hn, Option.get_some] at this
    simp [this, hn]
  next hn => simp [hn]

theorem semiInterpretNodes_at {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P)
    (id : Nat) (hid : id < st.nodes.length) (hs : st.nodes[id]!.isSome) :
    id < (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]! =
      some (interpretNodeAt st.nodes[id]!.get!) := by
  have hlen :
      id < (ProofBuilder.semiInterpretNodes interpretNode codec st).length := by
    simpa [ProofBuilder.semiInterpretNodes] using hid
  refine ⟨hlen, ?_⟩
  rw [getElem!_pos (ProofBuilder.semiInterpretNodes interpretNode codec st) id
      hlen]
  rw [getElem!_pos st.nodes id hid] at hs ⊢
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.gen, Fin.getElem_fin,
    List.getElem_ofFn]
  cases hn : st.nodes[id] with
  | none => rw [hn] at hs; simp at hs
  | some m => simp [interpretNode]

theorem state_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    ProofBuilder.TransparentSemiReducedConditionsStateAt
      crypto codec interpretExtra interpretNode (Invar pcall0)
      (ProofBuilder.InitAt cparams
        (ProofBuilder.TreeOverNatInit EphemeralLogImplementation.pp spec
            pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractEphemeralLog.sig
          (Codec.Bytes (Message M) →
              AbstractEphemeralLog.PrivateCall (Private P))
          (Private P) (Message M))
        aparams AbstractEphemeralLog.Init)
      (ProofBuilder.TreeOverNatQueryTickOk spec)
      AbstractEphemeralLog.TickOk
      st := by
  dsimp only
  rw [mapParams_identity]
  refine ⟨fun hinit' => ?_, fun ⟨hinv, htick⟩ => ?_⟩
  · have hpat := hinit'.1
    have hinit := hinit'.2.2
    have hK : ∀ k : SeqNum, ∃ e, st.extra k = some e ∧
        ProofBuilder.KeyInNodes st.nodes k ∧
        ProofBuilder.PublicInit (S := AbstractEphemeralBroadcast.sig
          (Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P) P M)
            aparams
          AbstractEphemeralBroadcast.Init
          ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
              st.nodes k⟩ := by
      intro k
      obtain ⟨h, hkn, hi⟩ := hinit k
      have hi' : ProofBuilder.PublicInit (S := AbstractEphemeralBroadcast.sig
          (Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P) P M)
          (JoinNetwork.computeParams aparams EphemeralLogImplementation.pp k)
          AbstractEphemeralBroadcast.Init
          ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra k h,
            ProofBuilder.nodesOverNat st.nodes k⟩ := hi
      rw [computeParams_pp] at hi'
      exact ⟨_, Dafny.IMap.get_eq _ _ h, hkn, hi'⟩
    have hN : ∀ (id : NodeID) (num : SeqNum),
        id < st.nodes.length → st.nodes[id]!.isSome →
        Dafny.IMap.Mem st.nodes[id]!.get! num ∧
        (st.nodes[id]!.get! num).get!.vproof.isNone ∧
        (st.nodes[id]!.get! num).get!.pcert.isNone ∧
        (st.nodes[id]!.get! num).get!.ccert.isNone ∧
        (st.nodes[id]!.get! num).get!.precv.isNone ∧
        ¬ (st.nodes[id]!.get! num).get!.retired := by
      intro id num hid hs
      obtain ⟨e, _, hkn, hi⟩ := hK num
      have hm := keyInNodes_at st.nodes num hkn id hid hs
      obtain ⟨hl, hat⟩ := nodesOverNat_at st.nodes num id hid hs hm
      have := ((AbstractEphemeralBroadcast.initNodes_iff _).1 hi.2.1) id
          ⟨hl, by rw [hat]; rfl⟩
      rw [hat] at this
      simp only [Option.get!_some] at this
      exact ⟨hm, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.2⟩
    obtain ⟨e0, he0, hkn0, hi0⟩ := hK theEntry
    have he00 : st.extra 0 = some e0 := he0
    have hpos : 0 < Partition.count
        (AbstractEphemeralBroadcast.seqHonest st.nodes) := by
      have := hi0.2.2.1
      rw [seqHonest_nodesOverNat _ _ hkn0] at this
      exact this
    have hhon : ∃ (i : Nat) (a : EphemeralLogAPI.Parameters),
        HonestNode aparams i a := by
      obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
      have hi' : i < st.nodes.length := by
        simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
            using hi
      simp only [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes,
          List.getElem_map] at hv
      obtain ⟨a, ha⟩ :=
        (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).1
        (honestNode_iff_guard.2 ⟨hi', by rw [getElem!_pos _ i hi']; exact hv⟩)
      exact ⟨i, a, ha⟩
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro num
      obtain ⟨e, he, -⟩ := hK num
      simp [Dafny.IMap.Mem, he]
    · intro id num ⟨hid, hs⟩
      exact (hN id num hid hs).1
    · intro num
      obtain ⟨e, he, hkn, hi⟩ := hK num
      simp only [he, he0]
      exact params_from_pin aparams e.params e0.params hi.1 hi0.1 hhon
    · intro id num ⟨hid, hs, _, hp⟩
      have := (hN id num hid hs).2.2.1
      simp_all
    ·
      exact fun id num ⟨hid, hs, _⟩ => (hN id num hid hs).2.2.2.2.2
    · have hsend : entrySend st.extra = none := by
        unfold entrySend; rw [he0]; simpa using hi0.2.2.2.1
      refine ⟨fun j a hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show a.toPublicParameters =
            (interpretParams st.extra).toPublicParameters
        have hp : a.toPublicParameters = e0.params := hi0.1 j a hj
        rw [hp]
        simp only [interpretParams, he00]
      · refine (AbstractEphemeralLog.initNodes_iff _).2 ?_
        intro id ⟨hid, hs⟩
        have hid' : id < st.nodes.length := by
          simpa [ProofBuilder.semiInterpretStateExtra,
            ProofBuilder.semiInterpretNodes] using hid
        have hs' : st.nodes[id]!.isSome := by
          have hl : id <
              (ProofBuilder.semiInterpretNodes interpretNode codec st).length :=
            hid
          have := hs
          simp only [ProofBuilder.semiInterpretStateExtra] at this
          rw [getElem!_pos _ id hl] at this
          rw [getElem!_pos _ id hid']
          simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.gen,
            Fin.getElem_fin, List.getElem_ofFn] at this
          revert this; split <;> simp_all
        obtain ⟨-, hat⟩ := semiInterpretNodes_at codec st id hid' hs'
        simp only [ProofBuilder.semiInterpretStateExtra, hat, Option.get!_some]
        have hn := fun k => hN id k hid' hs'
        set node := st.nodes[id]!.get!
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [interpretNodeAt, (hn theEntry).1, ↓reduceIte]
          exact (hn theEntry).2.1
        · exact (nodePrepare_none_at node 0 EphemeralLogAPI.logWindow
            (fun k => (hn k).1)).2 (fun k _ => (hn k).2.2.1)
        · have : ¬ (Dafny.IMap.Mem node theEntry ∧
              (node theEntry).get!.ccert.isSome) := by
            have := (hn theEntry).2.2.2.1
            simp_all
          simp only [interpretNodeAt, this, ↓reduceIte, Option.isNone_none]
        · have hv : valueCommitEntry node = none := by
            unfold valueCommitEntry
            split
            next h =>
              exfalso
              obtain ⟨num, _, hc, _⟩ := h
              have := (hn num).2.2.2.1
              simp_all
            · rfl
          simp [interpretNodeAt, valueCommit, hv]
        · have hv : valueCommitEntry node = none := by
            unfold valueCommitEntry
            split
            next h =>
              exfalso
              obtain ⟨num, _, hc, _⟩ := h
              have := (hn num).2.2.2.1
              simp_all
            · rfl
          simp [interpretNodeAt, hv]
      · show (entrySend st.extra).isNone
        rw [hsend]; rfl
      · show
            (if (entrySend st.extra).isSome then some theEntry else none).isNone
        rw [hsend]; rfl
      · show entryValues st.extra st.nodes = ∅
        apply Set.eq_empty_iff_forall_notMem.2
        rintro p
            (⟨k, hk⟩ | ⟨id, k, hid, hs, _, hr, _⟩ | ⟨id, k, hid, hs, _, hr, _⟩)
        · obtain ⟨e, he, -, hi⟩ := hK k
          rw [he] at hk
          have := hi.2.2.2.1
          simp_all
        · have := (hN id k hid hs).2.2.2.2
          simp_all
        · have := (hN id k hid hs).2.1
          simp_all
      · show decide (EntryStable st.extra) = true
        simp only [decide_eq_true_eq, EntryStable, he0]
        exact hi0.2.2.2.2.1
      · show (entryDeadline st.extra).isNone
        unfold entryDeadline; rw [he0]; exact hi0.2.2.2.2.2
  · obtain ⟨⟨hes, -, -⟩, -⟩ := hinv
    have h0 := hes theEntry
    have ht := htick theEntry h0
    show AbstractEphemeralLog.TickOkHelper (entryDeadline st.extra) st.time
    have : entryDeadline st.extra =
        (Dafny.IMap.get st.extra theEntry h0).deadline := by
      unfold entryDeadline; rw [Dafny.IMap.get_eq st.extra theEntry h0]
    rw [this]
    exact ht

end EphemeralLogRestriction
