import Lib4H.HSViewChangeVote.Relay
import Lib4H.ChainState.Proof
import Lib4H.HSViewChangeVote.Deadline

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

def IsEntryTx (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (tx : EnumeratedNetwork.Transmission) : Prop :=
  ∃ p, tx.msg = codec.enc (HSViewChangeVoteImplementation.Message.entry p)

theorem relayEntry_same {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (old new : HSViewChangeVoteImplementation.Node LazySig)
    (t : NodeRuntime.Transmitter Env LazySig) (env : Env)
    (h : new.vproof = old.vproof) :
    HSViewChangeVoteImplementation.relayEntry codec old new t env = env := by
  unfold HSViewChangeVoteImplementation.relayEntry
  split
  · rename_i hn
    rw [h]
    cases hv : old.vproof with
    | none => rfl
    | some _ => simp [hv] at hn
  · rfl

theorem relayEntry_congr {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (old new new' : HSViewChangeVoteImplementation.Node LazySig)
    (t : NodeRuntime.Transmitter Env LazySig) (env : Env)
    (h1 : new.vproof = new'.vproof) (h2 : new.params.size = new'.params.size) :
    HSViewChangeVoteImplementation.relayEntry codec old new t env =
      HSViewChangeVoteImplementation.relayEntry codec old new' t env := by
  unfold HSViewChangeVoteImplementation.relayEntry
  rw [h1, h2]

theorem relayEntry_filter
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (old new : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed) :
    (HSViewChangeVoteImplementation.relayEntry codec old new
        (d.transmitter EnumeratedNetwork.transmit) ∅).filter (IsEntryTx codec) =
      HSViewChangeVoteImplementation.relayEntry codec old new
        (d.transmitter EnumeratedNetwork.transmit) ∅ := by
  apply Finset.filter_true_of_mem
  intro tx htx
  unfold HSViewChangeVoteImplementation.relayEntry at htx
  split at htx
  · split at htx
    · exact ⟨_, (LibraryFacts.transmitAll_transmitter_mem d _ _ _ tx htx).1⟩
    · simp at htx
  · simp at htx

theorem vote_filter
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hc : Codec.Invertible codec)
    (d : Runtime.Directory.Indexed) (n : Nat) (id : NodeID) (raw : Runtime.Message)
    (proof : ViewProof) (sigs : List Runtime.Message) :
    (RuntimeLibrary.transmitAll (d.transmitter EnumeratedNetwork.transmit) ∅
        (codec.enc (HSViewChangeVoteImplementation.Message.vote id raw proof))
        sigs n).filter (IsEntryTx codec) = ∅ := by
  have hdec : ∀ m, codec.dec (codec.enc m) = some m := fun m => by
    simpa [Codec.invertibleFor] using hc m
  apply Finset.filter_false_of_mem
  rintro tx htx ⟨p, hp⟩
  have h1 := (LibraryFacts.transmitAll_transmitter_mem d _ _ _ tx htx).1
  rw [h1] at hp
  have := congrArg codec.dec hp
  rw [hdec, hdec] at this
  cases this

set_option maxHeartbeats 1000000 in
theorem handle_entry_filter
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hc : Codec.Invertible codec)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed)
    (rt : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
    (hT : rt.sys.transmit = d.transmitter EnumeratedNetwork.transmit)
    (hE : rt.env = ∅) :
    (HSViewChangeVoteImplementation.handleHelper codec node rt).2.filter
        (IsEntryTx codec) =
      HSViewChangeVoteImplementation.relayEntry codec node
        (HSViewChangeVoteImplementation.handleHelper codec node rt).1
        (d.transmitter EnumeratedNetwork.transmit) ∅ := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  simp only at hT hE
  subst hE
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [hT]
    split <;> (try split_ifs) <;> first
      | (dsimp only; exact relayEntry_filter codec _ _ d)
      | (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
  · simp only [hT]
    split_ifs <;> first
      | (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
      | (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
  · simp only
    rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · simp only; (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
    · simp only; (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
    · simp only
      rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
      · simp only
        split_ifs <;> (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
      · simp only [hT]
        split_ifs <;> first
          | (dsimp only; rw [relayEntry_filter]
             exact relayEntry_congr codec _ _ _ _ _ rfl rfl)
          | (dsimp only; rw [LibraryFacts.transmitAll_transmitter_union d,
               Finset.filter_union, relayEntry_filter, vote_filter codec hc,
               Finset.union_empty]
             exact relayEntry_congr codec _ _ _ _ _ rfl rfl)
          | (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
      · simp only
        split_ifs <;> (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
      · simp only
        split_ifs <;> (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))
    · simp only [hT]
      split_ifs <;> first
        | (dsimp only; exact relayEntry_filter codec _ _ d)
        | (first | (rw [Finset.filter_empty, relayEntry_same codec node node _ _ rfl]) | ((try dsimp only); cases hv : node.vproof <;> simp [HSViewChangeVoteImplementation.relayEntry, hv, vote_filter codec hc]))

theorem handle_entry_filter'
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hc : Codec.Invertible codec)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (input : Runtime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
    (hT : input.sys.transmit = EnumeratedNetwork.transmit)
    (hE : input.env = ∅) :
    (HSViewChangeVoteImplementation.handle codec node input).2.filter
        (IsEntryTx codec) =
      HSViewChangeVoteImplementation.relayEntry codec node
        (HSViewChangeVoteImplementation.handle codec node input).1
        (node.params.dir.transmitter EnumeratedNetwork.transmit) ∅ :=
  handle_entry_filter codec hc node node.params.dir _
    (by simp [Runtime.Input.atNodes, Runtime.Procedures.atNodes, hT]) hE

theorem transmitter_eq_nodeTransmit (d : Runtime.Directory.Indexed) :
    d.transmitter EnumeratedNetwork.transmit = EnumeratedNetwork.nodeTransmit d := by
  funext buf i msg sigs
  unfold Runtime.Directory.Indexed.transmitter EnumeratedNetwork.nodeTransmit
    Runtime.Directory.Indexed.address! Runtime.Directory.Indexed.size
  by_cases h : i < d.entries.size
  · simp [h, getElem!_pos d.entries i h]
  · simp [h]

theorem transmitMessages_entry_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (T : Buffer) (src time : Nat) :
    (EnumeratedNetwork.transmitMessages crypto addr T src time).filter
        (fun e => ∃ p, e.msg =
          codec.enc (HSViewChangeVoteImplementation.Message.entry p)) =
      EnumeratedNetwork.transmitMessages crypto addr (T.filter (IsEntryTx codec))
        src time := by
  ext e
  simp only [Finset.mem_filter, EnumeratedNetwork.transmitMessages,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x, hx, he⟩, hp⟩
    refine ⟨x, ⟨hx, ?_⟩, he⟩
    split at he
    · simp only [Finset.mem_singleton] at he
      subst he; exact hp
    · simp at he
  · rintro ⟨x, ⟨hx, hp⟩, he⟩
    refine ⟨⟨x, hx, he⟩, ?_⟩
    split at he
    · simp only [Finset.mem_singleton] at he
      subst he; exact hp
    · simp at he

theorem transmitMessages_relay {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (old new : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed) (hd : crypto.directory addr = d.dir)
    (hs : new.params.size ≤ d.size) (src time : Nat) :
    EnumeratedNetwork.transmitMessages crypto addr
        (HSViewChangeVoteImplementation.relayEntry codec old new
          (d.transmitter EnumeratedNetwork.transmit) ∅) src time =
      if old.vproof.isNone ∧ new.vproof.isSome then
        (Finset.range new.params.size).image (fun i =>
          ⟨time, i, src, codec.enc
            (HSViewChangeVoteImplementation.Message.entry new.vproof.get!.1), []⟩)
      else ∅ := by
  unfold HSViewChangeVoteImplementation.relayEntry
  rw [transmitter_eq_nodeTransmit]
  cases ho : old.vproof <;> cases hn : new.vproof <;>
    simp [ChainStateRemoveNetwork.transmitMessages_empty,
      ChainStateRemoveNetwork.transmitMessages_transmitAll crypto addr d hd _ src time _ hs]

theorem step_entry_events {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hc : Codec.Invertible codec) (st : HSViewChangeNetwork.State)
    (dest : NodeID) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (hdir : crypto.directory addr = (st.nodes[dest]!.get h.2.1).params.dir.dir) :
    let tr : HSViewChangeNetwork.Transition Nonce := .local_ dest ctx l
    let node := st.nodes[dest]!.get h.2.1
    let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
    let input : Runtime.Input Buffer HSViewChangeVoteAPI.Context LazySignature :=
      { sys := EnumeratedNetwork.procedures crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed time,
        env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }
    let node' := (HSViewChangeVoteImplementation.handle codec node input).1
    let sh := EnumeratedNetwork.schedHandle st.sched tr
    (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.handle codec) st tr).sched.pendingm.filter
        (fun e => ∃ p, e.msg =
          codec.enc (HSViewChangeVoteImplementation.Message.entry p)) =
      sh.pendingm.filter (fun e => ∃ p, e.msg =
          codec.enc (HSViewChangeVoteImplementation.Message.entry p)) ∪
        (if sh.stable = true ∧ node.vproof.isNone ∧ node'.vproof.isSome then
          (Finset.range node'.params.size).image (fun i =>
            ⟨sh.time, i, dest, codec.enc
              (HSViewChangeVoteImplementation.Message.entry
                node'.vproof.get!.1), []⟩)
        else ∅) := by
  intro tr node time input node' sh
  have hsz : node'.params.size ≤ node.params.dir.size := by
    show (HSViewChangeVoteImplementation.handleHelper codec node _).1.params.size ≤ _
    rw [handleHelper_params]
  rw [nextState_local_eq crypto _ st dest ctx l h]
  dsimp only [EnumeratedNetwork.schedTransmit]
  by_cases hs : sh.stable = true
  · rw [if_pos hs, Finset.filter_union, transmitMessages_entry_filter,
      handle_entry_filter' codec hc node input rfl rfl,
      transmitMessages_relay crypto addr codec node node' node.params.dir hdir hsz]
    simp only [hs, true_and]
    rfl
  · rw [if_neg hs]
    simp [hs]
    rfl

theorem schedHandle_removes {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : HSViewChangeNetwork.Transition Nonce) (e : EnumeratedNetwork.MessageEvent)
    (hin : e ∈ sched.pendingm)
    (hout : e ∉ (EnumeratedNetwork.schedHandle sched tr).pendingm) :
    ∃ ctx presigs, tr =
      .local_ e.dest ctx (.message e.created e.src e.msg presigs) ∧
      EnumeratedNetwork.presigsMessages presigs = e.sigs := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact absurd (by simpa [EnumeratedNetwork.schedHandle] using hin) hout
  · rcases l with _ | time | ⟨created, lsrc, msg, presigs⟩
    · exact absurd (by simpa [EnumeratedNetwork.schedHandle] using hin) hout
    · refine absurd ?_ hout
      simp only [EnumeratedNetwork.schedHandle]
      split_ifs <;> exact hin
    · simp only [EnumeratedNetwork.schedHandle, Finset.mem_sdiff,
        Finset.mem_singleton, not_and, not_not] at hout
      have := hout hin
      subst this
      exact ⟨ctx, presigs, rfl, rfl⟩

theorem schedHandle_pending_superset {Nonce : Type}
    (sched : EnumeratedNetwork.Schedule)
    (tr : HSViewChangeNetwork.Transition Nonce) :
    sched.pendingm \ (EnumeratedNetwork.schedHandle sched tr).pendingm ⊆
      sched.pendingm.filter (fun e => ∃ ctx presigs, tr =
        .local_ e.dest ctx (.message e.created e.src e.msg presigs)) := by
  intro e he
  rw [Finset.mem_sdiff] at he
  obtain ⟨ctx, presigs, htr, -⟩ := schedHandle_removes sched tr e he.1 he.2
  exact Finset.mem_filter.2 ⟨he.1, ctx, presigs, htr⟩

theorem deliversEntry_message {Private Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (atr : AbstractHSViewChangeVote.Transition Private Nonce) (d dest : NodeID)
    (ctx : HSViewChangeVoteAPI.Context) (created src : Nat) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hb : atr.base = .local_ dest ctx (.message created src msg presigs)) :
    AbstractHSViewChangeVote.DeliversEntry vv crypto atr d ↔
      dest = d ∧ (vv.entry msg).isSome := by
  unfold AbstractHSViewChangeVote.DeliversEntry
  rw [hb]
  simp [EnumeratedNetwork.transitionEvent]

theorem deliversEntry_of_removed {Private Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hv : ∀ p, (vv.entry (codec.enc
      (HSViewChangeVoteImplementation.Message.entry p))).isSome)
    (atr : AbstractHSViewChangeVote.Transition Private Nonce)
    (sched : EnumeratedNetwork.Schedule) (e : EnumeratedNetwork.MessageEvent)
    (hin : e ∈ sched.pendingm)
    (hout : e ∉ (EnumeratedNetwork.schedHandle sched atr.base).pendingm)
    {p : ViewProof}
    (hm : e.msg = codec.enc (HSViewChangeVoteImplementation.Message.entry p)) :
    AbstractHSViewChangeVote.DeliversEntry vv crypto atr e.dest := by
  obtain ⟨ctx, presigs, htr, -⟩ := schedHandle_removes sched atr.base e hin hout
  rw [deliversEntry_message vv crypto atr e.dest e.dest ctx e.created e.src e.msg
    presigs htr, hm]
  exact ⟨rfl, hv p⟩

theorem validator_entry_enc {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hc : Codec.Invertible codec) (p : ViewProof) :
    ((validator crypto codec).entry (codec.enc
      (HSViewChangeVoteImplementation.Message.entry p))).isSome := by
  have hdec : ∀ m, codec.dec (codec.enc m) = some m := fun m => by
    simpa [Codec.invertibleFor] using hc m
  simp [validator, hdec]

end HSViewChangeRemoveNetwork
