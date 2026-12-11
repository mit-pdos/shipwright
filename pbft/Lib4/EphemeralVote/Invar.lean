import Lib4.EphemeralVote.Interpretation
import Framework.Std.Lemmas
import Framework.Netaux.NetworkSimplificationProof

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace EphemeralRemoveNetwork

theorem seqMatch_sub_honest (nodes : List (Option AbstractEphemeralVote.Node))
    (v : Option ViewValue) (hv : v.isSome = true) : Partition.sub_
      (SpecLibrary.seqMatch (AbstractEphemeralVote.nodesSends nodes) v)
      (AbstractEphemeralVote.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, AbstractEphemeralVote.nodesSends,
    AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp [SpecLibrary.seqMatch, AbstractEphemeralVote.nodesSends] at hi
  simp only [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map]
  split at hi
  · simpa using ‹_›
  · subst hi; simp at hv

theorem nodesSends_unique (nodes : List (Option AbstractEphemeralVote.Node))
    (j : NodeID) (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractEphemeralVote.seqHonest nodes))
      (AbstractEphemeralVote.nodesSends nodes))[j]! = true)
    (h3 : (AbstractEphemeralVote.nodesSends nodes)[j]!.isSome = true) :
    AbstractEphemeralVote.computeSend nodes =
      (AbstractEphemeralVote.nodesSends nodes)[j]! := by
  unfold NodeID at *
  set hpart := AbstractEphemeralVote.seqHonest nodes with hhpart
  set sends := AbstractEphemeralVote.nodesSends nodes with hsends
  set hm := SpecLibrary.honestMajorities (Partition.count hpart) sends with hhm
  have hlen : sends.length =
      nodes.length := by simp [hsends, AbstractEphemeralVote.nodesSends]
  have hmlen : hm.length =
      nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
  have hkj : SeqUtil.find hm ≤ j :=
      SeqUtil.find_le_of_getElem! hm j (by omega) h2
  set k := SeqUtil.find hm with hk
  have hkl : k < nodes.length := by omega
  have hmk : hm[k]! = true := by
    rw [getElem!_pos hm k (by omega)]; exact (SeqUtil.find_spec hm).2 (by omega)
  have unpack : ∀ i, i < nodes.length → hm[i]! = true →
      sends[i]!.isSome = true ∧ Quorum.majority (Partition.count hpart)
          (Partition.count (SpecLibrary.seqMatch sends sends[i]!)) = true := by
    intro i hi hmi
    rw [getElem!_pos hm i (by omega)] at hmi
    rw [getElem!_pos sends i (by omega)]
    simpa [hhm, SpecLibrary.honestMajorities] using hmi
  obtain ⟨hsk, mk⟩ := unpack k hkl hmk
  obtain ⟨-, mj⟩ := unpack j h1 h2
  obtain ⟨i, hi, hij, hik⟩ :=
    Partition.majorities_intersect _ _ _ (seqMatch_sub_honest nodes _ h3)
    (seqMatch_sub_honest nodes _ hsk) mj mk
  have match_at : ∀ v, (SpecLibrary.seqMatch sends v)[i]! = true →
      sends[i]! = v := by
    intro v hv
    have hil : i < sends.length := by simpa [SpecLibrary.seqMatch] using hi
    rw [getElem!_pos _ i (by simpa [SpecLibrary.seqMatch] using hil)] at hv
    rw [getElem!_pos sends i hil]
    simpa [SpecLibrary.seqMatch] using hv
  have hjk : sends[j]! = sends[k]! :=
      (match_at _ hij).symm.trans (match_at _ hik)
  rw [hjk]
  have hsk' := hsk
  rw [getElem!_pos sends k (by omega)] at hsk' ⊢
  simp only [hsends, AbstractEphemeralVote.nodesSends, Dafny.Seq.getElem_gen]
      at hsk' ⊢
  have hnk : nodes[k].isSome = true := by
    by_contra hc; simp [hc] at hsk'
  simp only [AbstractEphemeralVote.computeSend, ← hhpart, ← hsends, ← hhm, ← hk]
  rw [ifHonest_eq_ite_get!, getElem!_pos nodes k hkl]
  simp [hkl, hnk]

noncomputable def stepRt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (dest : Nat) (ctx : EphemeralVoteAPI.Context) :
    NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature :=
  Runtime.Input.atNodes st.nodes[dest]!.get!.params.dir
    { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
      env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }

@[simp] theorem stepRt_hash {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (dest : Nat) (ctx : EphemeralVoteAPI.Context) :
    (stepRt crypto st tr dest ctx).sys.hash = crypto.hash := rfl

theorem nextState_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    ((EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes
        = st.nodes ∧ (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr).sched
        = (match tr with
          | .local_ _ _ (.message ..) | .local_ _ _ (.timeout _) =>
              EnumeratedNetwork.schedHandle st.sched tr
          | .local_ _ _ .interrupt => st.sched
          | .global .stabilize =>
            if EnumeratedNetwork.TransitionOk st
                tr then { st.sched with stable := true } else st.sched
          | .global .tick =>
            if EnumeratedNetwork.TransitionOk st
                tr then { st.sched with time := st.sched.time + 1 }
            else st.sched
          | .global .noop => st.sched)) ∨
    (∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes =
            st.nodes.set dest
            (some (EphemeralVoteImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
      (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr).sched
        = EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
            (EphemeralVoteImplementation.handleHelper codec
              st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).2 dest) := by
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · left
      cases g <;> simp [EnumeratedNetwork.nextState, hok]
    · right
      have hok' := hok
      simp only [EnumeratedNetwork.TransitionOk] at hok'
      refine ⟨dest, ctx, l, rfl, hok'.1, hok'.2.1, hok, ?_, ?_⟩
      · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
            Option.get_eq_get!]
        rfl
      · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
            Option.get_eq_get!]
        rfl
  · left
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp [EnumeratedNetwork.nextState, hok]
    · cases l <;> simp [EnumeratedNetwork.nextState, hok]
theorem transmitAll_mem {k : Runtime.Directory.Indexed} (e : Buffer)
    (msg : Runtime.Message)
    (sigs : List LazySignature) (n : Nat) (i : Nat) (hi : i < n)
    (hk : n ≤ k.size) :
    ({ dest := k.address! i, msg := msg, sigs := sigs } :
        EnumeratedNetwork.Transmission) ∈
      RuntimeLibrary.transmitAll (EnumeratedNetwork.nodeTransmit k) e msg sigs n := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    rw [transmitAll_succ]
    by_cases h : i < n
    · exact ih _ h (by omega)
    · have : i = n := by omega
      subst this
      rw [transmitAll_union_of (transmitAdds_nodeTransmit k)]
      simp [EnumeratedNetwork.nodeTransmit, EnumeratedNetwork.transmit, show i < k.size by omega]

open EphemeralVoteImplementation in
theorem active_early {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig)
    {emsg : Runtime.Message} {esigs : List Signature}
    {src : NodeID} {data : Runtime.Message}
    {proof : Option ProtocolDefinitions.ViewProof}
    (hevt : rt.evt = .message emsg esigs)
    (hd : codec.dec emsg = some (.vote src data proof))
    (c1 : src ∉ node.votes) (c2 : ¬ src ≥ node.params.size)
    (c3 : ¬ esigs.length ≠ 1)
    (c4 : (node.vproof.isNone && proof.isNone) = true) :
    handleActive codec node rt =
      if (rt.ctx.hold () && earlyKeep codec node src data esigs[0]!
          rt.sys.verify) = true then
        ({ node with
            votes := node.votes.insert src (data, esigs[0]!),
            voters := node.voters.insert data
              ((if hd : data ∈ node.voters then node.voters.get data hd
                else []) ++ [(src, esigs[0]!)]) }, rt.env)
      else
        (node, rt.sys.transmit rt.env src
          (codec.enc (.retry node.params.id)) []) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp only [handleActive, hd, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]

section ActiveFacts
open EphemeralVoteImplementation

variable (codec : Codec.Bytes Message) (node : Node LazySignature)
  (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature)

theorem active_params : (handleActive codec node rt).1.params =
    node.params := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, apply_ite Prod.fst,
                                               apply_ite Node.params, ite_self]
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
                                           apply_ite Node.params, ite_self]
    · simp only [handleActive, hm, apply_ite Prod.fst, ite_self]

    · simp only [handleActive, hm]
theorem active_send (h : node.send.isSome = true) :
    (handleActive codec node rt).1.send = node.send := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, h, ↓reduceIte, apply_ite Prod.fst,
                                               apply_ite Node.send, ite_self]
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
                                           apply_ite Node.send, ite_self]
    · simp only [handleActive, hm, apply_ite Prod.fst, ite_self]

    · simp only [handleActive, hm]
theorem active_vproof (h : node.vproof.isSome = true) :
    (handleActive codec node rt).1.vproof = node.vproof := by
  have h' : node.vproof.isNone =
      false := by simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none]
                   using h
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, h, h', ↓reduceIte, Bool.false_eq_true,
                                               apply_ite Prod.fst,
        apply_ite Node.vproof, ite_self]
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, h, ↓reduceIte, apply_ite Prod.fst,
                                           apply_ite Node.vproof, ite_self]
    · simp only [handleActive, hm, apply_ite Prod.fst, ite_self]

    · simp only [handleActive, hm]
theorem active_cert (h : node.cert.isSome = true) :
    (handleActive codec node rt).1.cert = node.cert := by
  have h' : node.cert.isNone =
      false := by simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none]
                   using h
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, apply_ite Prod.fst,
                                               apply_ite Node.cert, ite_self]
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, h', Bool.and_false, Bool.false_and,
                                           Bool.false_eq_true, ↓reduceIte,
          apply_ite Prod.fst, apply_ite Node.cert, ite_self]
    · simp only [handleActive, hm, apply_ite Prod.fst, ite_self]

    · simp only [handleActive, hm]
theorem active_new_send (h1 : node.send = none)
    (h2 : (handleActive codec node rt).1.send.isSome = true) :
    rt.evt = .interrupt ∧ ∃ val proof, rt.ctx.interrupt () = .send val proof ∧
      (handleActive codec node rt).1.send = some val ∧
      ((rt.ctx.unseal_ proof ()).isSome = true →
        (handleActive codec node rt).1.vproof.isSome = true) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  revert h2
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | ⟨val, proof⟩ | _
    · simp only [handleActive, hc, apply_ite Prod.fst,
        apply_ite Node.send, ite_self, h1,
        Option.isSome_none, Bool.false_eq_true, false_imp_iff]
    · intro _
      refine ⟨rfl, val, proof, rfl, ?_, fun hu => ?_⟩ <;>
        simp only [handleActive, hc, h1, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
      split_ifs with hv
      · exact hv
      · rfl
    · simp only [handleActive, hc, h1, Option.isSome_none,
          Bool.false_eq_true, false_imp_iff]
  · simp only [handleActive, h1, Option.isSome_none,
        Bool.false_eq_true, false_imp_iff]
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm, h1, Option.isSome_none,
          Bool.false_eq_true, false_imp_iff]
    · simp only [handleActive, hm, h1, Option.isSome_none,
          Bool.false_eq_true, false_imp_iff]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
                                           apply_ite Node.send, ite_self, h1,
          Option.isSome_none, Bool.false_eq_true, false_imp_iff]
    · simp only [handleActive, hm, apply_ite Prod.fst, ite_self, h1,
        Option.isSome_none, Bool.false_eq_true, false_imp_iff]

    · simp only [handleActive, hm, h1, Option.isSome_none, Bool.false_eq_true, false_imp_iff]
theorem active_votes : ((handleActive codec node rt).1.votes = node.votes ∧
      (handleActive codec node rt).1.voters = node.voters ∧
      (handleActive codec node rt).1.cert = node.cert) ∨
    ∃ emsg esigs src data proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.vote src data proof) ∧ src ∉ node.votes ∧
      src < node.params.size ∧ esigs.length = 1 ∧
        codec.dec data = some (.rawDigest val) ∧
      rt.sys.verify src data esigs[0]! () = true ∧
      ((handleActive codec node rt).1.vproof.isNone = true →
        node.vproof.isNone = true ∧
        ¬ Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true) ∧
      (handleActive codec node rt).1.votes =
        node.votes.insert src (data, esigs[0]!) ∧
      (handleActive codec node rt).1.voters = node.voters.insert data
        ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]) ∧
      ((handleActive codec node rt).1.cert.isNone = true →
        node.cert.isNone = true ∧
        (Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true →
          node.vproof.isSome = true ∧
          (preimage rt.sys.hash codec node data).isNone = true)) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases evt with
  | interrupt =>
    left; simp only [handleActive]
    repeat' split
    all_goals simp
  | timeout => left; simp [handleActive]
  | message emsg esigs =>
    cases hd : codec.dec emsg with
    | none => left; simp [handleActive, hd]
    | some m =>
      cases m with
      | rawVote => left; simp [handleActive, hd]
      | rawDigest => left; simp [handleActive, hd]
      | retry => left; simp only [handleActive, hd]; split <;> simp
      | vote src data proof =>
        by_cases c1 : src ∈ node.votes
        · left; simp [handleActive, hd, c1]
        by_cases c2 : src ≥ node.params.size
        · left; simp [handleActive, hd, c1, c2]
        by_cases c3 : esigs.length ≠ 1
        · left; simp [handleActive, hd, c1, c2, c3]
        have c2' : src < node.params.size := by unfold NodeID at *; omega
        have c3' : esigs.length = 1 := by simpa using c3
        by_cases c4 : (node.vproof.isNone && proof.isNone) = true
        · rw
            [active_early codec node ⟨sys, env, ctx, .message emsg esigs⟩ rfl hd
            c1 c2 c3 c4]
          by_cases c5 : (ctx.hold () && earlyKeep codec node src data esigs[0]!
              sys.verify) = true
          ·
            right
            rw [ite_eq_left c5]
            simp only [Bool.and_eq_true] at c4 c5
            obtain ⟨c5a, c5b⟩ := c5
            have hk := c5b
            simp only [earlyKeep, Bool.and_eq_true, Bool.not_eq_true'] at hk
            obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
            obtain ⟨val, hv⟩ : ∃ val, codec.dec data = some (.rawDigest val) := by
              revert hk1
              rcases codec.dec data with _ | (_ | _ | _ | v) <;> simp
            refine ⟨emsg, esigs, src, data, proof, val, rfl, hd, c1, c2', c3',
              hv, hk3, fun _ => ⟨c4.1, by rw [hk2]; simp⟩, rfl, rfl,
              fun hc => ⟨hc, fun hsm => by rw [hk2] at hsm; simp at hsm⟩⟩
          · left
            rw [ite_eq_right c5]
            exact ⟨rfl, rfl, rfl⟩
        cases hv : codec.dec data with
        | none => left; simp [handleActive, hd, c1, c2, c3, c4, hv]
        | some m' =>
          cases m' with
          | vote => left; simp [handleActive, hd, c1, c2, c3, c4, hv]
          | retry => left; simp [handleActive, hd, c1, c2, c3, c4, hv]
          | rawVote => left; simp [handleActive, hd, c1, c2, c3, c4, hv]
          | rawDigest val =>
            generalize hO : (handleActive codec node
                ⟨sys, env, ctx, .message emsg esigs⟩).1 = O
            simp only [handleActive, hd, c1, c2, c3, c4, hv,
              Bool.false_eq_true, ↓reduceIte, apply_ite Prod.fst] at hO
            split_ifs at hO <;> subst hO
            all_goals first
              | (left; simp; done)
              | (right
                 refine ⟨emsg, esigs, src, data, proof, val, rfl, hd, c1,
                     c2', c3', hv, ?_⟩
                 simp_all [Option.isSome_iff_ne_none])

set_option maxHeartbeats 4000000 in
theorem active_cert_vproof :
    (handleActive codec node rt).1.cert.isSome = true →
      node.cert.isSome = true ∨
        (handleActive codec node rt).1.vproof.isSome = true := by
  intro h
  by_cases hc : node.cert.isSome = true
  · exact Or.inl hc
  right
  have hc' : node.cert = none := by simpa using hc
  revert h
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hci : ctx.interrupt () with _ | _ | _ <;>
      simp (config := {maxSteps := 4000000}) only [handleActive, hci,
        apply_ite Prod.fst, apply_ite Node.cert, ite_self, hc'] <;> simp
  · simp [handleActive, hc']
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp [handleActive, hm, hc']
    · simp [handleActive, hm, hc']
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp (config := {maxSteps := 4000000}) only [handleActive, hm, hd,
          apply_ite Prod.fst, apply_ite Node.cert, apply_ite Node.vproof,
          ite_self, hc'] <;>
        (try split_ifs) <;> simp_all
    · simp only [handleActive, hm]; split <;> simp [hc']
    · simp [handleActive, hm, hc']

theorem active_buffer (hh : HintStep rt)
    (ht : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (hs : rt.sys.sign = EnumeratedNetwork.sign)
    (he : rt.env = ∅) (tx : EnumeratedNetwork.Transmission)
    (htx : tx ∈ (handleActive codec node rt).2) :
    ((handleActive codec node rt).1.send.isSome = true ∧ tx.sigs =
        [voteData rt.sys.hash codec (handleActive codec node rt).1.send.get!] ∧
      (tx.msg = codec.enc (.vote node.params.id
          (voteData rt.sys.hash codec (handleActive codec node rt).1.send.get!)
            none) ∨ ((handleActive codec node rt).1.vproof.isSome = true ∧
          tx.msg = codec.enc (.vote node.params.id
            (voteData rt.sys.hash codec (handleActive codec node rt).1.send.get!)
            (some (handleActive codec node rt).1.vproof.get!.1))))) ∨
    (tx.msg = codec.enc (.retry node.params.id) ∧ tx.sigs = []) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at ht hs he
  subst he
  generalize hP : handleActive codec node ⟨sys, ∅, ctx, evt⟩ = P at htx ⊢
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc :
        ctx.interrupt () with _ | _ | _ <;> simp only [handleActive, hc] at hP
    all_goals (try simp only [hintDigest_eq' (hh _ _ rfl hc)] at hP)
    all_goals (try split_ifs at hP) <;> subst hP
    all_goals simp only [hs, Finset.notMem_empty] at htx
    all_goals
      rcases mem_transmitAll_of ht.1 ht.2 _ _ _ _ _ htx with h | ⟨hm, hsg⟩
      · simp at h
      · left; simp [hm, hsg, EnumeratedNetwork.sign, voteData]
  · simp only [handleActive] at hP; subst hP; simp at htx
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm] at hP; subst hP; simp at htx
    · simp only [handleActive, hm] at hP; subst hP; simp at htx
    ·
      subst hP
      right
      rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.snd, ite_self] at htx
                                                                           <;>
        split_ifs at htx <;>
        first
          | (simp only [Finset.notMem_empty] at htx)
          | exact ht.2 _ _ _ _ htx
    · simp only [handleActive, hm] at hP
      split_ifs at hP with hc <;> subst hP
      · simp only [hs] at htx
        obtain ⟨hm1, hm2⟩ := ht.2 _ _ _ _ htx
        simp_all [EnumeratedNetwork.sign]
      · simp at htx
    · simp only [handleActive, hm] at hP; subst hP; simp at htx

theorem active_new_send_tx (hh : HintStep rt) {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : node.params.size ≤ k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (he : rt.env = ∅) (h1 : node.send = none)
    (h2 : (handleActive codec node rt).1.send.isSome = true)
    (i : Nat) (hi : i < node.params.size) :
    ({ dest := k.address! i,
       msg := codec.enc (.vote node.params.id
         (voteData rt.sys.hash codec (handleActive codec node rt).1.send.get!) none),
       sigs :=
         [voteData rt.sys.hash codec (handleActive codec node rt).1.send.get!] } :
      EnumeratedNetwork.Transmission) ∈ (handleActive codec node rt).2 := by
  obtain ⟨hevt, val, proof, hint, hsend, -⟩ :=
      active_new_send codec node rt h1 h2
  rw [hsend]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at ht hs he hevt hint
  subst he hevt
  simp only [handleActive, hint, h1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, Option.get!_some, ht, hs,
    hintDigest_eq' (hh _ _ rfl hint)]
  exact transmitAll_mem _ _ _ _ _ hi hk

end ActiveFacts

section HandleFacts
open EphemeralVoteImplementation

variable (codec : Codec.Bytes Message) (node : Node LazySignature)
  (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature)

theorem handle_retire (hr : rt.ctx.retire () = true) :
    handleHelper codec node rt = (init node.params, rt.env) := by
  simp only [handleHelper, hr, ↓reduceIte]

theorem handleActive_eq (hr : rt.ctx.retire () = false) :
    handleHelper codec node rt = handleActive codec node rt := by
  simp only [handleHelper, hr, Bool.false_eq_true, ↓reduceIte]

theorem handle_params : (handleHelper codec node rt).1.params =
    node.params := by
  cases hr : rt.ctx.retire ()
  · rw [handleActive_eq codec node rt hr]; exact active_params codec node rt
  · rw [handle_retire codec node rt hr]; rfl

theorem handle_send (hr : rt.ctx.retire () = false)
    (h : node.send.isSome = true) :
    (handleHelper codec node rt).1.send = node.send := by
  rw [handleActive_eq codec node rt hr]; exact active_send codec node rt h

theorem handle_vproof (hr : rt.ctx.retire () = false)
    (h : node.vproof.isSome = true) :
    (handleHelper codec node rt).1.vproof = node.vproof := by
  rw [handleActive_eq codec node rt hr]; exact active_vproof codec node rt h

theorem handle_cert (hr : rt.ctx.retire () = false)
    (h : node.cert.isSome = true) :
    (handleHelper codec node rt).1.cert = node.cert := by
  rw [handleActive_eq codec node rt hr]; exact active_cert codec node rt h

theorem handle_new_send_retire
    (h2 : (handleHelper codec node rt).1.send.isSome = true) :
    rt.ctx.retire () = false := by
  cases hr : rt.ctx.retire ()
  · rfl
  · rw [handle_retire codec node rt hr] at h2; simp [init] at h2

theorem handle_new_send (h1 : node.send = none)
    (h2 : (handleHelper codec node rt).1.send.isSome = true) :
    rt.evt = .interrupt ∧ ∃ val proof, rt.ctx.interrupt () = .send val proof ∧
      (handleHelper codec node rt).1.send = some val ∧
      ((rt.ctx.unseal_ proof ()).isSome = true →
        (handleHelper codec node rt).1.vproof.isSome = true) := by
  have hr := handle_new_send_retire codec node rt h2
  rw [handleActive_eq codec node rt hr] at h2 ⊢
  exact active_new_send codec node rt h1 h2

theorem handle_votes (hr : rt.ctx.retire () = false) :
    ((handleHelper codec node rt).1.votes = node.votes ∧
      (handleHelper codec node rt).1.voters = node.voters ∧
      (handleHelper codec node rt).1.cert = node.cert) ∨
    ∃ emsg esigs src data proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.vote src data proof) ∧ src ∉ node.votes ∧
      src < node.params.size ∧ esigs.length = 1 ∧
        codec.dec data = some (.rawDigest val) ∧
      rt.sys.verify src data esigs[0]! () = true ∧
      ((handleHelper codec node rt).1.vproof.isNone = true →
        node.vproof.isNone = true ∧
        ¬ Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true) ∧
      (handleHelper codec node rt).1.votes =
        node.votes.insert src (data, esigs[0]!) ∧
      (handleHelper codec node rt).1.voters = node.voters.insert data
        ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]) ∧
      ((handleHelper codec node rt).1.cert.isNone = true →
        node.cert.isNone = true ∧
        (Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true →
          node.vproof.isSome = true ∧
          (preimage rt.sys.hash codec node data).isNone = true)) := by
  rw [handleActive_eq codec node rt hr]; exact active_votes codec node rt

theorem handle_cert_vproof (hr : rt.ctx.retire () = false) :
    (handleHelper codec node rt).1.cert.isSome = true →
      node.cert.isSome = true ∨
        (handleHelper codec node rt).1.vproof.isSome = true := by
  rw [handleActive_eq codec node rt hr]; exact active_cert_vproof codec node rt

theorem handle_buffer (hh : ¬ rt.ctx.retire () = true → HintStep rt)
    (ht : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (hs : rt.sys.sign = EnumeratedNetwork.sign)
    (he : rt.env = ∅) (tx : EnumeratedNetwork.Transmission)
    (htx : tx ∈ (handleHelper codec node rt).2) :
    ((handleHelper codec node rt).1.send.isSome = true ∧ tx.sigs =
        [voteData rt.sys.hash codec (handleHelper codec node rt).1.send.get!] ∧
      (tx.msg = codec.enc (.vote node.params.id
          (voteData rt.sys.hash codec (handleHelper codec node rt).1.send.get!)
            none) ∨ ((handleHelper codec node rt).1.vproof.isSome = true ∧
          tx.msg = codec.enc (.vote node.params.id
            (voteData rt.sys.hash codec (handleHelper codec node rt).1.send.get!)
            (some (handleHelper codec node rt).1.vproof.get!.1))))) ∨
    (tx.msg = codec.enc (.retry node.params.id) ∧ tx.sigs = []) := by
  cases hr : rt.ctx.retire ()
  · rw [handleActive_eq codec node rt hr] at htx ⊢
    exact active_buffer codec node rt (hh (by simp [hr])) ht hs he tx htx
  · rw [handle_retire codec node rt hr, he] at htx; simp at htx

theorem handle_new_send_tx (hh : ¬ rt.ctx.retire () = true → HintStep rt)
    {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : node.params.size ≤ k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (he : rt.env = ∅) (h1 : node.send = none)
    (h2 : (handleHelper codec node rt).1.send.isSome = true)
    (i : Nat) (hi : i < node.params.size) :
    ({ dest := k.address! i,
       msg := codec.enc (.vote node.params.id
         (voteData rt.sys.hash codec (handleHelper codec node rt).1.send.get!) none),
       sigs :=
         [voteData rt.sys.hash codec (handleHelper codec node rt).1.send.get!] } :
      EnumeratedNetwork.Transmission) ∈ (handleHelper codec node rt).2 := by
  have hr := handle_new_send_retire codec node rt h2
  rw [handleActive_eq codec node rt hr] at h2 ⊢
  exact active_new_send_tx codec node rt (hh (by simp [hr])) ht hk hs he h1 h2 i hi

end HandleFacts

theorem stepRt_facts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (dest : Nat) (ctx : EphemeralVoteAPI.Context) :
    (TransmitAdds (stepRt crypto st tr dest ctx).sys.transmit ∧
      TransmitSends (stepRt crypto st tr dest ctx).sys.transmit) ∧
    (stepRt crypto st tr dest ctx).sys.sign = EnumeratedNetwork.sign ∧
    (stepRt crypto st tr dest ctx).env = ∅ ∧
    (stepRt crypto st tr dest ctx).ctx = ctx ∧
    (stepRt crypto st tr dest ctx).evt = EnumeratedNetwork.transitionEvent crypto tr :=
  ⟨⟨EnumeratedNetwork.transmitter_union _, EnumeratedNetwork.transmitter_mem _⟩,
    rfl, rfl, rfl, rfl⟩

def SendCtxStep {Nonce : Type} (hash : Runtime.Hasher)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) : Prop :=
  match tr with
  | .local_ dest ctx .interrupt => dest < st.nodes.length →
      st.nodes[dest]!.isSome = true → ¬ ctx.retire () = true →
      AbstractEphemeralVote.ValidSendContext hash ctx
  | _ => True

theorem sendCtxStep_of_retire {Nonce : Type} {hash : Runtime.Hasher}
    {st : EphemeralNetwork.State} {dest : Nat} {ctx : EphemeralVoteAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hr : ctx.retire () = true) :
    SendCtxStep hash st (.local_ dest ctx l) := by
  cases l <;> first | trivial | exact fun _ _ h => absurd hr h

theorem hintStep_of {Nonce : Type} (crypto : Cryptosystem Nonce)
    {st : EphemeralNetwork.State}
    {tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce}
    (h : SendCtxStep crypto.hash st tr) {dest : Nat}
    {ctx : EphemeralVoteAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (htr : tr = .local_ dest ctx l) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) :
    ¬ (stepRt crypto st tr dest ctx).ctx.retire () = true →
      EphemeralVoteImplementation.HintStep (stepRt crypto st tr dest ctx) := by
  intro hr v pf hevt hint
  obtain ⟨-, -, -, hctx, hev⟩ := stepRt_facts crypto st tr dest ctx
  rw [hctx] at hr hint ⊢
  rw [stepRt_hash]
  subst htr
  cases l with
  | interrupt =>
    have := h hd hs hr
    simp only [AbstractEphemeralVote.ValidSendContext, hint] at this
    exact this.2
  | timeout t => rw [hev] at hevt; simp [EnumeratedNetwork.transitionEvent] at hevt
  | message _ _ _ _ =>
    rw [hev] at hevt; simp [EnumeratedNetwork.transitionEvent] at hevt

theorem stepRt_node {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (hdir : st.nodes[dest]!.get!.params.dir.dir = (crypto.directory addr))
    (hsz : st.nodes[dest]!.get!.params.size = st.nodes.length) :
    (stepRt crypto st tr dest ctx).sys.transmit =
      EnumeratedNetwork.nodeTransmit st.nodes[dest]!.get!.params.dir ∧
    (stepRt crypto st tr dest ctx).sys.verify =
      EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed := by
  have hlen : (EnumeratedNetwork.honestNodes st.nodes).length = st.nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  simp only [stepRt, Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto _ _ _ _ hdir.symm (by
    rw [hlen]; exact hsz)]
  simp only [EnumeratedNetwork.nodeProcedures, and_self]

theorem nextNode_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes[i]!
        = st.nodes[i]! ∨ (∃ ctx l, tr = .local_ i ctx l ∧ i < st.nodes.length ∧
      st.nodes[i]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes[i]!
        = some (EphemeralVoteImplementation.handleHelper codec st.nodes[i]!.get!
            (stepRt crypto st tr i ctx)).1) := by
  rcases nextState_step crypto (addr := addr) codec st
      tr with ⟨hn, -⟩ | ⟨dest, ctx, l, htr, hd, hs, hok, hn, -⟩
  · left; rw [hn]
  · rw [hn]
    by_cases hi : i = dest
    · subst hi
      right
      refine ⟨ctx, l, htr, hd, hs, hok, ?_⟩
      rw [getElem!_pos _ i (by simpa using hd)]
      simp
    · left
      simp [List.getElem?_set_ne (Ne.symm hi)]

theorem next_length {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes.length
      = st.nodes.length :=
  (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1

theorem next_is_some {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      tr).nodes[i]!.isSome = st.nodes[i]!.isSome := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨_, _, _, _, hs, _, h⟩ <;> rw [h]
  rw [hs]; rfl

theorem nextNode_params {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.params = st.nodes[i]!.get!.params := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨ctx, _, _, _, _, _, h⟩ <;> rw [h]
  simp only [Option.get!_some]
  exact handle_params ..

theorem nextNode_mono {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat)
    (hr : ∀ ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false) : (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.params = st.nodes[i]!.get!.params ∧
    (st.nodes[i]!.get!.send.isSome = true → (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.send = st.nodes[i]!.get!.send) ∧
    (st.nodes[i]!.get!.vproof.isSome = true → (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.vproof = st.nodes[i]!.get!.vproof) ∧
    (st.nodes[i]!.get!.cert.isSome = true → (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.cert = st.nodes[i]!.get!.cert) := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨ctx, l, htr, _, _, hok, h⟩ <;> rw [h]
  · simp
  · simp only [Option.get!_some]
    have hr' : (stepRt crypto st tr i ctx).ctx.retire () = false :=
        hr ctx l htr hok
    exact ⟨handle_params .., fun h => handle_send _ _ _ hr' h,
      fun h => handle_vproof _ _ _ hr' h, fun h => handle_cert _ _ _ hr' h⟩

theorem not_retiringStep {Nonce : Type} (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h : ¬ CRetiring st tr) (i : Nat) :
    ∀ ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
  intro ctx l htr hok
  subst htr
  cases hr : ctx.retire ()
  · rfl
  · exfalso; apply h
    simp only [EnumeratedNetwork.TransitionOk] at hok
    refine ⟨hr, ?_⟩
    cases l <;> simp_all

theorem honestNodes_eq {T : Type} (a b : List (Option T))
    (hl : a.length = b.length)
    (hs : ∀ i : Nat, (a[i]!).isSome = (b[i]!).isSome) :
    EnumeratedNetwork.honestNodes a = EnumeratedNetwork.honestNodes b ∧
      AbstractEphemeralVote.seqHonest a =
        AbstractEphemeralVote.seqHonest b := by
  have key : ∀ i (h1 : i < a.length) (h2 : i < b.length), a[i].isSome =
      b[i].isSome := by
    intro i h1 h2
    have := hs i
    rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this
  constructor
  · apply List.ext_getElem
    · simp [EnumeratedNetwork.honestNodes, hl]
    · intro i h1 h2; simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
      exact key i (by simpa [EnumeratedNetwork.honestNodes] using h1)
          (by simpa [EnumeratedNetwork.honestNodes] using h2)
  · apply List.ext_getElem
    · simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes, hl]
    · intro i h1 h2; simp only [AbstractEphemeralVote.seqHonest,
          EnumeratedNetwork.honestNodes, List.getElem_map]
      exact key i
        (by simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]
             using h1)
        (by simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]
             using h2)

theorem next_honest {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    EnumeratedNetwork.honestNodes (EnumeratedNetwork.nextState crypto
            addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes
      = EnumeratedNetwork.honestNodes st.nodes ∧ AbstractEphemeralVote.seqHonest
        (EnumeratedNetwork.nextState crypto
            addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes
      = AbstractEphemeralVote.seqHonest st.nodes :=
  honestNodes_eq _ _ (next_length crypto (addr := addr) codec st tr)
    (next_is_some crypto (addr := addr) codec st tr)

theorem interp_nodes_length {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) :
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem interp_nodesAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]!.isSome =
      st.nodes[i]!.isSome ∧ (st.nodes[i]!.isSome = true →
      (ProofBuilder.interpretNodes (interpretNode crypto) codec cparams st)[i]!.get! =
        interpretNodeHelper crypto codec st i st.nodes[i]!.get!) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    cases h : st.nodes[i] <;> simp [interpretNode]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    exact ⟨rfl, fun h => absurd h (by decide)⟩

theorem nodesSends_at (nodes : List (Option AbstractEphemeralVote.Node))
    (i : Nat)
    (h : i < nodes.length) : (AbstractEphemeralVote.nodesSends nodes)[i]! =
      if nodes[i]!.isSome = true then nodes[i]!.get!.send else none := by
  rw [getElem!_pos _ i (by simpa [AbstractEphemeralVote.nodesSends] using h),
      getElem!_pos _ i h]
  simp [AbstractEphemeralVote.nodesSends]

theorem voter_set_union (xs : List (NodeID × Signature))
    (ys : List (NodeID × Signature)) :
    EphemeralVoteImplementation.voterIDs (xs ++ ys) =
      EphemeralVoteImplementation.voterIDs xs ∪
        EphemeralVoteImplementation.voterIDs ys := by
  ext x
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn,
      Finset.mem_union]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_append] at hi
    by_cases h : i < xs.length
    · left; exact ⟨i, h, by simp [List.getElem?_append_left h]⟩
    · right; refine ⟨i - xs.length, by omega, ?_⟩
      simp [List.getElem?_append_right (Nat.le_of_not_lt h)]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by simp; omega, by simp [List.getElem?_append_left hi]⟩
    · refine ⟨xs.length + i, by simp; omega, ?_⟩
      simp [List.getElem?_append_right]

theorem increment_voterPartition (size : NodeID)
    (voters : List (NodeID × Signature)) (voter : NodeID) (sig : Signature)
    (h1 : voter ∉ EphemeralVoteImplementation.voterIDs voters)
    (h2 : voter < size) :
    Partition.count (voterPartition size (voters ++ [(voter, sig)])) =
      Partition.count (voterPartition size voters) + 1 := by
  have hs1 : EphemeralVoteImplementation.voterIDs [(voter, sig)] = {voter} := by
    ext x; simp [EphemeralVoteImplementation.voterIDs, eq_comm]
  have heq : voterPartition size (voters ++ [(voter, sig)]) =
      (voterPartition size voters).set voter true := by
    apply List.ext_getElem
    · simp [voterPartition]
    · intro i h h'
      simp only [voterPartition, voter_set_union, hs1, Dafny.Seq.getElem_gen,
          List.getElem_set]
      by_cases hi : voter = i
      · subst hi; simp
      · simp [hi, Ne.symm hi]
  have hn :
      ¬ (voterPartition size voters)[voter]'(by simp [voterPartition]; omega) :=
      by simp [voterPartition, h1]
  rw [heq]
  exact ((Partition.set_ _ voter).1 (by simp [voterPartition]; omega) hn).symm

theorem convert_seqHonest (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature)))
    (id : NodeID) (h : id < nodes.length) :
    (AbstractEphemeralVote.seqHonest nodes)[id]! =
      (EnumeratedNetwork.honestNodes nodes)[id]! := by
  simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes,
      EnumeratedNetwork.honestNodes, h]

theorem establish_honestMajorities_partition (honest : Nat)
    (sends : List (Option ViewValue)) (j : NodeID)
    (h1 : j < sends.length) (h2 : sends[j]!.isSome = true)
    (h3 : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[j]!)) = true) :
    (SpecLibrary.honestMajorities honest sends)[j]! = true := by
  simp_all [SpecLibrary.honestMajorities]

theorem unanimous_received {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (id : NodeID) (data : Runtime.Message)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : NodeInvar crypto addr codec st id st.nodes[id]!.get!)
    (h3 : Quorum.supermajority st.nodes.length
      (Partition.count (AbstractEphemeralVote.seqHonest st.nodes)) = true)
    (hq : CertQuorumInvarAt crypto codec id st.nodes[id]!.get!)
    (hpre : (EphemeralVoteImplementation.preimage crypto.hash codec
      st.nodes[id]!.get! data).isSome = true) :
    let hpart := AbstractEphemeralVote.seqHonest st.nodes
    let voters :=
      if h : data ∈ st.nodes[id]!.get!.voters then st.nodes[id]!.get!.voters.get data h else []
    let vpart := voterPartition st.nodes.length voters
    let hsize := Partition.count hpart
    let hvpart := Partition.and_ hpart vpart
    let hvsize := Partition.count hvpart
    let left := if hvsize ≤ hsize then hsize - hvsize else 0

    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st
    id < ast.nodes.length ∧
    ast.nodes[id]!.isSome = true ∧
    (left = 0 → ast.nodes[id]!.get!.recv.isSome = true) := by
  intro hpart voters vpart hsize hvpart hvsize left ast
  have hia := interp_nodesAt crypto codec cparams st id
  refine ⟨by simp [ast, ProofBuilder.interpretStateExtra,
              interp_nodes_length, h1.1],
    by simp only [ast, ProofBuilder.interpretStateExtra]; rw [hia.1];
              exact h1.2, ?_⟩
  intro hleft
  have hl : hpart.length = vpart.length := by
    simp [hpart, vpart, EnumeratedNetwork.honestNodes, voterPartition]
  obtain ⟨hs1, hs2⟩ := Partition.and_sub hpart vpart hl
  have hle := Partition.less_eq _ _ hs1
  have heq : Partition.and_ hpart vpart = hpart := by
    by_contra hne
    have := Partition.less _ _ hs1 hne
    simp only [left, hvsize, hsize, hvpart] at hleft
    split at hleft <;> omega
  have hle2 := Partition.less_eq _ _ hs2
  rw [heq] at hle2
  have hsup : Quorum.supermajority st.nodes.length (Partition.count vpart) =
      true := by
    have : Partition.count hpart =
      Partition.count (AbstractEphemeralVote.seqHonest st.nodes) := rfl
    simp only [Quorum.supermajority, decide_eq_true_eq] at h3 ⊢
    omega
  obtain ⟨_, hsize', _, _, hcert, _, _, hcoll, _⟩ := h2
  have hdata : data ∈ st.nodes[id]!.get!.voters := by
    by_contra hn
    have hpos : Partition.count vpart > 0 := by
      simp only [Quorum.supermajority, decide_eq_true_eq] at hsup; omega
    obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
    have hv0 : voters = [] := by simp only [voters, hn, ↓reduceDIte]
    simp [vpart, hv0, voterPartition, EphemeralVoteImplementation.voterIDs]
        at hv
  have hvget : voters = st.nodes[id]!.get!.voters.get! data := by
    simp only [voters, hdata, ↓reduceDIte]; exact
        Dafny.Map.get_eq_get! _ _ hdata
  have hst : st.nodes[id]!.isSome = true := h1.2
  simp only [ast, ProofBuilder.interpretStateExtra]
  rw [hia.2 hst]
  cases hc : st.nodes[id]!.get!.cert with
  | some c =>
     simp only [interpretNodeHelper, hc, Option.isSome_some, ↓reduceIte]
  | none =>
    exfalso
    obtain ⟨_, hcnt, _⟩ := hcoll data hdata
    have hid : id ∈ EphemeralVoteImplementation.voterIDs
        (st.nodes[id]!.get!.voters.get! data) := by
      have h := congrArg (·[id]!) heq
      have hlt : id < hpart.length := by
        simpa [hpart, AbstractEphemeralVote.seqHonest,
          EnumeratedNetwork.honestNodes] using h1.1
      rw [Partition.and_eq hl, getElem!_pos _ id (by rw [List.length_zipWith, ← hl, Nat.min_self]; exact hlt),
        getElem!_pos hpart id hlt, List.getElem_zipWith] at h
      have hh : hpart[id] = true := by
        have := getElem!_pos hpart id hlt
        simp only [hpart, EnumeratedNetwork.honestNodes] at this ⊢
        simpa [getElem!_pos st.nodes id h1.1] using h1.2
      rw [hh, Bool.true_and] at h
      have hv := getElem!_pos vpart id (by rw [← hl]; exact hlt)
      rw [← hv] at h
      simp only [vpart, voterPartition] at h
      rw [getElem!_pos _ id (by simp; exact h1.1)] at h
      simp only [Dafny.Seq.getElem_gen, decide_eq_true_eq] at h
      rw [← hvget]; exact h
    have := hq data hdata hid (by rw [hsize', ← hcnt, ← hvget]; exact hsup) hpre
    rw [hc] at this; simp at this

theorem invBSchedHandleSigned {A N : Type} (s : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition A N) :
    (EnumeratedNetwork.schedHandle s tr).signed = s.signed := by
  unfold EnumeratedNetwork.schedHandle
  split <;> (try split) <;> (try split) <;> rfl

theorem invBSigned {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    st.sched.signed ⊆ (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.signed := by
  rcases nextState_step crypto (addr := addr) codec st
      tr with ⟨-, hs⟩ | ⟨dest, ctx, l, -, -, -, -, -, hs⟩
  · rw [hs]
    split <;> (try split) <;> simp [invBSchedHandleSigned]
  · rw [hs]
    unfold EnumeratedNetwork.schedTransmit
    split <;> simp [invBSchedHandleSigned]

theorem invBVerifyMono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (h : List Bool)
    (s s' : Finset EnumeratedNetwork.Envelope) (hs : s ⊆ s') (src : NodeID)
    (msg : Runtime.Message) (sig : Signature)
    (hv : EnumeratedNetwork.verify crypto h s src msg sig () = true) :
    EnumeratedNetwork.verify crypto h s' src msg sig () = true := by
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv ⊢
  exact ⟨hv.1, fun hh => hs (hv.2 hh)⟩

theorem invBVotersInvarMono {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (data : Runtime.Message) (v : List (NodeID × Signature))
    (h : NodeVotersInvar crypto st data v) : NodeVotersInvar crypto
      (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr)
      data v := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨?_, by rw [next_length]; exact h2⟩
  rw [(next_honest crypto (addr := addr) codec st tr).1]
  exact invBVerifyMono crypto _ _ _ (invBSigned crypto (addr := addr) codec st tr) _ _ _ h1

theorem invBDiteGet {K V : Type} [DecidableEq K]
    (m : Dafny.Map K (List V)) (k : K) {_ : Decidable (k ∈ m)} :
    (if h : k ∈ m then m.get k h else []) = m.get! k := by
  split
  · rename_i h; simp [Dafny.Map.get!, Dafny.Map.get_eq_get? m k h]
  · rename_i h; simp [Dafny.Map.get!, (Dafny.Map.get?_eq_none_iff m k).2 h]; rfl

theorem invBVPNil (n : Nat) : Partition.count (voterPartition n []) = 0 := by
  have : voterPartition n [] = Partition.noneN n := by
    simp [voterPartition, Partition.noneN, EphemeralVoteImplementation.voterIDs,
      Dafny.Seq.gen, List.ofFn_const]
  rw [← Partition.count_none, this]
  simp [Partition.noneN_spec]

theorem reachable_nodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (id : NodeID) (data : Runtime.Message) (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true)
    (h3 : NodeInvar crypto addr codec st id st.nodes[id]!.get!) (h4 :
      let node := st.nodes[id]!.get!
      data ∈ node.voters
      →
      EphemeralVoteImplementation.voterIDs (node.voters.get! data) ⊆
        node.votes.keys ∧
      Partition.count (voterPartition st.nodes.length (node.voters.get! data)) =
        (node.voters.get! data).length ∧
      NodeVotersInvar crypto st data (node.voters.get! data)) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let node' := st'.nodes[id]!.get!
    data ∈ node'.voters
    →
    EphemeralVoteImplementation.voterIDs (node'.voters.get! data) ⊆
      node'.votes.keys ∧
    Partition.count (voterPartition st'.nodes.length (node'.voters.get! data)) =
      (node'.voters.get! data).length ∧
    NodeVotersInvar crypto st' data (node'.voters.get! data) := by
  intro st' node' hmem
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  obtain ⟨-, hsz, -, -, -, -, -, -, -, hdir⟩ := h3
  set node := st.nodes[id]!.get! with hnode
  rcases nextNode_at crypto (addr := addr) codec st tr
      id with heq | ⟨ctx, l, htr, -, -, hok, heq⟩
  · have hn : node' = node := by simp only [node', st', heq, hnode]
    rw [hn] at hmem ⊢
    obtain ⟨a, b, c⟩ := h4 hmem
    exact
        ⟨a, by rw [hlen]; exact b, invBVotersInvarMono crypto (addr := addr) codec st tr _ _ c⟩
  · have hn : node' = (EphemeralVoteImplementation.handleHelper codec node
        (stepRt crypto st tr id ctx)).1 := by
      simp only [node', st', heq, Option.get!_some, hnode]
    have hverify := (stepRt_node crypto (addr := addr) st tr id ctx hdir hsz).2
    cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
    case true =>
      rw [hn, handle_retire codec node _ hr] at hmem
      simp [EphemeralVoteImplementation.init, Dafny.Map.empty] at hmem
    rcases handle_votes codec node (stepRt crypto st tr id ctx)
        hr with ⟨e1, e2, -⟩ |
      ⟨emsg, esigs, src, d0, proof, val, -, -, hsrc, hsrcl, -, -,
          hver, -, e1, e2, -⟩
    · rw [hn, e2] at hmem
      rw [hn, e1, e2]
      obtain ⟨a, b, c⟩ := h4 hmem
      exact
          ⟨a, by rw [hlen]; exact b, invBVotersInvarMono crypto (addr := addr)
                  codec st tr _ _ c⟩
    · rw [hn, e2] at hmem
      rw [hn, e1, e2, Dafny.Map.get!_insert, Dafny.Map.keys_insert]
      rw [invBDiteGet] at *
      have hsub' : ∀ x, x ∈ node.votes.keys →
          x ∈ Insert.insert src node.votes.keys :=
        fun x hx => Finset.mem_insert_of_mem hx
      by_cases hd : data = d0
      · subst hd
        simp only [↓reduceIte]
        have hold :
            EphemeralVoteImplementation.voterIDs (node.voters.get! data) ⊆
            node.votes.keys ∧ Partition.count
              (voterPartition st.nodes.length (node.voters.get! data)) =
              (node.voters.get! data).length ∧
            NodeVotersInvar crypto st data (node.voters.get! data) := by
          by_cases hm : data ∈ node.voters
          · exact h4 hm
          · have : node.voters.get! data = [] := by
              simp [Dafny.Map.get!, (Dafny.Map.get?_eq_none_iff _ _).2 hm]; rfl
            rw [this]
            refine ⟨fun x hx => by
              simp [EphemeralVoteImplementation.voterIDs,
                    Dafny.Set.mem_ofFn] at hx, invBVPNil _, ?_⟩
            intro i hi; simp at hi
        obtain ⟨a, b, c⟩ := hold
        have hsrcn : src ∉ EphemeralVoteImplementation.voterIDs
            (node.voters.get! data) := fun hx => hsrc (by simpa using a hx)
        refine ⟨?_, ?_, ?_⟩
        · rw [voter_set_union]
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact hsub' x (a hx)
          · simp [EphemeralVoteImplementation.voterIDs] at hx
            rw [hx]; exact Finset.mem_insert_self _ _
        · rw [hlen, increment_voterPartition _ _ _ _ hsrcn
              (by rw [← hsz]; exact hsrcl), b]
          simp
        · intro i hi
          have hi' : i < (node.voters.get! data).length + 1 := by simpa using hi
          by_cases hil : i < (node.voters.get! data).length
          · obtain ⟨c1, c2⟩ := c i hil
            have hx : (node.voters.get! data ++ [(src, esigs[0]!)])[i]! =
                (node.voters.get! data)[i]! := by
              rw [getElem!_pos _ i (by simpa using hi'), getElem!_pos _ i hil,
                List.getElem_append_left hil]
            refine ⟨?_, ?_⟩
            · rw [hx, (next_honest crypto (addr := addr) codec st tr).1]
              exact invBVerifyMono crypto _ _ _
                  (invBSigned crypto (addr := addr) codec st tr) _ _ _ c1
            · rw [hx, hlen]; exact c2
          · have hie : i = (node.voters.get! data).length := by omega
            have hx : (node.voters.get! data ++ [(src, esigs[0]!)])[i]! =
                (src, esigs[0]!) := by
              rw [getElem!_pos _ i (by simpa using hi')]; simp [hie]
            refine ⟨?_, ?_⟩
            · rw [hx, (next_honest crypto (addr := addr) codec st tr).1]
              rw [hverify, EnumeratedNetwork.nodeVerify_eq_true_iff] at hver
              exact invBVerifyMono crypto _ _ _
                  (invBSigned crypto (addr := addr) codec st tr) _ _ _ hver.2
            · rw [hx, hlen, ← hsz]; exact hsrcl
      · simp only [hd, ↓reduceIte]
        have hm : data ∈ node.voters := by simpa [hd] using hmem
        obtain ⟨a, b, c⟩ := h4 hm
        exact ⟨fun x hx => hsub' x (a hx), by rw [hlen]; exact b,
          invBVotersInvarMono crypto (addr := addr) codec st tr _ _ c⟩

theorem reachable_sendProofInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : SendProofInvar st.nodes)
    (h2 : match tr with
      | .local_ _ ctx .interrupt => ¬ ctx.retire () = true →
          AbstractEphemeralVote.ValidSendContext crypto.hash ctx
      | _ => True) :
    SendProofInvar (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st
          tr).nodes := by
  intro i ⟨hi, hs⟩
  rw [next_length] at hi
  rw [next_is_some] at hs
  have hold := h1 i ⟨hi, hs⟩
  rcases nextNode_at crypto (addr := addr) codec st tr i with h | ⟨ctx, l, htr, _, _, _, h⟩
  · rw [h]; exact hold
  · rw [h]
    simp only [SendProofInvarAt, Option.get!_some] at hold ⊢
    intro hsend
    cases hr : (stepRt crypto st tr i ctx).ctx.retire ()
    case true =>
      rw [handle_retire _ _ _ hr] at hsend
      simp [EphemeralVoteImplementation.init] at hsend
    cases hns : st.nodes[i]!.get!.send with
    | some v =>
      rw [handle_vproof _ _ _ hr (hold (by rw [hns]; rfl))]
      exact hold (by rw [hns]; rfl)
    | none =>
      obtain ⟨hevt, val, proof, hint, -, hvp⟩ :=
          handle_new_send codec _ _ hns hsend
      apply hvp
      obtain ⟨-, -, -, hctx, hev⟩ := stepRt_facts crypto st tr i ctx
      rw [hctx] at hint hr ⊢
      rw [hev] at hevt
      subst htr
      cases l with
      | interrupt =>
        simp only at h2
        have h2' := h2 (by simp [hr])
        simp only [AbstractEphemeralVote.ValidSendContext, hint] at h2'
        exact h2'.1
      | timeout t => simp [EnumeratedNetwork.transitionEvent] at hevt
      | message _ _ _ _ => simp [EnumeratedNetwork.transitionEvent] at hevt

theorem invBSchedHandleFields {A N : Type} (s : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition A N) :
    (EnumeratedNetwork.schedHandle s tr).stable = s.stable ∧
      (EnumeratedNetwork.schedHandle s tr).time = s.time ∧
    (EnumeratedNetwork.schedHandle s tr).delay = s.delay ∧
    (EnumeratedNetwork.schedHandle s tr).pendingm ⊆ s.pendingm := by
  unfold EnumeratedNetwork.schedHandle
  split <;> (try split) <;> (try split) <;> simp [Finset.sdiff_subset]

theorem invBStep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    (st.sched.stable = true → st'.sched.stable = true) ∧
      st'.sched.delay = st.sched.delay ∧
    (st'.sched.time = st.sched.time ∨
      (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
        st'.sched.time = st.sched.time + 1)) ∧
    (∀ e ∈ st'.sched.pendingm, e ∈ st.sched.pendingm ∨
      ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
        st.nodes[dest]!.isSome = true ∧ st.sched.stable = true ∧
        e.created = st.sched.time ∧ e.src = dest ∧
        st'.nodes = st.nodes.set dest
          (some (EphemeralVoteImplementation.handleHelper codec
          st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
        ∃ tx ∈
          (EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
          (stepRt crypto st tr dest ctx)).2,
          ((crypto.directory addr).keyOfAddress? tx.dest).bind crypto.members.rank? =
            some e.dest ∧ e.msg = tx.msg ∧ e.sigs = tx.sigs) := by
  intro st'
  rcases nextState_step crypto (addr := addr) codec st
      tr with ⟨-, hs⟩ | ⟨dest, ctx, l, htr, hd, hsome, hok, hn, hs⟩
  · have hs' : st'.sched = _ := hs
    clear_value st'
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g
      · simp only at hs'
        rw [hs']
        split <;> simp
      · simp only at hs'
        rw [hs']
        split
        next hok =>
          simp only [EnumeratedNetwork.TransitionOk] at hok
          simp [hok trivial]
        · simp
      · simp only at hs'
        rw [hs']
        simp
    · cases l <;> simp only at hs' <;> rw [hs'] <;>
                                simp [invBSchedHandleFields] <;>
        first
          | exact fun e he => Or.inl he
          | exact fun e he =>
              Or.inl ((invBSchedHandleFields st.sched _).2.2.2 he)
  · have hs' : st'.sched = _ := hs
    have hn' : st'.nodes = _ := hn
    rw [hs']
    obtain ⟨f1, f2, f3, f4⟩ := invBSchedHandleFields st.sched tr
    unfold EnumeratedNetwork.schedTransmit
    split
    next hst =>
      simp only [f2, f3, true_and]
      refine ⟨fun _ => hst, by simp, ?_⟩
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact Or.inl (f4 he)
      · right
        obtain ⟨tx, htx, td, htd, rfl⟩ := (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).1 he
        refine ⟨dest, ctx, l, htr, hd, hsome, by rw [← f1]; exact hst, rfl, rfl,
                                                  hn',
          tx, htx, htd, rfl, rfl⟩
    · simp only [f1, f3, true_and]
      refine ⟨fun h => ?_, Or.inl f2, fun e he => Or.inl (f4 he)⟩
      rename_i hst; rw [f1] at hst; exact absurd h hst

theorem invBInv (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h : Codec.Invertible codec) (m : EphemeralVoteImplementation.Message) :
    codec.dec (codec.enc m) = some m := by
  simpa [Codec.invertibleFor] using h m

theorem reachable_pendingMessageInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st) (h3 : PendingMessageInvar codec st evt)
    (hcs : SendCtxStep crypto.hash st tr) :
    PendingMessageInvar codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) evt := by
  obtain ⟨hstab, hdel, htime, hpend⟩ := invBStep crypto (addr := addr) codec st tr
  have hlen := next_length (addr := addr) crypto codec st tr
  have hiss := next_is_some (addr := addr) crypto codec st tr
  set st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
    with hst'
  intro hin
  rcases hpend evt hin with hold |
    ⟨dest, ctx, l, htr, hd, hsome, hstable, hcr, hsrc, hn', tx, htx,
        edest, emsg, esigs⟩
  · obtain ⟨a, b, c, d⟩ := h3 hold
    refine ⟨hstab a, ?_, ?_, ?_⟩
    · rcases htime with ht | ⟨_, _, ht⟩ <;> rw [ht] <;> omega
    · intro hd; rw [hlen] at hd
      rcases htime with ht | ⟨-, htick, ht⟩
      · rw [ht, hdel]; exact c hd
      · rw [ht, hdel]
        have : st.sched.time ≤ evt.created + st.sched.delay :=
            htick.1 evt ⟨hold, hd⟩
        exact Nat.succ_le_succ this
    · intro hs; rw [hlen, hiss] at hs
      exact d hs
  · have ht : st'.sched.time = st.sched.time := by
      rcases htime with ht | ⟨htk, -, -⟩
      · exact ht
      · rw [htr] at htk; cases htk
    refine ⟨hstab hstable, by rw [ht, hcr], fun _ => by
      rw [ht, hcr, hdel]; exact Nat.le_succ_of_le (Nat.le_add_right _ _), ?_⟩
    intro _
    set node := st.nodes[dest]!.get! with hnode
    set n' := (EphemeralVoteImplementation.handleHelper codec node
      (stepRt crypto st tr dest ctx)) with hn
    have hid : node.params.id = dest := (h2 dest ⟨hd, hsome⟩).2.2.1
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rw [emsg, esigs, hsrc]
    rcases handle_buffer codec node _ (hintStep_of crypto hcs htr hd hsome) f1 f2 f3 tx
        htx with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · rw [hid] at b3
      rcases b3 with b3 | ⟨v1, b3⟩
      · rw [b3, invBInv codec h1]
        exact ⟨rfl, id, False.elim⟩
      · rw [b3, invBInv codec h1]
        exact ⟨rfl, id, False.elim⟩
    · rw [hid] at b1
      rw [b1, invBInv codec h1]
      exact ⟨rfl, id, fun _ => ⟨rfl, b2⟩⟩

theorem invBSchedTransmitSigned {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (s : EnumeratedNetwork.Schedule)
    (buf : Buffer) (src : Nat) : (EnumeratedNetwork.schedTransmit crypto addr s buf src).signed =
      s.signed ∪ EnumeratedNetwork.sealMessages buf src := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> rfl

theorem invBSignedNew {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (env : EnumeratedNetwork.Envelope) (he : env ∈ (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st tr).sched.signed) : env ∈ st.sched.signed ∨
      ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
        st.nodes[dest]!.isSome = true ∧ (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes =
            st.nodes.set dest
            (some (EphemeralVoteImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
        env ∈ EnumeratedNetwork.sealMessages
            (EphemeralVoteImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).2 dest := by
  rcases nextState_step crypto (addr := addr) codec st
      tr with ⟨-, hs⟩ | ⟨dest, ctx, l, htr, hd, hsome, -, hn, hs⟩
  · left
    rw [hs] at he
    rcases tr with g | ⟨_, _, l⟩
    · cases g <;> simp only at he <;> (try split at he) <;> exact he
    · cases l <;> simp only [invBSchedHandleSigned] at he <;> exact he
  · rw [hs, invBSchedTransmitSigned, invBSchedHandleSigned] at he
    rcases Finset.mem_union.1 he with h | h
    · exact Or.inl h
    · exact Or.inr ⟨dest, ctx, l, htr, hd, hsome, hn, h⟩

theorem invBInterpretParams {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :
    interpretParams (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st tr).nodes = interpretParams st.nodes := by
  have hlen := next_length (addr := addr) crypto codec st tr
  have hiss := next_is_some (addr := addr) crypto codec st tr
  have hhon := (next_honest (addr := addr) crypto codec st tr).2
  have hp := fun i => nextNode_params (addr := addr) crypto codec st tr i
  simp only [interpretParams, hhon, hlen, hiss, hp]

theorem invBNodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hN : NodesInvar crypto addr codec st) (hcs : SendCtxStep crypto.hash st tr) (id : Nat)
    (hid : id < (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr).nodes.length ∧
      (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec)
      st tr).nodes[id]!.isSome = true) : NodeInvar crypto addr codec
      (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) id
      (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec)
        st tr).nodes[id]!.get! := by
  have hlen := next_length (addr := addr) crypto codec st tr
  have hiss := next_is_some (addr := addr) crypto codec st tr
  have hsig := invBSigned (addr := addr) crypto codec st tr
  have hpar := invBInterpretParams (addr := addr) crypto codec st tr
  have m1 := nextNode_params (addr := addr) crypto codec st tr id
  have hcoll := fun data => reachable_nodeVotersCollectionInvar (addr := addr) crypto codec
      [] st tr id data
  rw [hlen, hiss] at hid
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, idig, i9⟩ := hN id hid
  have hcoll' := fun data => hcoll data hid.1 hid.2 (hN id hid) (i8 data)
  have hnstep := nextNode_at (addr := addr) crypto codec st tr id
  have hstep := nextState_step (addr := addr) crypto codec st tr
  set st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
    with hst'
  set node := st.nodes[id]!.get! with hnode
  have hdig : EphemeralVoteImplementation.DigOk crypto.hash codec
      st'.nodes[id]!.get! := by
    rcases hnstep with heq | ⟨ctx, l, htr0, hd0, hs0, -, heq⟩
    · have hn : st'.nodes[id]!.get! = node := by rw [heq]
      rw [hn]; exact idig
    · have hn : st'.nodes[id]!.get! =
          (EphemeralVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn]
      exact EphemeralVoteImplementation.handleHelper_digOk codec node _
        (hintStep_of crypto hcs htr0 hd0 hs0) idig
  refine ⟨by rw [m1, hpar]; exact i1, by rw [m1, hlen]; exact i2, by rw [m1];
                                                                      exact i3,
    ?_, ?_, ?_, ?_, hcoll', hdig, by rw [m1]; exact i9⟩
  rotate_left 2
  ·
    intro hs'
    rcases hstep with ⟨hn, -⟩ | ⟨dest, ctx, l, htr, hd, hsome, -, hn, hsch⟩
    · have : st'.nodes[id]!.get! = node := by rw [hn]
      rw [this] at hs' ⊢; exact hsig (i6 hs')
    · by_cases hdi : dest = id
      · subst hdi
        have hget : st'.nodes[dest]!.get! =
            (EphemeralVoteImplementation.handleHelper codec node
            (stepRt crypto st tr dest ctx)).1 := by
          rw [hn, getElem!_pos _ dest (by simpa using hd)]; simp [hnode]
        rw [hget] at hs' ⊢
        have hr := handle_new_send_retire codec node _ hs'
        by_cases hs0 : node.send.isSome = true
        · rw [handle_send _ _ _ hr hs0]; exact hsig (i6 hs0)
        · obtain ⟨-, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
          have f1 := (stepRt_node crypto (addr := addr) st tr dest ctx i9 i2).1
          have hnone : node.send = none := by simpa using hs0
          have htx := handle_new_send_tx codec node _
            (hintStep_of crypto hcs htr hd hsome) f1 le_rfl f2 f3 hnone hs'
              dest (by rw [i2]; exact hd)
          rw [hsch, invBSchedTransmitSigned]
          apply Finset.mem_union_right
          simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion,
              Dafny.Set.mem_ofFn]
          exact ⟨_, htx, 0, by simp, by simp⟩
      · have : st'.nodes[id]!.get! = node := by
          rw [hn]; simp [List.getElem?_set_ne hdi, hnode]
        rw [this] at hs' ⊢; exact hsig (i6 hs')
  ·
    rcases hnstep with heq | ⟨ctx, l, -, -, -, -, heq⟩
    · have hn : st'.nodes[id]!.get! = node := by rw [heq]
      rw [hn]; exact i7
    · have hn : st'.nodes[id]!.get! =
          (EphemeralVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn]
      cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
      case true =>
        rw [handle_retire _ _ _ hr]
        intro s hs; simp [EphemeralVoteImplementation.init, Dafny.Map.empty]
            at hs
      rcases handle_votes codec node (stepRt crypto st tr id ctx)
          hr with ⟨e1, e2, -⟩ |
        ⟨emsg, esigs, src, d0, proof, val, -, -, hsrc, -, -, -, -, -, e1, e2, -⟩
      · rw [e1, e2]; exact i7
      · rw [e1, e2, invBDiteGet]
        intro s hs
        rw [Dafny.Map.mem_insert] at hs
        by_cases hss : s = src
        · subst hss
          simp only [Dafny.Map.get!_insert, ↓reduceIte, Dafny.Map.mem_insert,
              true_or, true_and]
          rw [voter_set_union]
          exact Finset.mem_union_right _
              (by simp [EphemeralVoteImplementation.voterIDs])
        · simp only [Dafny.Map.get!_insert, hss, ↓reduceIte]
          have hs1 : s ∈ node.votes := hs.resolve_left hss
          obtain ⟨a, b⟩ := i7 s hs1
          refine ⟨by rw [Dafny.Map.mem_insert]; exact Or.inr a, ?_⟩
          split
          next hdd =>
            rw [voter_set_union, ← hdd]
            exact Finset.mem_union_left _ b
          · exact b
  ·
    intro hv data hdm
    rcases hnstep with heq | ⟨ctx, l, -, -, -, -, heq⟩
    · have hn : st'.nodes[id]!.get! = node := by rw [heq]
      rw [hn] at hv hdm ⊢; exact i4 hv data hdm
    · have hn : st'.nodes[id]!.get! =
          (EphemeralVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn] at hv hdm ⊢
      have hpar' := handle_params codec node (stepRt crypto st tr id ctx)
      cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
      case true =>
        rw [handle_retire _ _ _ hr] at hdm
        simp [EphemeralVoteImplementation.init, Dafny.Map.empty] at hdm
      have hv0 : node.vproof.isNone = true := by
        cases hh : node.vproof with
        | none => rfl
        | some _ =>
          have := handle_vproof codec node (stepRt crypto st tr id ctx)
              hr (by simp [hh])
          rw [this, hh] at hv; simp at hv
      rcases handle_votes codec node (stepRt crypto st tr id ctx)
          hr with ⟨-, e2, -⟩ |
        ⟨_, _, _, d0, _, _, -, -, -, -, -, -, -, hvp, -, e2, -⟩
      · rw [e2] at hdm ⊢; rw [hpar']; exact i4 hv0 data hdm
      · obtain ⟨-, hns⟩ := hvp hv
        rw [e2] at hdm ⊢; rw [hpar', Dafny.Map.get!_insert]
        split
        · rename_i hdd; subst hdd; exact hns
        next hdd =>
          rw [Dafny.Map.mem_insert] at hdm
          exact i4 hv0 data (hdm.resolve_left hdd)
  ·
    intro hc
    rcases hnstep with heq | ⟨ctx, l, -, -, -, -, heq⟩
    · have hn : st'.nodes[id]!.get! = node := by rw [heq]
      rw [hn] at hc ⊢; exact i5 hc
    · have hn : st'.nodes[id]!.get! =
          (EphemeralVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn] at hc ⊢
      cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
      case true =>
        rw [handle_retire _ _ _ hr] at hc
        simp [EphemeralVoteImplementation.init] at hc
      rcases handle_cert_vproof codec node (stepRt crypto st tr id ctx) hr hc
        with h | h
      · rw [handle_vproof codec node _ hr (i5 h)]; exact i5 h
      · exact h

theorem invBSignedInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hS : SignedEnvelopesInvar crypto codec st) (hret : ¬ CRetiring st tr)
    (hcs : SendCtxStep crypto.hash st tr) :
    SignedEnvelopesInvar crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  have hlen := next_length (addr := addr) crypto codec st tr
  have hiss := next_is_some (addr := addr) crypto codec st tr
  intro env ⟨he, hsrc, hsome⟩
  rw [hlen] at hsrc; rw [hiss] at hsome
  obtain ⟨-, m2, -, -⟩ :=
      nextNode_mono crypto (addr := addr) codec st tr env.src (not_retiringStep st tr hret _)
  rcases invBSignedNew crypto (addr := addr) codec st tr env he with hold |
    ⟨dest, ctx, l, htr, hd, hsd, hn, hseal⟩
  · obtain ⟨a, b⟩ := hS env ⟨hold, hsrc, hsome⟩
    rw [m2 a]; exact ⟨a, b⟩
  · simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
        at hseal
    obtain ⟨tx, htx, i, hi, rfl⟩ := hseal
    have hget : (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec)
        st tr).nodes[dest]!.get! =
          (EphemeralVoteImplementation.handleHelper codec
          st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1 := by
      rw [hn, getElem!_pos _ dest (by simpa using hd)]; simp
    simp only
    rw [hget]
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rcases handle_buffer codec _ _ (hintStep_of crypto hcs htr hd hsd) f1 f2 f3 tx htx
      with ⟨b1, b2, -⟩ | ⟨-, b2⟩
    · rw [b2] at hi ⊢
      have : i = 0 := by simp at hi; omega
      subst this
      exact ⟨b1, by simp⟩
    · rw [b2] at hi; simp at hi

theorem invBSignedRaw {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (hR : SignedRawsInvar crypto codec st)
    (hcs : SendCtxStep crypto.hash st tr) :
    SignedRawsInvar crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  have hlen := next_length (addr := addr) crypto codec st tr
  have hiss := next_is_some (addr := addr) crypto codec st tr
  intro env ⟨he, hsrc, hsome⟩
  rw [hlen] at hsrc; rw [hiss] at hsome
  rcases invBSignedNew crypto (addr := addr) codec st tr env he with hold |
    ⟨dest, ctx, l, htr, hd, hsd, hn, hseal⟩
  · exact hR env ⟨hold, hsrc, hsome⟩
  · simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
        at hseal
    obtain ⟨tx, htx, i, hi, rfl⟩ := hseal
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rcases handle_buffer codec _ _ (hintStep_of crypto hcs htr hd hsd) f1 f2 f3 tx htx
      with ⟨-, b2, -⟩ | ⟨-, b2⟩
    · simp only [b2] at hi ⊢
      have : i = 0 := by simp at hi; omega
      subst this
      exact ⟨(EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st tr dest ctx)).1.send.get!, by simp⟩
    · rw [b2] at hi; simp at hi

theorem signed_after_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (env : EnumeratedNetwork.Envelope) (h1 : Codec.Invertible codec)
    (hcs : SendCtxStep crypto.hash st tr) (h2 : env ∈
      (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.signed) (h3 : env ∉ st.sched.signed) :
    (match tr with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧ env.src = dest
      | .global _ => False) ∧
    (match tr with
      | .local_ dest ctx _ =>
        let st' := EnumeratedNetwork.nextState crypto
            addr ((EphemeralVoteImplementation.program).handle codec) st tr
        let node := st.nodes[dest]!.get!
        let node' := st'.nodes[dest]!.get!
        ¬ ctx.retire () = true ∧
        node'.send.isSome = true ∧
        env.msg = EphemeralVoteImplementation.voteData crypto.hash codec
          node'.send.get! ∧
        (node.send.isSome = true → node'.send = node.send)
      | .global _ => True) := by
  rcases invBSignedNew crypto (addr := addr) codec st tr env h2 with hold |
    ⟨dest, ctx, l, htr, hd, hsd, hn, hseal⟩
  · exact absurd hold h3
  subst htr
  simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
      at hseal
  obtain ⟨tx, htx, i, hi, rfl⟩ := hseal
  obtain ⟨f1, f2, f3, f5, -⟩ :=
      stepRt_facts crypto st (.local_ dest ctx l) dest ctx
  have hget : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.get! =
        (EphemeralVoteImplementation.handleHelper codec
        st.nodes[dest]!.get!
          (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 := by
    rw [hn, getElem!_pos _ dest (by simpa using hd)]; simp
  cases hr : (stepRt crypto st (.local_ dest ctx l) dest ctx).ctx.retire ()
  case true =>
    rw [handle_retire _ _ _ hr, f3] at htx; simp at htx
  have hr' : ¬ ctx.retire () = true := by rw [← f5, hr]; simp
  refine ⟨⟨hd, hsd, rfl⟩, ?_⟩
  simp only [hget]
  rcases handle_buffer codec _ _ (hintStep_of crypto hcs rfl hd hsd) f1 f2 f3 tx htx
    with ⟨b1, b2, -⟩ | ⟨-, b2⟩
  · simp only [b2] at hi ⊢
    have : i = 0 := by simp at hi; omega
    subst this
    exact ⟨hr', b1, by simp, fun hs => handle_send _ _ _ hr hs⟩
  · rw [b2] at hi; simp at hi

theorem reachable_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hcs : SendCtxStep crypto.hash st tr) :
    Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  obtain ⟨hN, hS, hP, hQ⟩ := h2
  refine ⟨fun id hid => invBNodeInvar crypto (addr := addr) codec st tr hN hcs id hid,
    invBSignedRaw crypto (addr := addr) codec st tr h1 hS hcs,
    fun evt => reachable_pendingMessageInvar crypto (addr := addr) codec st tr evt h1
      hN (hP evt) hcs, ?_⟩
  rw [next_length crypto (addr := addr) codec st tr, (next_honest crypto (addr := addr) codec st tr).2]
  exact hQ

theorem reachable_signedEnvelopesInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedEnvelopesInvar crypto codec st) (h4 : ¬ CRetiring st tr)
    (hcs : SendCtxStep crypto.hash st tr) :
    SignedEnvelopesInvar crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) :=
  invBSignedInvar crypto (addr := addr) codec st tr h3 h4 hcs

theorem chooseVote_spec {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (signed : Finset EnumeratedNetwork.Envelope) (id : NodeID) :
    ((chooseVote crypto codec signed id).isSome = true ↔
      ∃ v : ViewValue,
        ({ src := id, msg := EphemeralVoteImplementation.voteData crypto.hash
            codec v } : EnumeratedNetwork.Envelope) ∈ signed) ∧
    (∀ v, chooseVote crypto codec signed id = some v →
      ({ src := id, msg := EphemeralVoteImplementation.voteData crypto.hash
          codec v } : EnumeratedNetwork.Envelope) ∈ signed) := by
  unfold chooseVote
  split
  next h =>
    refine ⟨by simp [h], fun v hv => ?_⟩
    simp only [Option.some.injEq] at hv
    rw [← hv]; exact Classical.choose_spec h
  next h => exact ⟨by simp [h], fun v hv => by simp at hv⟩

theorem mem_signedBy (st : EphemeralNetwork.State) (id : NodeID)
    (env : EnumeratedNetwork.Envelope) :
    env ∈ signedBy st id ↔ env ∈ st.sched.signed ∧ env.src = id := by
  simp [signedBy]

theorem rawVote_inj (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h : Codec.Invertible codec) (v w : ViewValue)
    (he : codec.enc (.rawVote v) = codec.enc (.rawVote w)) : v = w := by
  have := congrArg codec.dec he
  rw [invBInv codec h, invBInv codec h] at this
  simpa using this

theorem voteData_inj {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (h : Codec.Invertible codec) (v w : ViewValue)
    (he : EphemeralVoteImplementation.voteData crypto.hash codec v =
      EphemeralVoteImplementation.voteData crypto.hash codec w) : v = w := by
  have := congrArg codec.dec he
  simp only [EphemeralVoteImplementation.voteData,
    EphemeralVoteImplementation.voteDataOf, invBInv codec h,
    Option.some.injEq, EphemeralVoteImplementation.Message.rawDigest.injEq]
    at this
  exact EphemeralVoteImplementation.valDigest_inj (fun _ _ e => crypto.hash_injective e) this

theorem signed_sendOf {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (env : EnumeratedNetwork.Envelope) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st) (h3 : SignedRawsInvar crypto codec st)
    (h4 : SignedVotesInvar st) (h5 : env ∈ st.sched.signed)
    (h6 : env.src < st.nodes.length ∧ st.nodes[env.src]!.isSome = true) :
    (sendOf crypto codec st env.src st.nodes[env.src]!.get!).isSome = true ∧
    env.msg = EphemeralVoteImplementation.voteData crypto.hash codec
      (sendOf crypto codec st env.src st.nodes[env.src]!.get!).get! := by
  obtain ⟨hsrc, hsome⟩ := h6
  set id := env.src with hid
  set node := st.nodes[id]!.get! with hnode
  obtain ⟨-, -, -, -, -, i6, -, -⟩ := h2 id ⟨hsrc, hsome⟩
  cases hs : node.send with
  | some x =>
    have hso : sendOf crypto codec st id node = some x := by simp [sendOf, hs]
    rw [hso]
    have h0 := i6 (by rw [hs]; rfl)
    rw [hs] at h0
    have := h4 env ⟨id, EphemeralVoteImplementation.voteData crypto.hash codec x⟩
      ⟨h5, h0, rfl, hsrc, hsome⟩
    exact ⟨rfl, this⟩
  | none =>
    obtain ⟨v0, d3⟩ := h3 env ⟨h5, hsrc, hsome⟩
    have hmem :
        ({ src := id, msg := EphemeralVoteImplementation.voteData crypto.hash
            codec v0 } : EnumeratedNetwork.Envelope) ∈ signedBy st id := by
      rw [mem_signedBy]
      refine ⟨?_, rfl⟩
      have : env =
          ⟨id, EphemeralVoteImplementation.voteData crypto.hash codec v0⟩ := by
        cases env; simp only at d3 hid ⊢; rw [d3, hid]
      rw [← this]; exact h5
    obtain ⟨hc1, hc2⟩ := chooseVote_spec crypto codec (signedBy st id) id
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hc1.2 ⟨v0, hmem⟩)
    have hso : sendOf crypto codec st id node = some v := by simp [sendOf, hs, hv]
    rw [hso]
    have h1' := (mem_signedBy st id _).1 (hc2 v hv)
    exact ⟨rfl, h4 env _ ⟨h5, h1'.1, rfl, hsrc, hsome⟩⟩

theorem sendOf_signed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (id : NodeID) (v : ViewValue)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto addr codec st)
    (h3 : SignedRawsInvar crypto codec st) (h4 : SignedVotesInvar st)
    (h5 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h6 : SignedVote crypto codec st id v) :
    sendOf crypto codec st id st.nodes[id]!.get! = some v := by
  obtain ⟨a, b⟩ := signed_sendOf crypto (addr := addr) codec st
      ⟨id, EphemeralVoteImplementation.voteData crypto.hash codec v⟩
      h1 h2 h3 h4 h6 h5
  simp only at a b
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 a
  rw [hx] at b ⊢
  rw [voteData_inj crypto codec h1 v x b]

theorem sendOf_signedVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID)
    (h : NodeInvar crypto addr codec st id st.nodes[id]!.get!) (x : ViewValue)
    (hx : sendOf crypto codec st id st.nodes[id]!.get! = some x) :
      SignedVote crypto codec st id x := by
  obtain ⟨-, -, -, -, -, i6, -, -⟩ := h
  unfold sendOf at hx
  split at hx
  next hs =>
    have := i6 hs
    rw [hx] at this; exact this
  · exact ((mem_signedBy st id _).1 ((chooseVote_spec crypto codec _ id).2 x hx)).1

theorem durable_send_stable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (id : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (h3 : SignedVotesInvar
      (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr))
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : (sendOf crypto codec st id st.nodes[id]!.get!).isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    sendOf crypto codec st' id st'.nodes[id]!.get! =
      sendOf crypto codec st id st.nodes[id]!.get! := by
  intro st'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h5
  have hni := h2.1 id h4
  have hsv : SignedVote crypto codec st id x :=
      sendOf_signedVote crypto (addr := addr) codec st id hni x hx
  have hsv' : SignedVote crypto codec st' id x := invBSigned crypto (addr := addr) codec st tr hsv
  have h2' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2 hcs
  have h4' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true := by
    rw [next_length crypto (addr := addr) codec st tr, next_is_some crypto (addr := addr) codec st tr]; exact
        h4
  rw [hx]
  exact sendOf_signed crypto (addr := addr) codec st' id x h1 h2'.1 h2'.2.1 h3 h4' hsv'

theorem computeSend_monotonic {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedVotesInvar (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr)) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st'
    (AbstractEphemeralVote.computeSend ast.nodes).isSome = true →
      AbstractEphemeralVote.computeSend ast.nodes =
        AbstractEphemeralVote.computeSend ast'.nodes := by
  intro st' ast ast' hsome
  have hinvert := h1
  have hinv := h2
  have hlen : ast.nodes.length = st.nodes.length :=
      interp_nodes_length crypto codec cparams st
  have hlen' : ast'.nodes.length = st.nodes.length :=
    (interp_nodes_length crypto codec cparams st').trans
      (next_length crypto (addr := addr) codec st tr)
  have hiss : ∀ i : Nat, ast.nodes[i]!.isSome = st.nodes[i]!.isSome :=
    fun i => (interp_nodesAt crypto codec cparams st i).1
  have hiss' : ∀ i : Nat, ast'.nodes[i]!.isSome = st.nodes[i]!.isSome :=
      fun i =>
    ((interp_nodesAt crypto codec cparams st' i).1).trans
        (next_is_some crypto (addr := addr) codec st tr i)
  have hhon : AbstractEphemeralVote.seqHonest ast.nodes =
      AbstractEphemeralVote.seqHonest ast'.nodes :=
    (honestNodes_eq _ _ (hlen.trans hlen'.symm)
        (fun i => (hiss i).trans (hiss' i).symm)).2
  have hsend : ∀ i : Nat, i < st.nodes.length →
      (AbstractEphemeralVote.nodesSends ast.nodes)[i]!.isSome = true →
      (AbstractEphemeralVote.nodesSends ast'.nodes)[i]! =
        (AbstractEphemeralVote.nodesSends ast.nodes)[i]! := by
    intro i hi hs
    rw [nodesSends_at _ i (by omega)] at hs ⊢
    rw [nodesSends_at _ i (by omega)]
    split at hs
    next h1 =>
      have h2 : ast'.nodes[i]!.isSome = true := by rw [hiss']; rwa [hiss] at h1
      have hst : st.nodes[i]!.isSome = true := by rwa [hiss] at h1
      have hga :
          ast.nodes[i]!.get!.send = sendOf crypto codec st i st.nodes[i]!.get! := by
        have := (interp_nodesAt crypto codec cparams st i).2 hst
        exact congrArg (·.send) this
      have hga' : ast'.nodes[i]!.get!.send =
          sendOf crypto codec st' i st'.nodes[i]!.get! := by
        have := (interp_nodesAt crypto codec cparams st' i).2 (by rwa [next_is_some])
        exact congrArg (·.send) this
      rw [ite_eq_left h1, ite_eq_left h2, hga, hga']
      rw [hga] at hs
      exact durable_send_stable crypto (addr := addr) codec cparams st tr hcs i hinvert hinv
          h3 ⟨hi, hst⟩ hs
    · simp at hs
  set sends := AbstractEphemeralVote.nodesSends ast.nodes with hsends
  set hc := Partition.count (AbstractEphemeralVote.seqHonest ast.nodes) with hhc
  set id := SeqUtil.find (SpecLibrary.honestMajorities hc sends) with hid
  have hcs : AbstractEphemeralVote.computeSend ast.nodes =
      if id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true then ast.nodes[id]!.get!.send
      else none := ifHonest_eq_ite_get! _ _ _ _
  have hidl : id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true := by
    by_contra hc'; rw [hcs, ite_eq_right hc'] at hsome; simp at hsome
  have hcs' : AbstractEphemeralVote.computeSend ast.nodes = sends[id]! := by
    rw [hcs, ite_eq_left hidl, hsends, nodesSends_at _ id hidl.1,
        ite_eq_left hidl.2]
  rw [hcs'] at hsome ⊢
  have hmlen : (SpecLibrary.honestMajorities hc sends).length =
      st.nodes.length := by
    simp
        [SpecLibrary.honestMajorities, hsends, AbstractEphemeralVote.nodesSends,
        hlen]
  have hm : (SpecLibrary.honestMajorities hc sends)[id]! = true := by
    rw [getElem!_pos _ id (by omega)]; exact (SeqUtil.find_spec _).2 (by omega)
  have hmaj : Quorum.majority hc
      (Partition.count (SpecLibrary.seqMatch sends sends[id]!)) = true := by
    rw [getElem!_pos _ id (by omega)] at hm
    rw [getElem!_pos sends id
        (by simp [hsends, AbstractEphemeralVote.nodesSends]; omega)]
    simp [SpecLibrary.honestMajorities] at hm
    exact hm.2
  set sends' := AbstractEphemeralVote.nodesSends ast'.nodes with hsends'
  have hid' : sends'[id]! = sends[id]! := hsend id (by omega) hsome
  have hsub : Partition.sub_ (SpecLibrary.seqMatch sends sends[id]!)
      (SpecLibrary.seqMatch sends' sends'[id]!) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [SpecLibrary.seqMatch, hsends, hsends',
                AbstractEphemeralVote.nodesSends,
      hlen, hlen'], fun i h h' hi => ?_⟩
    have hil : i < st.nodes.length := by
      simpa
          [SpecLibrary.seqMatch, hsends, AbstractEphemeralVote.nodesSends, hlen]
          using h
    have hl1 : i < sends.length := by
      simp [hsends, AbstractEphemeralVote.nodesSends]; omega
    have hl2 : i < sends'.length := by
      simp [hsends', AbstractEphemeralVote.nodesSends]; omega
    simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, decide_eq_true_eq,
               Fin.getElem_fin] at hi ⊢
    have e1 : sends[i] = sends[i]! := (getElem!_pos sends i hl1).symm
    have e2 : sends'[i] = sends'[i]! := (getElem!_pos sends' i hl2).symm
    rw [e1] at hi; rw [e2, hid', hsend i hil (by rw [hi]; exact hsome), hi]
  have hmaj' : Quorum.majority hc
      (Partition.count (SpecLibrary.seqMatch sends' sends'[id]!)) = true :=
    Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ hsub) hmaj
  have hm' : (SpecLibrary.honestMajorities
      (Partition.count (AbstractEphemeralVote.seqHonest ast'.nodes))
        sends')[id]! = true := by
    rw [← hhon, ← hhc]
    rw [getElem!_pos _ id (by simp [SpecLibrary.honestMajorities, hsends',
      AbstractEphemeralVote.nodesSends]; omega)]
    have hl' : id < sends'.length := by
      simp [hsends', AbstractEphemeralVote.nodesSends]; omega
    rw [getElem!_pos sends' id hl'] at hmaj' hid'
    simp only [SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
      Bool.and_eq_true, Fin.getElem_fin]
    exact ⟨by rw [hid']; exact hsome, hmaj'⟩
  have hidl' :
      id < ast'.nodes.length := by rw [hlen']; rw [hlen] at hidl; exact hidl.1
  rw [nodesSends_unique ast'.nodes id hidl' hm' (by rw [hid']; exact hsome)]
  exact hid'.symm

theorem signedBy_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (id : NodeID) (h1 : Codec.Invertible codec)
    (h2 :
        ¬ (match (generalizing := false) tr with | .local_ dest _ _ => dest = id | .global _ => False))
      :
    signedBy (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr)
      id = signedBy st id := by
  ext env
  rw [mem_signedBy, mem_signedBy]
  constructor
  · rintro ⟨he, hsrc⟩
    refine ⟨?_, hsrc⟩
    by_contra hn
    have := (signed_after_step crypto (addr := addr) codec st tr env h1 hcs he hn).1
    apply h2
    cases tr with
    | global g => exact this.elim
    | local_ dest ctx l => simp only at this ⊢; rw [← this.2.2, hsrc]
  · rintro ⟨he, hsrc⟩
    exact ⟨invBSigned crypto (addr := addr) codec st tr he, hsrc⟩

theorem signedBy_stepped {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec)
    (h2 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    match tr with
    | .local_ dest _ _ =>
      let st' := EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr
      st'.nodes[dest]!.get!.send.isNone = true →
          signedBy st' dest = signedBy st dest
    | .global _ => True := by
  cases tr with
  | global g => exact h2.elim
  | local_ dest ctx l =>
    intro hnone
    ext env
    rw [mem_signedBy, mem_signedBy]
    constructor
    · rintro ⟨he, hsrc⟩
      refine ⟨?_, hsrc⟩
      by_contra hn
      have := (signed_after_step crypto (addr := addr) codec st _ env h1 hcs he hn).2
      simp only at this
      have h' := this.2.1
      rw [Option.isNone_iff_eq_none] at hnone
      rw [hnone] at h'; simp at h'
    · rintro ⟨he, hsrc⟩
      exact ⟨invBSigned crypto (addr := addr) codec st _ he, hsrc⟩

theorem signedBy_unchanged {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (id : Nat)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hnone : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      tr).nodes[id]!.get!.send.isNone = true) :
    signedBy (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr)
      id = signedBy st id := by
  by_cases hloc :
      (match (generalizing := false) tr with | .local_ dest _ _ => dest = id | .global _ => False)
  · cases tr with
    | global g => exact hloc.elim
    | local_ dest ctx l =>
      simp only at hloc
      subst hloc
      exact signedBy_stepped crypto (addr := addr) codec st (.local_ dest ctx l) hcs h1 hid hnone
  · exact signedBy_other crypto (addr := addr) codec st tr hcs id h1 hloc

theorem reachable_retiredReset {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : RetiredReset crypto codec st)
    (h4 : match tr with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          RetiredOf crypto codec st dest st.nodes[dest]!.get! → ctx.retire () = true
      | .global _ => True) :
    RetiredReset crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  intro id ⟨hi, hs⟩ hret'
  rw [next_length crypto (addr := addr) codec st tr] at hi
  rw [next_is_some crypto (addr := addr) codec st tr] at hs
  have hnone' := hret'.1
  have hsb := signedBy_unchanged crypto (addr := addr) codec st tr hcs h1 id ⟨hi, hs⟩ hnone'
  have hch : (chooseVote crypto codec (signedBy st id) id).isSome = true := by
    rw [← hsb]; exact hret'.2
  rcases nextNode_at crypto (addr := addr) codec st tr
      id with heq | ⟨ctx, l, htr, -, -, hok, heq⟩
  · have hn : (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[id]!.get! = st.nodes[id]!.get! := by rw [heq]
    rw [hn] at hnone' ⊢
    exact h3 id ⟨hi, hs⟩ ⟨hnone', hch⟩
  · have hn : (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[id]!.get! =
          (EphemeralVoteImplementation.handleHelper codec st.nodes[id]!.get!
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp
    rw [hn] at hnone' ⊢
    obtain ⟨-, -, -, f5, -⟩ := stepRt_facts crypto st tr id ctx
    cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
    case true =>
      rw [handle_retire _ _ _ hr]
      exact ⟨rfl, rfl⟩
    have hnr : ¬ RetiredOf crypto codec st id st.nodes[id]!.get! := by
      intro hro
      subst htr
      have := h4 ⟨hi, hs, hro⟩
      rw [f5] at hr; rw [hr] at this; exact absurd this (by simp)
    have hsend : st.nodes[id]!.get!.send.isSome = true := by
      by_contra hc
      exact hnr ⟨by simpa using hc, hch⟩
    rw [handle_send _ _ _ hr hsend] at hnone'
    rw [Option.isNone_iff_eq_none] at hnone'
    rw [hnone'] at hsend; simp at hsend

theorem votes_self_signed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (h2 : Invar crypto addr codec cparams st) (id : Nat)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hv : id ∈ st.nodes[id]!.get!.votes) :
    st.nodes[id]!.get!.send.isSome = true ∨
      RetiredOf crypto codec st id st.nodes[id]!.get! := by
  cases hs : st.nodes[id]!.get!.send with
  | some _ => exact Or.inl rfl
  | none =>
    right
    refine ⟨by rw [hs]; rfl, ?_⟩
    obtain ⟨-, -, -, -, -, -, i7, i8, -⟩ := h2.1 id hid
    obtain ⟨hvm, hvids⟩ := i7 id hv
    set data := (st.nodes[id]!.get!.votes.get! id).1
    have hvinv := (i8 data hvm).2.2
    simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hvids
    obtain ⟨i, hi, hie⟩ := hvids
    have hver := (hvinv i hi).1
    rw [hie] at hver
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
    have henv := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hid.1, by
      rw [getElem!_pos _ id (by simpa [EnumeratedNetwork.honestNodes] using hid.1)]
      simpa [EnumeratedNetwork.honestNodes, getElem!_pos st.nodes id hid.1]
        using hid.2⟩
    obtain ⟨v, hv⟩ := h2.2.1 ⟨id, data⟩ ⟨henv, hid.1, hid.2⟩
    exact (chooseVote_spec crypto codec (signedBy st id) id).1.2
      ⟨v, by rw [mem_signedBy]; exact ⟨by simpa [← hv] using henv, rfl⟩⟩

theorem handle_send_msg
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySignature)
    (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context LazySignature)
    (hr : rt.ctx.retire () = false) {emsg : Runtime.Message}
    {esigs : List Signature} (hevt : rt.evt = .message emsg esigs) :
    (EphemeralVoteImplementation.handleHelper codec node rt).1.send =
      node.send := by
  cases hs : node.send with
  | some _ => exact handle_send codec node rt hr (by simp [hs]) |>.trans hs
  | none =>
    cases hs' : (EphemeralVoteImplementation.handleHelper codec node rt).1.send with
    | none => rfl
    | some _ =>
      have := (handle_new_send codec node rt hs (by simp [hs'])).1
      rw [hevt] at this; cases this

theorem reachable_certQuorumInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hrr : RetiredReset crypto codec st)
    (h3 : CertQuorumInvar crypto codec st) (hcs : SendCtxStep crypto.hash st tr)
    (h4 : match tr with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          RetiredOf crypto codec st dest st.nodes[dest]!.get! → ctx.retire () = true
      | .global _ => True) :
    CertQuorumInvar crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  intro id ⟨hi, hs⟩
  rw [next_length crypto (addr := addr) codec st tr] at hi
  rw [next_is_some crypto (addr := addr) codec st tr] at hs
  rcases nextNode_at crypto (addr := addr) codec st tr
      id with heq | ⟨ctx, l, htr, hd0, hs0, hok, heq⟩
  · have hn : (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).nodes[id]!.get! = st.nodes[id]!.get! := by rw [heq]
    rw [hn]; exact h3 id ⟨hi, hs⟩
  have hn : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      tr).nodes[id]!.get! =
        (EphemeralVoteImplementation.handleHelper codec st.nodes[id]!.get!
        (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp
  rw [hn]
  set node := st.nodes[id]!.get! with hnode
  set rt := stepRt crypto st tr id ctx with hrt
  have hhash : rt.sys.hash = crypto.hash := rfl
  obtain ⟨-, -, -, f5, -⟩ := stepRt_facts crypto st tr id ctx
  cases hr : rt.ctx.retire ()
  case true =>
    rw [handle_retire _ _ _ hr]
    intro data hd; simp [EphemeralVoteImplementation.init, Dafny.Map.empty] at hd
  have hnr : ¬ RetiredOf crypto codec st id node := by
    intro hro
    subst htr
    have := h4 ⟨hi, hs, hro⟩
    rw [f5] at hr; rw [hr] at this; exact absurd this (by simp)
  obtain ⟨-, hsize, hpid, i4, -, -, -, i8, idig, -⟩ := h2.1 id ⟨hi, hs⟩
  have idig' : EphemeralVoteImplementation.DigOk crypto.hash codec
      (EphemeralVoteImplementation.handleHelper codec node rt).1 :=
    EphemeralVoteImplementation.handleHelper_digOk codec node rt
      (hintStep_of crypto hcs htr hd0 hs0) idig
  have hIH := h3 id ⟨hi, hs⟩
  have hpar' := handle_params codec node rt
  intro data hd hidv hsm hpre
  have hvoted : id ∈ node.votes → node.send.isSome = true := fun hv =>
    (votes_self_signed crypto (addr := addr) codec cparams st h2 id ⟨hi, hs⟩ hv).resolve_right hnr
  rcases handle_votes codec node rt hr with ⟨e1, e2, e3⟩ |
    ⟨emsg, esigs, src, d0, proof, val, hevt, -, -, -, -, -, -, hvp, e1, e2, e3⟩
  ·
    rw [e2] at hd hidv hsm
    rw [hpar'] at hsm
    rw [e3]
    have hsm' := hsm
    by_cases hvp0 : node.vproof.isSome = true
    · have hvp' := handle_vproof codec node rt hr hvp0
      by_cases hsd : node.send.isSome = true
      · have hsd' := handle_send codec node rt hr hsd
        apply hIH data hd hidv hsm
        rw [EphemeralVoteImplementation.preimage_congr idig' idig hsd' hvp']
          at hpre
        exact hpre
      · exfalso
        have hm := (i8 data hd).1 hidv
        exact hsd (hvoted ((Dafny.Map.mem_keys _ _).1 hm))
    · exfalso
      exact i4 (by cases h : node.vproof <;> simp_all) data hd hsm
  ·
    have hsend' := handle_send_msg codec node rt hr hevt
    cases hc' : (EphemeralVoteImplementation.handleHelper codec node rt).1.cert
      with
    | some _ => rfl
    | none =>
      exfalso
      obtain ⟨hcn, hq⟩ := e3 (by simp [hc'])
      rw [e2] at hd hidv hsm
      rw [hpar'] at hsm
      rw [Dafny.Map.get!_insert] at hidv hsm
      by_cases hdd : data = d0
      · subst hdd
        simp only [↓reduceIte] at hidv hsm
        rw [invBDiteGet] at hsm
        obtain ⟨hvp0, hpn⟩ := hq (by rw [invBDiteGet]; exact hsm)
        have hvp' := handle_vproof codec node rt hr hvp0
        have : (EphemeralVoteImplementation.preimage crypto.hash codec
            (EphemeralVoteImplementation.handleHelper codec node rt).1
              data) = EphemeralVoteImplementation.preimage crypto.hash codec
              node data :=
          EphemeralVoteImplementation.preimage_congr idig' idig hsend' hvp' data
        rw [this, ← hhash] at hpre
        rw [Option.isNone_iff_eq_none] at hpn
        rw [hpn] at hpre; simp at hpre
      · simp only [hdd, ↓reduceIte] at hidv hsm
        rw [Dafny.Map.mem_insert] at hd
        have hd' := hd.resolve_left hdd
        by_cases hvp0 : node.vproof.isSome = true
        · have hvp' := handle_vproof codec node rt hr hvp0
          have := hIH data hd' hidv hsm (by
            rw [EphemeralVoteImplementation.preimage_congr idig' idig hsend'
              hvp'] at hpre
            exact hpre)
          rw [← hnode] at this
          rw [Option.isNone_iff_eq_none] at hcn
          rw [hcn] at this; simp at this
        · exact i4 (by cases h : node.vproof <;> simp_all) data hd' hsm

theorem reachable_signedVotesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedVotesInvar st)
    (h4 : match tr with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          RetiredOf crypto codec st dest st.nodes[dest]!.get! → ctx.retire () = true
      | .global _ => True) :
    SignedVotesInvar (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) := by
  have key : ∀ envn envo : EnumeratedNetwork.Envelope, envn ∈ (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.signed →
      envn ∉ st.sched.signed →
      envo ∈ (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.signed →
      envo.src = envn.src → envn.msg = envo.msg := by
    intro envn envo hn hnn ho hsrc
    obtain ⟨a, b⟩ := signed_after_step crypto (addr := addr) codec st tr envn h1 hcs hn hnn
    cases tr with
    | global g => exact a.elim
    | local_ dest ctx l =>
      simp only at a b h4
      obtain ⟨hd, hsd, hsn⟩ := a
      obtain ⟨hr, hs', hm, hkeep⟩ := b
      rw [hm]
      by_cases hoo : envo ∈ st.sched.signed
      ·
        obtain ⟨v0, d3⟩ := h2.2.1 envo ⟨hoo, by rw [hsrc, hsn]; exact hd,
          by rw [hsrc, hsn]; exact hsd⟩
        · have hmem : (⟨dest,
              EphemeralVoteImplementation.voteData crypto.hash codec v0⟩ :
              EnumeratedNetwork.Envelope) ∈ signedBy st dest := by
            rw [mem_signedBy]
            refine ⟨?_, rfl⟩
            have : envo =
                ⟨dest, EphemeralVoteImplementation.voteData crypto.hash codec v0⟩ := by
              cases envo; simp only at d3 hsrc ⊢; rw [d3, hsrc, hsn]
            rw [← this]; exact hoo
          have hch :=
              (chooseVote_spec crypto codec (signedBy st dest) dest).1.2 ⟨v0, hmem⟩
          have hsend : st.nodes[dest]!.get!.send.isSome = true := by
            by_contra hc
            exact hr (h4 ⟨hd, hsd, by simpa using hc, hch⟩)
          obtain ⟨-, -, -, -, -, i6, -, -⟩ := h2.1 dest ⟨hd, hsd⟩
          have h0 := i6 hsend
          rw [hkeep hsend]
          exact (h3 envo _ ⟨hoo, h0, by rw [hsrc, hsn], by rw [hsrc, hsn]; exact
                                                            hd,
            by rw [hsrc, hsn]; exact hsd⟩).symm
      · obtain ⟨-, b'⟩ := signed_after_step crypto (addr := addr) codec st _ envo h1 hcs ho hoo
        simp only at b'
        exact b'.2.2.1.symm
  intro env1 env2 ⟨he1, he2, hsrc, hl, hsm⟩
  rw [next_length crypto (addr := addr) codec st tr] at hl
  rw [next_is_some crypto (addr := addr) codec st tr] at hsm
  by_cases ho1 : env1 ∈ st.sched.signed
  · by_cases ho2 : env2 ∈ st.sched.signed
    · exact h3 env1 env2 ⟨ho1, ho2, hsrc, hl, hsm⟩
    · exact (key env2 env1 he2 ho2 he1 hsrc).symm
  · exact key env1 env2 he1 ho1 he2 hsrc.symm

theorem reachable_pendingVoteInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st) (h3 : PendingVoteInvar crypto codec st evt)
    (h4 : ¬ CRetiring st tr) (hcs : SendCtxStep crypto.hash st tr) : PendingVoteInvar crypto codec (EnumeratedNetwork.nextState crypto
          addr ((EphemeralVoteImplementation.program).handle codec) st tr) evt := by
  obtain ⟨-, -, -, hpend⟩ := invBStep crypto (addr := addr) codec st tr
  have hlen := next_length (addr := addr) crypto codec st tr
  have hiss := next_is_some (addr := addr) crypto codec st tr
  set st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
    with hst'
  intro ⟨hin, hsl, hss, hdl, hds, hdec⟩
  rw [hlen] at hsl hdl; rw [hiss] at hss hds
  rcases hpend evt hin with hold |
    ⟨dest, ctx, l, htr, hd, hsome, hstable, hcr, hsrc, hn', tx, htx,
        edest, emsg, esigs⟩
  · obtain ⟨-, m2, m3, -⟩ :=
        nextNode_mono crypto (addr := addr) codec st tr evt.src (not_retiringStep st tr h4 _)
    intro hv
    obtain ⟨s1, s2, s3⟩ := h3 ⟨hold, hsl, hss, hdl, hds, hdec⟩ hv
    refine ⟨by rw [m2 s1]; exact s1, ?_, by rw [m2 s1]; exact s3⟩
    rcases s2 with s2 | ⟨v1, v2⟩
    · left; rw [m2 s1]; exact s2
    · right; rw [m2 s1, m3 v1]; exact ⟨v1, v2⟩
  · set node := st.nodes[dest]!.get! with hnode
    set n' := (EphemeralVoteImplementation.handleHelper codec node
      (stepRt crypto st tr dest ctx)) with hn
    have hget : st'.nodes[evt.src]!.get! = n'.1 := by
      rw [hn', hsrc, getElem!_pos _ dest (by simpa using hd)]; simp
    have hid : node.params.id = dest := (h2 dest ⟨hd, hsome⟩).2.2.1
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rw [hget, emsg, esigs, hsrc]
    rcases handle_buffer codec node _ (hintStep_of crypto hcs htr hd hsome) f1 f2 f3 tx
        htx with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · rw [hid] at b3
      rcases b3 with b3 | ⟨v1, b3⟩
      · rw [b3]; exact fun _ => ⟨b1, Or.inl rfl, b2⟩
      · rw [b3]; exact fun _ => ⟨b1, Or.inr ⟨v1, rfl⟩, b2⟩
    · rw [hid] at b1
      rw [b1, invBInv codec h1]
      exact False.elim

theorem nextState_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).nodes
      = st.nodes.set dest (some (EphemeralVoteImplementation.handleHelper codec
          st.nodes[dest]!.get!
            (stepRt crypto st (.local_ dest ctx l) dest ctx)).1) ∧
    (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).sched = EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (EphemeralVoteImplementation.handleHelper codec st.nodes[dest]!.get!
              (stepRt crypto st (.local_ dest ctx l) dest ctx)).2 dest := by
  constructor
  · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
        Option.get_eq_get!]
    rfl
  · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
        Option.get_eq_get!]
    rfl

theorem retiringStep_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (dest : Nat) (ctx : EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h1 : Codec.Invertible codec)
    (hr : CRetiring st (.local_ dest ctx l))
    (hd : dest < st.nodes.length) (hsd : st.nodes[dest]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      (.local_ dest ctx l)
    st'.nodes[dest]!.get! =
      EphemeralVoteImplementation.init st.nodes[dest]!.get!.params ∧
    st'.sched.signed = st.sched.signed ∧
    signedBy st' dest = signedBy st dest := by
  intro st'
  obtain ⟨hr, ht⟩ := hr
  have hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) :=
      ⟨hd, hsd, by cases l <;> simp_all⟩
  obtain ⟨hn, hs⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
  obtain ⟨-, -, f3, f5, -⟩ :=
      stepRt_facts crypto st (.local_ dest ctx l) dest ctx
  have hr' : (stepRt crypto st (.local_ dest ctx l) dest ctx).ctx.retire () =
      true := by rw [f5]; exact hr
  have hnode : st'.nodes[dest]!.get! =
      EphemeralVoteImplementation.init st.nodes[dest]!.get!.params := by
    simp only [st', hn, handle_retire _ _ _ hr']
    rw [getElem!_pos _ dest (by simpa using hd)]; simp
  refine ⟨hnode, ?_, ?_⟩
  · simp only [st', hs, handle_retire _ _ _ hr', f3, invBSchedTransmitSigned,
      invBSchedHandleSigned]
    simp [EnumeratedNetwork.sealMessages]
  · exact signedBy_unchanged crypto (addr := addr) codec st _
      (by cases l <;> first | trivial | exact fun _ _ h => absurd hr h) h1 dest ⟨hd, hsd⟩
      (by rw [hnode]; rfl)

theorem retiring_deadline_none {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : CRetiring st tr)
    (h4 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    (interpretDeadline crypto codec cparams (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr)).isNone = true := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨hd, hsd⟩ := h4
    obtain ⟨hnode, -, -⟩ :=
        retiringStep_facts crypto (addr := addr) codec st dest ctx l h1 h3 hd hsd
    set st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      (.local_ dest ctx l) with hst'
    have hd' : dest < st'.nodes.length := by rw [next_length]; exact hd
    have hsd' :
        st'.nodes[dest]!.isSome = true := by rw [next_is_some]; exact hsd
    simp only [interpretDeadline]
    split_ifs with c1 c2 c3 <;> try rfl
    · exfalso
      obtain ⟨hstab, hs0, hun⟩ := c3
      cases hch : chooseVote crypto codec (signedBy st' dest) dest with
      | some v =>
        have hmem :=
            (mem_signedBy st' dest _).1 ((chooseVote_spec crypto codec _ dest).2 v hch)
        have := hstab.2.1 _ ⟨hmem.1, hd', hsd'⟩
        rw [hnode] at this
        simp [EphemeralVoteImplementation.init] at this
      | none =>
        have := (forall_honestNode_iff_get! _ dest _).1 (hun dest)
            ⟨by rw [interp_nodes_length]; exact hd', by
          rw [(interp_nodesAt crypto codec cparams st' dest).1]; exact hsd'⟩
        rw [(interp_nodesAt crypto codec cparams st' dest).2 hsd'] at this
        simp only [interpretNodeHelper, sendOf, hnode,
          EphemeralVoteImplementation.init,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hch] at this
        rw [← this] at hs0; simp at hs0

end EphemeralRemoveNetwork
