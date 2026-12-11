import Lib4H.RelayedVote.Interpretation
import Framework.Std.Lemmas
import Framework.Netaux.NetworkSimplificationProof

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RelayedRemoveNetwork

theorem seqMatch_sub_honest (nodes : List (Option AbstractRelayedVote.Node))
    (v : Option ViewValue) (hv : v.isSome = true) : Partition.sub_
      (SpecLibrary.seqMatch (AbstractRelayedVote.nodesSends nodes) v)
      (AbstractRelayedVote.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, AbstractRelayedVote.nodesSends,
    AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes],
        fun i h h' hi => ?_⟩
  simp [SpecLibrary.seqMatch, AbstractRelayedVote.nodesSends] at hi
  simp only [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map]
  split at hi
  · simpa using ‹_›
  · subst hi; simp at hv

theorem nodesSends_unique (nodes : List (Option AbstractRelayedVote.Node))
    (j : NodeID) (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractRelayedVote.seqHonest nodes))
      (AbstractRelayedVote.nodesSends nodes))[j]! = true)
    (h3 : (AbstractRelayedVote.nodesSends nodes)[j]!.isSome = true) :
    AbstractRelayedVote.computeSend nodes =
      (AbstractRelayedVote.nodesSends nodes)[j]! := by
  unfold NodeID at *
  set hpart := AbstractRelayedVote.seqHonest nodes with hhpart
  set sends := AbstractRelayedVote.nodesSends nodes with hsends
  set hm := SpecLibrary.honestMajorities (Partition.count hpart) sends with hhm
  have hlen : sends.length =
      nodes.length := by simp [hsends, AbstractRelayedVote.nodesSends]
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
  simp only [hsends, AbstractRelayedVote.nodesSends, Dafny.Seq.getElem_gen]
      at hsk' ⊢
  have hnk : nodes[k].isSome = true := by
    by_contra hc; simp [hc] at hsk'
  simp only [AbstractRelayedVote.computeSend, ← hhpart, ← hsends, ← hhm, ← hk]
  rw [ifHonest_eq_ite_get!, getElem!_pos nodes k hkl]
  simp [hkl, hnk]

noncomputable def stepRt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (dest : Nat) (ctx : RelayedVoteAPI.Context) :
    NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature :=
  Runtime.Input.atNodes st.nodes[dest]!.get!.params.dir
    { sys := EnumeratedNetwork.procedures crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
      env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }

theorem nextState_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    ((EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr).nodes
        = st.nodes ∧ (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr).sched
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
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr).nodes =
            st.nodes.set dest
            (some (RelayedVoteImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr).sched
        = EnumeratedNetwork.schedTransmit crypto addr
            (EnumeratedNetwork.schedHandle st.sched tr)
            (RelayedVoteImplementation.handleHelper codec
              st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).2 dest) := by
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · left
      cases g <;> simp [EnumeratedNetwork.nextState, hok]
    · right
      have hok' := hok
      simp only [EnumeratedNetwork.TransitionOk] at hok'
      refine ⟨dest, ctx, l, rfl, hok'.1, hok'.2.1, hok, ?_, ?_⟩
      · simp only
          [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
            Option.get_eq_get!]
        rfl
      · simp only
          [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
            Option.get_eq_get!]
        rfl
  · left
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp [EnumeratedNetwork.nextState, hok]
    · cases l <;> simp [EnumeratedNetwork.nextState, hok]
theorem transmitAdds_nodeTransmit (d : Runtime.Directory.Indexed) :
    TransmitAdds (EnumeratedNetwork.nodeTransmit d) := by
  intro buf i msg sigs
  simp only [EnumeratedNetwork.nodeTransmit]
  split <;> simp [EnumeratedNetwork.transmit]

theorem transmitAll_mem {k : Runtime.Directory.Indexed} (e : Buffer)
    (msg : Runtime.Message)
    (sigs : List LazySignature) (n : Nat) (i : Nat) (hi : i < n)
    (hk : n ≤ k.size) :
    ({ dest := k.address! i, msg := msg, sigs := sigs } :
        EnumeratedNetwork.Transmission) ∈
      RuntimeLibrary.transmitAll (EnumeratedNetwork.nodeTransmit k) e msg sigs
        n := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    rw [transmitAll_succ]
    by_cases h : i < n
    · exact ih _ h (by omega)
    · have : i = n := by omega
      subst this
      rw [transmitAll_union_of (transmitAdds_nodeTransmit k)]
      simp [EnumeratedNetwork.nodeTransmit, EnumeratedNetwork.transmit,
        show i < k.size by omega]

section ActiveFacts
open RelayedVoteImplementation

variable (codec : Codec.Bytes Message) (node : Node LazySignature)
  (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)

theorem active_params : (handleActive codec node rt).1.params =
    node.params := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, apply_ite Prod.fst,
                                               apply_ite Node.params, ite_self]
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨votedata, voters, proof⟩)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
                                           apply_ite Node.params, ite_self]
    · simp only [handleActive, hm]; split <;>
          simp only [apply_ite Prod.fst, ite_self]
    · simp only [handleActive, hm]
      split_ifs <;> (try split) <;> rfl

theorem active_send (h : node.send.isSome = true) :
    (handleActive codec node rt).1.send = node.send := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, h, ↓reduceIte, apply_ite Prod.fst,
                                               apply_ite Node.send, ite_self]
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨votedata, voters, proof⟩)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
                                           apply_ite Node.send, ite_self]
    · simp only [handleActive, hm]; split <;>
          simp only [apply_ite Prod.fst, ite_self]
    · simp only [handleActive, hm]
      split_ifs <;> (try split) <;> rfl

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
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨votedata, voters, proof⟩)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, h, ↓reduceIte, apply_ite Prod.fst,
                                           apply_ite Node.vproof, ite_self]
    · simp only [handleActive, hm]; split <;>
          simp only [apply_ite Prod.fst, ite_self]
    · simp only [handleActive, hm]
      split_ifs <;> (try split) <;> simp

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
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨votedata, voters, proof⟩)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, h', Bool.and_false,
                                           Bool.false_eq_true, ↓reduceIte,
          apply_ite Prod.fst, apply_ite Node.cert, ite_self]
    · simp only [handleActive, hm]; split <;>
          simp only [apply_ite Prod.fst, ite_self]
    · simp only [handleActive, hm, h, ↓reduceIte]

theorem active_new_send (h1 : node.send = none)
    (h2 : (handleActive codec node rt).1.send.isSome = true) :
    rt.evt = .interrupt ∧ ∃ val proof, rt.ctx.interrupt () = .send val proof ∧
      (handleActive codec node rt).1.send = some val ∧
      ((rt.ctx.unseal_ proof ()).isSome = true →
        (handleActive codec node rt).1.vproof.isSome = true) := by
  have hs := active_send codec node rt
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
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨votedata, voters, proof⟩)
    · simp only [handleActive, hm, h1, Option.isSome_none,
          Bool.false_eq_true, false_imp_iff]
    · simp only [handleActive, hm, h1, Option.isSome_none,
          Bool.false_eq_true, false_imp_iff]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
                                           apply_ite Node.send, ite_self, h1,
          Option.isSome_none, Bool.false_eq_true, false_imp_iff]
    · simp only [handleActive, hm]
      split <;> simp [h1]
    · simp only [handleActive, hm]
      split_ifs <;> (try split) <;> simp [h1]

theorem active_votes : ((handleActive codec node rt).1.votes = node.votes ∧
      (handleActive codec node rt).1.voters = node.voters ∧
      (handleActive codec node rt).1.cert = node.cert) ∨
    (∃ emsg esigs src data proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.vote src data proof) ∧ isLeader node = true ∧
      src ∉ node.votes ∧ src < node.params.size ∧ esigs.length = 1 ∧
        codec.dec data = some (.rawVote val) ∧
      rt.sys.verify src data esigs[0]! () = true ∧
      (handleActive codec node rt).1.vproof.isSome = true ∧
      (handleActive codec node rt).1.votes =
        node.votes.insert src (data, esigs[0]!) ∧
      (handleActive codec node rt).1.voters = node.voters.insert data
        ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]) ∧
      ((handleActive codec node rt).1.cert.isNone = true →
        node.cert.isNone = true ∧
        ¬ Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true) ∧
      ((handleActive codec node rt).1.cert.isSome = true →
        node.cert.isNone = true ∧ Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true ∧
        (handleActive codec node rt).1.cert =
          some ({ votedata := data, voters :=
            (if h : data ∈ node.voters then node.voters.get data h else []) ++
              [(src, esigs[0]!)] }, val))) ∨
    (∃ emsg esigs votedata voters proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.certificate votedata voters proof) ∧
      node.cert = none ∧
      verifyCertificate codec rt.sys.verify node.params.size
        { votedata := votedata, voters := voters } () = some val ∧
      (handleActive codec node rt).1.vproof.isSome = true ∧
      (handleActive codec node rt).1.votes = node.votes ∧
      (handleActive codec node rt).1.voters = node.voters ∧
      (handleActive codec node rt).1.cert =
        some ({ votedata := votedata, voters := voters }, val)) := by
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
      | retry =>
        left; simp only [handleActive, hd]; split <;> (try split_ifs) <;> simp
      | certificate votedata voters proof =>
        generalize hO : (handleActive codec node
            ⟨sys, env, ctx, .message emsg esigs⟩).1 = O
        simp only [handleActive, hd] at hO
        split_ifs at hO <;> (try split at hO) <;> subst hO
        all_goals first
          | (left; simp; done)
          | (right; right
             refine ⟨emsg, esigs, votedata, voters, proof, _, rfl, hd,
               by simp_all, by assumption, by simp_all, rfl, rfl, rfl⟩)
      | vote src data proof =>
        by_cases c0 : (!isLeader node) = true
        · left; simp only [handleActive, hd, c0, ↓reduceIte]; simp
        have c0' : isLeader node = true := by simpa using c0
        by_cases c1 : src ∈ node.votes
        · left; simp [handleActive, hd, c0', c1]
        by_cases c2 : src ≥ node.params.size
        · left; simp [handleActive, hd, c0', c1, c2]
        by_cases c3 : esigs.length ≠ 1
        · left; simp [handleActive, hd, c0', c1, c2, c3]
        by_cases c4 : node.vproof.isNone = true
        · left; simp only [handleActive, hd, c0', c1, c2, c3, c4]; simp
        by_cases c5 : node.cert.isSome = true
        · left; simp [handleActive, hd, c0', c1, c2, c3, c4, c5]
        cases hv : codec.dec data with
        | none => left; simp [handleActive, hd, c0', c1, c2, c3, c4, c5, hv]
        | some m' =>
          cases m' with
          | vote => left; simp [handleActive, hd, c0', c1, c2, c3, c4, c5, hv]
          | retry => left; simp [handleActive, hd, c0', c1, c2, c3, c4, c5, hv]
          | certificate =>
            left; simp [handleActive, hd, c0', c1, c2, c3, c4, c5, hv]
          | rawVote val =>
            have c2' : src < node.params.size := by unfold NodeID at *; omega
            have c3' : esigs.length = 1 := by simpa using c3
            have c5' : node.cert = none := by simpa using c5
            generalize hO : (handleActive codec node
                ⟨sys, env, ctx, .message emsg esigs⟩).1 = O
            simp only [handleActive, hd, c0', c1, c2, c3, c4, c5, hv,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              apply_ite Prod.fst] at hO
            split_ifs at hO <;> subst hO
            all_goals first
              | (left; simp; done)
              | (right; left
                 refine ⟨emsg, esigs, src, data, proof, val, rfl, hd, c0', c1,
                     c2', c3', hv, ?_⟩
                 simp_all)

theorem active_buffer
    (ht : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (hs : rt.sys.sign = EnumeratedNetwork.sign)
    (he : rt.env = ∅) (tx : EnumeratedNetwork.Transmission)
    (htx : tx ∈ (handleActive codec node rt).2) :
    ((handleActive codec node rt).1.send.isSome = true ∧ tx.sigs =
        [codec.enc (.rawVote (handleActive codec node rt).1.send.get!)] ∧
      (tx.msg = codec.enc (.vote node.params.id
          (codec.enc (.rawVote (handleActive codec node rt).1.send.get!))
            none) ∨ ((handleActive codec node rt).1.vproof.isSome = true ∧
          tx.msg = codec.enc (.vote node.params.id
            (codec.enc (.rawVote (handleActive codec node rt).1.send.get!))
            (some (handleActive codec node rt).1.vproof.get!.1))))) ∨
    (tx.msg = codec.enc (.retry node.params.id) ∧ tx.sigs = []) ∨
    (∃ proof, (handleActive codec node rt).1.cert.isSome = true ∧
      tx.msg = codec.enc (.certificate
        (handleActive codec node rt).1.cert.get!.1.votedata
        (handleActive codec node rt).1.cert.get!.1.voters proof) ∧
      tx.sigs = (if isLeader node = true then [tx.msg] else []) ∧
      ((proof = none ∧ isLeader node = true) ∨
        ((handleActive codec node rt).1.vproof.isSome = true ∧
        proof = some (handleActive codec node rt).1.vproof.get!.1))) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at ht hs he
  subst he
  generalize hP : handleActive codec node ⟨sys, ∅, ctx, evt⟩ = P at htx ⊢
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc :
        ctx.interrupt () with _ | _ | _ <;> simp only [handleActive, hc] at hP
    all_goals (try split_ifs at hP) <;> subst hP
    all_goals simp only [hs, Finset.notMem_empty] at htx
    all_goals (obtain ⟨hm1, hm2⟩ := ht.2 _ _ _ _ htx
               left; simp [hm1, hm2, EnumeratedNetwork.sign])
  · simp only [handleActive] at hP; subst hP; simp at htx
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨votedata, voters, proof⟩)
    · simp only [handleActive, hm] at hP; subst hP; simp at htx
    · simp only [handleActive, hm] at hP; subst hP; simp at htx
    ·
      have hnil : ∀ tx', tx' ∉ (∅ : Buffer) := fun _ h => by simp at h
      by_cases c0 : (!isLeader node) = true
      · simp only [handleActive, hm, c0, ↓reduceIte] at hP; subst hP
        exact absurd htx (hnil _)
      by_cases c1 : src ∈ node.votes
      · simp [handleActive, hm, c0, c1] at hP; subst hP
        exact absurd htx (hnil _)
      by_cases c2 : src ≥ node.params.size
      · simp [handleActive, hm, c0, c1, c2] at hP; subst hP
        exact absurd htx (hnil _)
      by_cases c3 : esigs.length ≠ 1
      · simp [handleActive, hm, c0, c1, c2, c3] at hP; subst hP
        exact absurd htx (hnil _)
      by_cases c4 : node.vproof.isNone = true
      · simp only [handleActive, hm, c0, c1, c2, c3, c4, Bool.false_eq_true,
          ↓reduceIte] at hP
        subst hP
        exact Or.inr (Or.inl (ht.2 _ _ _ _ htx))
      by_cases c5 : node.cert.isSome = true
      · simp [handleActive, hm, c0, c1, c2, c3, c4, c5] at hP; subst hP
        exact absurd htx (hnil _)
      rcases hd : codec.dec data with _ | (val | _ | _ | _)
      all_goals simp only [handleActive, hm, hd, c0, c1, c2, c3, c4, c5,
          Bool.false_eq_true, ↓reduceIte] at hP
      all_goals try (subst hP; exact absurd htx (hnil _))
      split_ifs at hP <;> subst hP <;> simp only at htx
      all_goals first
        | exact absurd htx (hnil _)
        | (rcases mem_transmitAll_of ht.1 ht.2 _ _ _ _ _ htx with
            h | ⟨hm', hsg⟩
           · exact absurd h (hnil _)
           · right; right
             have c0' : isLeader node = true := by simpa using c0
             exact ⟨none, by simp, by simp [hm'], by
               simp [hsg, hm', c0', hs, EnumeratedNetwork.sign],
               Or.inl ⟨rfl, c0'⟩⟩)
    · simp only [handleActive, hm] at hP
      split at hP
      · subst hP
        obtain ⟨hm1, hm2⟩ := ht.2 _ _ _ _ htx
        right; right
        rename_i c vp hc hvp
        exact ⟨some vp.1, by simp [hc], by simp [hc, hm1], by
            rw [hm2, hm1]; split_ifs <;> simp [hs, EnumeratedNetwork.sign],
          Or.inr ⟨by simp [hvp], by simp [hvp]⟩⟩
      · split_ifs at hP <;> subst hP
        · simp only [hs] at htx
          obtain ⟨hm1, hm2⟩ := ht.2 _ _ _ _ htx
          left; simp_all [EnumeratedNetwork.sign]
        · simp at htx
    ·
      simp only [handleActive, hm] at hP
      split_ifs at hP <;> (try split at hP) <;> (try split_ifs at hP) <;>
        subst hP <;>
        simp only [Finset.notMem_empty] at htx
      all_goals first
        | exact Or.inr (Or.inl (ht.2 _ _ _ _ htx))
        | (rcases mem_transmitAll_of ht.1 ht.2 _ _ _ _ _ htx with
            h | ⟨hm', hsg⟩
           · simp at h
           · right; right
             have c0' : isLeader node = true := by assumption
             exact ⟨none, by simp, by simp [hm'], by
               simp [hsg, hm', c0', hs, EnumeratedNetwork.sign],
               Or.inl ⟨rfl, c0'⟩⟩)

theorem active_new_send_tx {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : leader node < k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (he : rt.env = ∅)
    (h1 : node.send = none)
    (h2 : (handleActive codec node rt).1.send.isSome = true) :
    ({ dest := k.address! (leader node),
       msg := codec.enc (.vote node.params.id
         (codec.enc (.rawVote (handleActive codec node rt).1.send.get!)) none),
       sigs :=
         [codec.enc (.rawVote (handleActive codec node rt).1.send.get!)] } :
      EnumeratedNetwork.Transmission) ∈ (handleActive codec node rt).2 := by
  obtain ⟨hevt, val, proof, hint, hsend, -⟩ :=
      active_new_send codec node rt h1 h2
  rw [hsend]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at ht hs he hevt hint
  subst he hevt
  simp only [handleActive, hint, h1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, Option.get!_some, ht, hs,
    EnumeratedNetwork.nodeTransmit_of_lt hk]
  simp [EnumeratedNetwork.transmit, EnumeratedNetwork.sign]

theorem active_cert_broadcast_tx {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : node.params.size ≤ k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (h1 : node.cert = none)
    (h2 : (handleActive codec node rt).1.cert.isSome = true)
    (emsg : Runtime.Message) (esigs : List Signature) (src : NodeID)
    (data : Runtime.Message) (proof : Option ProtocolDefinitions.ViewProof)
    (hevt : rt.evt = .message emsg esigs)
    (hm : codec.dec emsg = some (.vote src data proof))
    (i : Nat) (hi : i < node.params.size) :
    ({ dest := k.address! i,
       msg := codec.enc (.certificate
         (handleActive codec node rt).1.cert.get!.1.votedata
         (handleActive codec node rt).1.cert.get!.1.voters none),
       sigs := [codec.enc (.certificate
         (handleActive codec node rt).1.cert.get!.1.votedata
         (handleActive codec node rt).1.cert.get!.1.voters none)] } :
        EnumeratedNetwork.Transmission) ∈
      (handleActive codec node rt).2 := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at ht hevt hs
  subst hevt
  have h1' : node.cert.isSome = false := by simp [h1]
  revert h2
  generalize hP : handleActive codec node ⟨sys, env, ctx, .message emsg esigs⟩
    = P
  simp only [handleActive, hm, h1', Bool.false_eq_true, ↓reduceIte, hs,
    EnumeratedNetwork.sign] at hP
  rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
    simp only [hd] at hP <;> split_ifs at hP <;> subst hP <;>
    simp [h1]
  all_goals rw [ht]; exact transmitAll_mem _ _ _ _ _ hi hk
theorem active_cert_adopt_broadcast_tx
    {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : node.params.size ≤ k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (h1 : node.cert = none)
    (h2 : (handleActive codec node rt).1.cert.isSome = true)
    (hl : isLeader node = true)
    (emsg : Runtime.Message) (esigs : List Signature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ProtocolDefinitions.ViewProof)
    (hevt : rt.evt = .message emsg esigs)
    (hm : codec.dec emsg = some (.certificate votedata voters proof))
    (i : Nat) (hi : i < node.params.size) :
    ({ dest := k.address! i,
       msg := codec.enc (.certificate
         (handleActive codec node rt).1.cert.get!.1.votedata
         (handleActive codec node rt).1.cert.get!.1.voters none),
       sigs := [codec.enc (.certificate
         (handleActive codec node rt).1.cert.get!.1.votedata
         (handleActive codec node rt).1.cert.get!.1.voters none)] } :
        EnumeratedNetwork.Transmission) ∈
      (handleActive codec node rt).2 := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at ht hevt hs
  subst hevt
  have h1' : node.cert.isSome = false := by simp [h1]
  revert h2
  generalize hP : handleActive codec node ⟨sys, env, ctx, .message emsg esigs⟩
    = P
  simp only [handleActive, hm, h1', Bool.false_eq_true, ↓reduceIte, hs,
    EnumeratedNetwork.sign] at hP
  split_ifs at hP <;> (try split at hP) <;> (try split_ifs at hP) <;>
    subst hP <;> simp_all
  all_goals exact transmitAll_mem _ _ _ _ _ hi hk

end ActiveFacts

section HandleFacts
open RelayedVoteImplementation

variable (codec : Codec.Bytes Message) (node : Node LazySignature)
  (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)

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
    (∃ emsg esigs src data proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.vote src data proof) ∧ isLeader node = true ∧
      src ∉ node.votes ∧ src < node.params.size ∧ esigs.length = 1 ∧
        codec.dec data = some (.rawVote val) ∧
      rt.sys.verify src data esigs[0]! () = true ∧
      (handleHelper codec node rt).1.vproof.isSome = true ∧
      (handleHelper codec node rt).1.votes =
        node.votes.insert src (data, esigs[0]!) ∧
      (handleHelper codec node rt).1.voters = node.voters.insert data
        ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]) ∧
      ((handleHelper codec node rt).1.cert.isNone = true →
        node.cert.isNone = true ∧
        ¬ Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true) ∧
      ((handleHelper codec node rt).1.cert.isSome = true →
        node.cert.isNone = true ∧ Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, esigs[0]!)]).length = true ∧
        (handleHelper codec node rt).1.cert =
          some ({ votedata := data, voters :=
            (if h : data ∈ node.voters then node.voters.get data h else []) ++
              [(src, esigs[0]!)] }, val))) ∨
    (∃ emsg esigs votedata voters proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.certificate votedata voters proof) ∧
      node.cert = none ∧
      verifyCertificate codec rt.sys.verify node.params.size
        { votedata := votedata, voters := voters } () = some val ∧
      (handleHelper codec node rt).1.vproof.isSome = true ∧
      (handleHelper codec node rt).1.votes = node.votes ∧
      (handleHelper codec node rt).1.voters = node.voters ∧
      (handleHelper codec node rt).1.cert =
        some ({ votedata := votedata, voters := voters }, val)) := by
  rw [handleActive_eq codec node rt hr]; exact active_votes codec node rt

theorem handle_buffer
    (ht : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (hs : rt.sys.sign = EnumeratedNetwork.sign)
    (he : rt.env = ∅) (tx : EnumeratedNetwork.Transmission)
    (htx : tx ∈ (handleHelper codec node rt).2) :
    ((handleHelper codec node rt).1.send.isSome = true ∧ tx.sigs =
        [codec.enc (.rawVote (handleHelper codec node rt).1.send.get!)] ∧
      (tx.msg = codec.enc (.vote node.params.id
          (codec.enc (.rawVote (handleHelper codec node rt).1.send.get!))
            none) ∨ ((handleHelper codec node rt).1.vproof.isSome = true ∧
          tx.msg = codec.enc (.vote node.params.id
            (codec.enc (.rawVote (handleHelper codec node rt).1.send.get!))
            (some (handleHelper codec node rt).1.vproof.get!.1))))) ∨
    (tx.msg = codec.enc (.retry node.params.id) ∧ tx.sigs = []) ∨
    (∃ proof, (handleHelper codec node rt).1.cert.isSome = true ∧
      tx.msg = codec.enc (.certificate
        (handleHelper codec node rt).1.cert.get!.1.votedata
        (handleHelper codec node rt).1.cert.get!.1.voters proof) ∧
      tx.sigs = (if isLeader node = true then [tx.msg] else []) ∧
      ((proof = none ∧ isLeader node = true) ∨
        ((handleHelper codec node rt).1.vproof.isSome = true ∧
        proof = some (handleHelper codec node rt).1.vproof.get!.1))) := by
  cases hr : rt.ctx.retire ()
  · rw [handleActive_eq codec node rt hr] at htx ⊢
    exact active_buffer codec node rt ht hs he tx htx
  · rw [handle_retire codec node rt hr, he] at htx; simp at htx

theorem handle_new_send_tx {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : leader node < k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (he : rt.env = ∅)
    (h1 : node.send = none)
    (h2 : (handleHelper codec node rt).1.send.isSome = true) :
    ({ dest := k.address! (leader node),
       msg := codec.enc (.vote node.params.id
         (codec.enc (.rawVote (handleHelper codec node rt).1.send.get!)) none),
       sigs :=
         [codec.enc (.rawVote (handleHelper codec node rt).1.send.get!)] } :
      EnumeratedNetwork.Transmission) ∈ (handleHelper codec node rt).2 := by
  have hr := handle_new_send_retire codec node rt h2
  rw [handleActive_eq codec node rt hr] at h2 ⊢
  exact active_new_send_tx codec node rt ht hk hs he h1 h2

theorem handle_cert_broadcast_tx {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : node.params.size ≤ k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (h1 : node.cert = none)
    (h2 : (handleHelper codec node rt).1.cert.isSome = true)
    (emsg : Runtime.Message) (esigs : List Signature) (src : NodeID)
    (data : Runtime.Message) (proof : Option ProtocolDefinitions.ViewProof)
    (hevt : rt.evt = .message emsg esigs)
    (hm : codec.dec emsg = some (.vote src data proof))
    (i : Nat) (hi : i < node.params.size) :
    ({ dest := k.address! i,
       msg := codec.enc (.certificate
         (handleHelper codec node rt).1.cert.get!.1.votedata
         (handleHelper codec node rt).1.cert.get!.1.voters none),
       sigs := [codec.enc (.certificate
         (handleHelper codec node rt).1.cert.get!.1.votedata
         (handleHelper codec node rt).1.cert.get!.1.voters none)] } :
        EnumeratedNetwork.Transmission) ∈
      (handleHelper codec node rt).2 := by
  cases hr : rt.ctx.retire ()
  · rw [handleActive_eq codec node rt hr] at h2 ⊢
    exact active_cert_broadcast_tx codec node rt ht hk hs h1 h2 emsg esigs src data
      proof hevt hm i hi
  · rw [handle_retire codec node rt hr] at h2; simp [init] at h2
theorem handle_cert_adopt_broadcast_tx
    {k : Runtime.Directory.Indexed}
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit k)
    (hk : node.params.size ≤ k.size)
    (hs : rt.sys.sign = EnumeratedNetwork.sign) (h1 : node.cert = none)
    (h2 : (handleHelper codec node rt).1.cert.isSome = true)
    (hl : isLeader node = true)
    (emsg : Runtime.Message) (esigs : List Signature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ProtocolDefinitions.ViewProof)
    (hevt : rt.evt = .message emsg esigs)
    (hm : codec.dec emsg = some (.certificate votedata voters proof))
    (i : Nat) (hi : i < node.params.size) :
    ({ dest := k.address! i,
       msg := codec.enc (.certificate
         (handleHelper codec node rt).1.cert.get!.1.votedata
         (handleHelper codec node rt).1.cert.get!.1.voters none),
       sigs := [codec.enc (.certificate
         (handleHelper codec node rt).1.cert.get!.1.votedata
         (handleHelper codec node rt).1.cert.get!.1.voters none)] } :
        EnumeratedNetwork.Transmission) ∈
      (handleHelper codec node rt).2 := by
  cases hr : rt.ctx.retire ()
  · rw [handleActive_eq codec node rt hr] at h2 ⊢
    exact active_cert_adopt_broadcast_tx codec node rt ht hk hs h1 h2 hl emsg esigs
      votedata voters proof hevt hm i hi
  · rw [handle_retire codec node rt hr] at h2; simp [init] at h2

end HandleFacts

theorem stepRt_facts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (dest : Nat) (ctx : RelayedVoteAPI.Context) :
    (TransmitAdds (stepRt crypto st tr dest ctx).sys.transmit ∧
      TransmitSends (stepRt crypto st tr dest ctx).sys.transmit) ∧
    (stepRt crypto st tr dest ctx).sys.sign = EnumeratedNetwork.sign ∧
    (stepRt crypto st tr dest ctx).env = ∅ ∧
    (stepRt crypto st tr dest ctx).ctx = ctx ∧
    (stepRt crypto st tr dest ctx).evt =
      EnumeratedNetwork.transitionEvent crypto tr :=
  ⟨⟨EnumeratedNetwork.transmitter_union _, EnumeratedNetwork.transmitter_mem _⟩,
    rfl, rfl, rfl, rfl⟩

theorem stepRt_node {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (hdir : st.nodes[dest]!.get!.params.dir.dir = (crypto.directory addr))
    (hsz : st.nodes[dest]!.get!.params.size = st.nodes.length) :
    (stepRt crypto st tr dest ctx).sys.transmit =
      EnumeratedNetwork.nodeTransmit st.nodes[dest]!.get!.params.dir ∧
    (stepRt crypto st tr dest ctx).sys.verify =
      EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed := by
  have hlen : (EnumeratedNetwork.honestNodes st.nodes).length =
      st.nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  simp only [stepRt, Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto _ _ _ _ hdir.symm (by
    rw [hlen]; exact hsz)]
  simp only [EnumeratedNetwork.nodeProcedures, and_self]

theorem nextNode_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr).nodes[i]!
        = st.nodes[i]! ∨ (∃ ctx l, tr = .local_ i ctx l ∧ i < st.nodes.length ∧
      st.nodes[i]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr).nodes[i]!
        = some (RelayedVoteImplementation.handleHelper codec st.nodes[i]!.get!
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
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).nodes.length
      = st.nodes.length :=
  (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1

theorem next_is_some {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      tr).nodes[i]!.isSome = st.nodes[i]!.isSome := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨_, _, _, _, hs, _, h⟩ <;> rw [h]
  rw [hs]; rfl

theorem nextNode_params {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.params = st.nodes[i]!.get!.params := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨ctx, _, _, _, _, _, h⟩ <;> rw [h]
  simp only [Option.get!_some]
  exact handle_params ..

theorem nextNode_mono {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat)
    (hr : ∀ ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false) : (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.params = st.nodes[i]!.get!.params ∧
    (st.nodes[i]!.get!.send.isSome = true → (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.send = st.nodes[i]!.get!.send) ∧
    (st.nodes[i]!.get!.vproof.isSome = true →
        (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.vproof = st.nodes[i]!.get!.vproof) ∧
    (st.nodes[i]!.get!.cert.isSome = true → (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.cert = st.nodes[i]!.get!.cert) := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨ctx, l, htr, _, _, hok, h⟩ <;> rw [h]
  · simp
  · simp only [Option.get!_some]
    have hr' : (stepRt crypto st tr i ctx).ctx.retire () = false :=
        hr ctx l htr hok
    exact ⟨handle_params .., fun h => handle_send _ _ _ hr' h,
      fun h => handle_vproof _ _ _ hr' h, fun h => handle_cert _ _ _ hr' h⟩

theorem not_retiringStep {Nonce : Type} (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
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
      AbstractRelayedVote.seqHonest a = AbstractRelayedVote.seqHonest b := by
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
    · simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes, hl]
    · intro i h1 h2; simp only [AbstractRelayedVote.seqHonest,
          EnumeratedNetwork.honestNodes, List.getElem_map]
      exact key i
        (by simpa
            [AbstractRelayedVote.seqHonest,
                EnumeratedNetwork.honestNodes] using h1)
        (by simpa
            [AbstractRelayedVote.seqHonest,
                EnumeratedNetwork.honestNodes] using h2)

theorem next_honest {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    EnumeratedNetwork.honestNodes (EnumeratedNetwork.nextState crypto addr
            ((RelayedVoteImplementation.program).handle codec) st tr).nodes
      = EnumeratedNetwork.honestNodes st.nodes ∧ AbstractRelayedVote.seqHonest
        (EnumeratedNetwork.nextState crypto addr
            ((RelayedVoteImplementation.program).handle codec) st tr).nodes
      = AbstractRelayedVote.seqHonest st.nodes :=
  honestNodes_eq _ _ (next_length crypto (addr := addr) codec st tr)
    (next_is_some crypto (addr := addr) codec st tr)

theorem interp_nodes_length
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem interp_nodesAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.isSome =
      st.nodes[i]!.isSome ∧ (st.nodes[i]!.isSome = true →
      (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.get! =
        interpretNodeHelper codec st i st.nodes[i]!.get!) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    cases h : st.nodes[i] <;> simp [interpretNode]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    exact ⟨rfl, fun h => absurd h (by decide)⟩

theorem nodesSends_at (nodes : List (Option AbstractRelayedVote.Node)) (i : Nat)
    (h : i < nodes.length) : (AbstractRelayedVote.nodesSends nodes)[i]! =
      if nodes[i]!.isSome = true then nodes[i]!.get!.send else none := by
  rw [getElem!_pos _ i (by simpa [AbstractRelayedVote.nodesSends] using h),
      getElem!_pos _ i h]
  simp [AbstractRelayedVote.nodesSends]

theorem voter_set_union (xs : List (NodeID × Signature))
    (ys : List (NodeID × Signature)) :
    RelayedVoteImplementation.voterIDs (xs ++ ys) =
      RelayedVoteImplementation.voterIDs xs ∪
        RelayedVoteImplementation.voterIDs ys := by
  ext x
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn,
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
    (h1 : voter ∉ RelayedVoteImplementation.voterIDs voters)
    (h2 : voter < size) :
    Partition.count (voterPartition size (voters ++ [(voter, sig)])) =
      Partition.count (voterPartition size voters) + 1 := by
  have hs1 : RelayedVoteImplementation.voterIDs [(voter, sig)] = {voter} := by
    ext x; simp [RelayedVoteImplementation.voterIDs, eq_comm]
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
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (id : NodeID) (h : id < nodes.length) :
    (AbstractRelayedVote.seqHonest nodes)[id]! =
      (EnumeratedNetwork.honestNodes nodes)[id]! := by
  simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
      EnumeratedNetwork.honestNodes, h]

theorem seqMatch_at (sends : List (Option ViewValue))
    (val : Option ViewValue) (j : NodeID)
    (h1 : j < sends.length) (h2 : (SpecLibrary.seqMatch sends val)[j]! = true) :
    sends[j]! = val := by
  simpa [SpecLibrary.seqMatch, h1] using h2

theorem establish_honestMajorities_partition (honest : Nat)
    (sends : List (Option ViewValue)) (j : NodeID)
    (h1 : j < sends.length) (h2 : sends[j]!.isSome = true)
    (h3 : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[j]!)) = true) :
    (SpecLibrary.honestMajorities honest sends)[j]! = true := by
  simp_all [SpecLibrary.honestMajorities]

theorem unanimous_received {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (id : NodeID) (data : Runtime.Message)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : NodeInvar crypto addr codec st id st.nodes[id]!.get!)
    (h3 : Quorum.supermajority st.nodes.length
      (Partition.count (AbstractRelayedVote.seqHonest st.nodes)) = true) :
    let hpart := AbstractRelayedVote.seqHonest st.nodes
    let voters :=
      if h : data ∈ st.nodes[id]!.get!.voters then
        st.nodes[id]!.get!.voters.get data h else []
    let vpart := voterPartition st.nodes.length voters
    let hsize := Partition.count hpart
    let hvpart := Partition.and_ hpart vpart
    let hvsize := Partition.count hvpart
    let left := if hvsize ≤ hsize then hsize - hvsize else 0

    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    id < ast.nodes.length ∧
    ast.nodes[id]!.isSome = true ∧
    (left = 0 → ast.nodes[id]!.get!.recv.isSome = true) := by
  intro hpart voters vpart hsize hvpart hvsize left ast
  have hia := interp_nodesAt codec cparams st id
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
      Partition.count (AbstractRelayedVote.seqHonest st.nodes) := rfl
    simp only [Quorum.supermajority, decide_eq_true_eq] at h3 ⊢
    omega
  obtain ⟨_, hsize', _, _, hcert, _, _, hcoll, _, _⟩ := h2
  have hdata : data ∈ st.nodes[id]!.get!.voters := by
    by_contra hn
    have hpos : Partition.count vpart > 0 := by
      simp only [Quorum.supermajority, decide_eq_true_eq] at hsup; omega
    obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
    have hv0 : voters = [] := by simp only [voters, hn, ↓reduceDIte]
    simp [vpart, hv0, voterPartition, RelayedVoteImplementation.voterIDs] at hv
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
    have hns := hcert (by rw [hc]; rfl) data hdata
    obtain ⟨_, hcnt, _⟩ := hcoll data hdata
    apply hns
    rw [hsize', ← hcnt, ← hvget]
    exact hsup

theorem invBSchedHandleSigned {A N : Type} (s : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition A N) :
    (EnumeratedNetwork.schedHandle s tr).signed = s.signed := by
  unfold EnumeratedNetwork.schedHandle
  split <;> (try split) <;> (try split) <;> rfl

theorem invBSigned {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    st.sched.signed ⊆ (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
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
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (data : Runtime.Message) (v : List (NodeID × Signature))
    (h : NodeVotersInvar crypto st data v) : NodeVotersInvar crypto
      (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) data v := by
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
    simp [voterPartition, Partition.noneN, RelayedVoteImplementation.voterIDs,
      Dafny.Seq.gen, List.ofFn_const]
  rw [← Partition.count_none, this]
  simp [Partition.noneN_spec]

theorem certCountAppend (a b : Partition.T) :
    Partition.count (a ++ b) = Partition.count a + Partition.count b := by
  induction a with
  | nil => simp [Partition.count_nil]
  | cons x a ih => simp only [List.cons_append, Partition.count_cons, ih]; omega

theorem certCountGenMem (n : Nat) (S : Finset Nat) :
    Partition.count (Dafny.Seq.gen n (fun i : Fin n => decide (i.val ∈ S))) =
      ((Finset.range n).filter (· ∈ S)).card := by
  induction n with
  | zero => simp [Dafny.Seq.gen, Partition.count_nil]
  | succ n ih =>
    simp only [Dafny.Seq.gen] at ih ⊢
    rw [List.ofFn_succ_last, certCountAppend]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      simp [Partition.count_cons, Partition.count_nil]
    · simp only [hn, ↓reduceIte]
      simp [Partition.count_cons, Partition.count_nil]

theorem certVoterPartitionCount (size : Nat)
    (voters : List (NodeID × Signature)) :
    Partition.count (voterPartition size voters) = ((Finset.range size).filter
          (· ∈ RelayedVoteImplementation.voterIDs voters)).card :=
  certCountGenMem size _

theorem certCheckVoterIDsIff (size : NodeID)
    (voters : List (NodeID × Signature)) :
    RelayedVoteImplementation.checkCertificateVoterIDs size voters = true ↔
      ∀ i : Nat, i < voters.length → voters[i]!.1 < size := by
  induction voters with
  | nil => simp [RelayedVoteImplementation.checkCertificateVoterIDs]
  | cons v vs ih =>
    rw [RelayedVoteImplementation.checkCertificateVoterIDs]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, Bool.and_eq_true,
        decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j => simpa using h j (by omega)
    · intro h
      exact
          ⟨by simpa using h 0 (by omega),
               fun j hj => by simpa using h (j + 1) (by omega)⟩

theorem certFutureAllTrueIff (fs : List Runtime.Future) :
    RuntimeLibrary.futureAllTrue fs () = true ↔
      ∀ i (h : i < fs.length), fs[i] () = true := by
  induction fs with
  | nil => simp [RuntimeLibrary.futureAllTrue, RuntimeLibrary.futureTrue]
  | cons f fs ih =>
    rw [RuntimeLibrary.futureAllTrue]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    by_cases hf : f () = true
    · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h i hi
        cases i with
        | zero => simpa using hf
        | succ j => simpa using h j (by simpa using hi)
      · intro h j hj; exact h (j + 1) (by simp; omega)
    · simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          false_iff, not_forall]
      exact ⟨0, by simp, by simpa using hf⟩

theorem verifyCertificate_append
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (verify : NodeRuntime.Verifier) (n : Nat) (data : Runtime.Message)
    (vlist : List (NodeID × Signature)) (src : NodeID)
    (sig : Signature) (val : ViewValue)
    (hvl : Partition.count (voterPartition n vlist) = vlist.length)
    (hsrcv : src ∉ RelayedVoteImplementation.voterIDs vlist)
    (hinv : ∀ i : Nat, i < vlist.length →
      verify vlist[i]!.1 data vlist[i]!.2 () = true ∧ vlist[i]!.1 < n)
    (hsrc : src < n) (hver : verify src data sig () = true)
    (hsm : Quorum.supermajority n (vlist.length + 1) = true)
    (hv : codec.dec data = some (.rawVote val)) :
    RelayedVoteImplementation.verifyCertificate codec verify n
      { votedata := data, voters := vlist ++ [(src, sig)] } () = some val := by
  have hcnt := increment_voterPartition n vlist src sig hsrcv hsrc
  have hb : Partition.count (voterPartition n (vlist ++ [(src, sig)])) ≤
      (RelayedVoteImplementation.voterIDs (vlist ++ [(src, sig)])).card := by
    rw [certVoterPartitionCount]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have hsm' : Quorum.supermajority n
      (RelayedVoteImplementation.voterIDs (vlist ++ [(src, sig)])).card =
        true := by
    simp only [Quorum.supermajority, decide_eq_true_eq] at hsm ⊢
    omega
  have hids : RelayedVoteImplementation.checkCertificateVoterIDs n
      (vlist ++ [(src, sig)]) = true := by
    apply (certCheckVoterIDsIff _ _).2
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < vlist.length
    · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil,
        ← getElem!_pos vlist i hil]
      exact (hinv i hil).2
    · rw [getElem!_pos _ i (by simp; omega),
          List.getElem_append_right (by omega)]
      simpa [show i - vlist.length = 0 by omega] using hsrc
  have hall : RuntimeLibrary.futureAllTrue
      (RelayedVoteImplementation.asyncVerifyCertificateSigs
      codec verify { votedata := data, voters := vlist ++ [(src, sig)] }) () =
        true := by
    rw [certFutureAllTrueIff]
    intro i hi
    have hi' : i < (vlist ++ [(src, sig)]).length := by
      simpa [RelayedVoteImplementation.asyncVerifyCertificateSigs] using hi
    have he : (RelayedVoteImplementation.asyncVerifyCertificateSigs codec verify
        { votedata := data, voters := vlist ++ [(src, sig)] })[i] =
        verify (vlist ++ [(src, sig)])[i].1 data
          (vlist ++ [(src, sig)])[i].2 := by
      simp [RelayedVoteImplementation.asyncVerifyCertificateSigs]
    rw [he]
    by_cases hil : i < vlist.length
    · simp only [List.getElem_append_left hil]
      have := (hinv i hil).1
      rwa [getElem!_pos vlist i hil] at this
    · simp only [List.getElem_append_right (Nat.le_of_not_lt hil)]
      simpa [show i - vlist.length = 0 by simp at hi'; omega] using hver
  simp only [RelayedVoteImplementation.verifyCertificate, hsm',
    hids, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hv, hall, RuntimeLibrary.futureSome]

theorem verifyCertificate_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (h : List Bool)
    (s s' : Finset EnumeratedNetwork.Envelope) (hs : s ⊆ s') (n : Nat)
    (cert : RelayedVoteImplementation.Certificate) (val : ViewValue)
    (hv : RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto h s) n cert () = some val) :
    RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto h s') n cert () = some val := by
  have key : RuntimeLibrary.futureAllTrue
      (RelayedVoteImplementation.asyncVerifyCertificateSigs codec
        (EnumeratedNetwork.verify crypto h s) cert) () = true →
      RuntimeLibrary.futureAllTrue
      (RelayedVoteImplementation.asyncVerifyCertificateSigs codec
        (EnumeratedNetwork.verify crypto h s') cert) () = true := by
    rw [certFutureAllTrueIff, certFutureAllTrueIff]
    have he : ∀ (v : NodeRuntime.Verifier) (i : Nat) (hi : i <
        (RelayedVoteImplementation.asyncVerifyCertificateSigs codec v
          cert).length) (hi' : i < cert.voters.length),
        (RelayedVoteImplementation.asyncVerifyCertificateSigs codec v
          cert)[i] = v cert.voters[i].1 cert.votedata cert.voters[i].2 := by
      intro v i hi hi'
      simp [RelayedVoteImplementation.asyncVerifyCertificateSigs]
    intro ha i hi
    have hi' : i < cert.voters.length := by
      simpa [RelayedVoteImplementation.asyncVerifyCertificateSigs] using hi
    have hi2 : i < (RelayedVoteImplementation.asyncVerifyCertificateSigs codec
        (EnumeratedNetwork.verify crypto h s) cert).length := by
      simpa [RelayedVoteImplementation.asyncVerifyCertificateSigs] using hi'
    have := ha i hi2
    rw [he _ i hi2 hi'] at this
    rw [he _ i hi hi']
    exact invBVerifyMono crypto h s s' hs _ _ _ this
  revert hv
  unfold RelayedVoteImplementation.verifyCertificate
  rcases hd : codec.dec cert.votedata with _ | (v0 | _ | _ | _) <;>
    (try simp only) <;>
    split_ifs <;>
      simp_all [RuntimeLibrary.futureNone, RuntimeLibrary.futureSome]

theorem verifyCertificate_nodeVerify {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (h : List Bool)
    (s : Finset EnumeratedNetwork.Envelope)
    (cert : RelayedVoteImplementation.Certificate) :
    RelayedVoteImplementation.verifyCertificate codec
        (EnumeratedNetwork.nodeVerify crypto h s) h.length cert =
      RelayedVoteImplementation.verifyCertificate codec
        (EnumeratedNetwork.verify crypto h s) h.length cert := by
  unfold RelayedVoteImplementation.verifyCertificate
  by_cases hids : RelayedVoteImplementation.checkCertificateVoterIDs h.length
      cert.voters = true
  · have : RelayedVoteImplementation.asyncVerifyCertificateSigs codec
        (EnumeratedNetwork.nodeVerify crypto h s) cert =
        RelayedVoteImplementation.asyncVerifyCertificateSigs codec
          (EnumeratedNetwork.verify crypto h s) cert := by
      simp only [RelayedVoteImplementation.asyncVerifyCertificateSigs]
      congr 1; funext i
      have hl := (certCheckVoterIDsIff _ _).1 hids i.1 i.2
      rw [getElem!_pos cert.voters i.1 i.2] at hl
      simp only [Fin.getElem_fin] at hl ⊢
      rw [EnumeratedNetwork.nodeVerify_of_lt crypto h s hl]
    simp only [this]
  · simp only [Bool.not_eq_true] at hids
    simp [hids]

theorem reachable_nodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (data : Runtime.Message) (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true)
    (h3 : NodeInvar crypto addr codec st id st.nodes[id]!.get!) (h4 :
      let node := st.nodes[id]!.get!
      data ∈ node.voters
      →
      RelayedVoteImplementation.voterIDs (node.voters.get! data) ⊆
        node.votes.keys ∧
      Partition.count (voterPartition st.nodes.length (node.voters.get! data)) =
        (node.voters.get! data).length ∧
      NodeVotersInvar crypto st data (node.voters.get! data)) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let node' := st'.nodes[id]!.get!
    data ∈ node'.voters
    →
    RelayedVoteImplementation.voterIDs (node'.voters.get! data) ⊆
      node'.votes.keys ∧
    Partition.count (voterPartition st'.nodes.length (node'.voters.get! data)) =
      (node'.voters.get! data).length ∧
    NodeVotersInvar crypto st' data (node'.voters.get! data) := by
  intro st' node' hmem
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  obtain ⟨-, hsz, -, -, -, -, -, -, -, -, hdir, -⟩ := h3
  set node := st.nodes[id]!.get! with hnode
  rcases nextNode_at crypto (addr := addr) codec st tr
      id with heq | ⟨ctx, l, htr, -, -, hok, heq⟩
  · have hn : node' = node := by simp only [node', st', heq, hnode]
    rw [hn] at hmem ⊢
    obtain ⟨a, b, c⟩ := h4 hmem
    exact
        ⟨a, by rw [hlen]; exact b, invBVotersInvarMono crypto (addr := addr) codec st tr _ _ c⟩
  · have hn : node' = (RelayedVoteImplementation.handleHelper codec node
        (stepRt crypto st tr id ctx)).1 := by
      simp only [node', st', heq, Option.get!_some, hnode]
    have hverify := (stepRt_node crypto (addr := addr) st tr id ctx hdir hsz).2
    cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
    case true =>
      rw [hn, handle_retire codec node _ hr] at hmem
      simp [RelayedVoteImplementation.init, Dafny.Map.empty] at hmem
    rcases handle_votes codec node (stepRt crypto st tr id ctx)
        hr with ⟨e1, e2, -⟩ |
      ⟨emsg, esigs, src, d0, proof, val, -, -, -, hsrc, hsrcl, -, -,
          hver, -, e1, e2, -, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, e1, e2, -⟩
    rotate_right
    ·
      rw [hn, e2] at hmem
      rw [hn, e1, e2]
      obtain ⟨a, b, c⟩ := h4 hmem
      exact
          ⟨a, by rw [hlen]; exact b, invBVotersInvarMono crypto (addr := addr)
                  codec st tr _ _ c⟩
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
        have hold : RelayedVoteImplementation.voterIDs (node.voters.get! data) ⊆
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
              simp [RelayedVoteImplementation.voterIDs,
                    Dafny.Set.mem_ofFn] at hx, invBVPNil _, ?_⟩
            intro i hi; simp at hi
        obtain ⟨a, b, c⟩ := hold
        have hsrcn : src ∉ RelayedVoteImplementation.voterIDs
            (node.voters.get! data) := fun hx => hsrc (by simpa using a hx)
        refine ⟨?_, ?_, ?_⟩
        · rw [voter_set_union]
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact hsub' x (a hx)
          · simp [RelayedVoteImplementation.voterIDs] at hx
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
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : SendProofInvar st.nodes)
    (h2 : match tr with
      | .local_ _ ctx .interrupt => ¬ ctx.retire () = true →
          AbstractRelayedVote.ValidSendContext ctx
      | _ => True) :
    SendProofInvar (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st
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
      simp [RelayedVoteImplementation.init] at hsend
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
        simpa [AbstractRelayedVote.ValidSendContext, hint, hr] using h2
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
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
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
          (some (RelayedVoteImplementation.handleHelper codec
          st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
        ∃ tx ∈
          (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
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
        obtain ⟨tx, htx, td, htd, rfl⟩ :=
          (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).1 he
        refine ⟨dest, ctx, l, htr, hd, hsome, by rw [← f1]; exact hst, rfl, rfl,
                                                  hn',
          tx, htx, htd, rfl, rfl⟩
    · simp only [f1, f3, true_and]
      refine ⟨fun h => ?_, Or.inl f2, fun e he => Or.inl (f4 he)⟩
      rename_i hst; rw [f1] at hst; exact absurd h hst

theorem invBInv (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (h : Codec.Invertible codec) (m : RelayedVoteImplementation.Message) :
    codec.dec (codec.enc m) = some m := by
  simpa [Codec.invertibleFor] using h m

theorem reachable_pendingMessageInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st) (h3 : PendingMessageInvar codec st evt) :
    PendingMessageInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) evt := by
  obtain ⟨hstab, hdel, htime, hpend⟩ := invBStep crypto (addr := addr) codec st tr
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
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
    set n' := (RelayedVoteImplementation.handleHelper codec node
      (stepRt crypto st tr dest ctx)) with hn
    have hid : node.params.id = dest := (h2 dest ⟨hd, hsome⟩).2.2.1
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rw [emsg, esigs, hsrc]
    rcases handle_buffer codec node _ f1 f2 f3 tx
        htx with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨p, -, b1, b2, -⟩
    · rw [hid] at b3
      rcases b3 with b3 | ⟨v1, b3⟩
      · rw [b3, invBInv codec h1]
        exact ⟨rfl, id, False.elim⟩
      · rw [b3, invBInv codec h1]
        exact ⟨rfl, id, False.elim⟩
    · rw [hid] at b1
      rw [b1, invBInv codec h1]
      exact ⟨rfl, id, fun _ => ⟨rfl, b2⟩⟩
    ·
      rw [b1, invBInv codec h1]
      exact ⟨rfl, id, False.elim⟩

theorem invBSchedTransmitSigned {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (s : EnumeratedNetwork.Schedule)
    (buf : Buffer) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr s buf src).signed =
      s.signed ∪ EnumeratedNetwork.sealMessages buf src := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> rfl

theorem invBSignedNew {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (env : EnumeratedNetwork.Envelope) (he : env ∈
        (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st tr).sched.signed) : env ∈ st.sched.signed ∨
      ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
        st.nodes[dest]!.isSome = true ∧ (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr).nodes =
            st.nodes.set dest
            (some (RelayedVoteImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1) ∧
        env ∈ EnumeratedNetwork.sealMessages
            (RelayedVoteImplementation.handleHelper codec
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
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    interpretParams (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st tr).nodes = interpretParams st.nodes := by
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  have hhon := (next_honest crypto (addr := addr) codec st tr).2
  have hp := fun i => nextNode_params crypto (addr := addr) codec st tr i
  simp only [interpretParams, hhon, hlen, hiss, hp]

theorem invBCertVproof {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (hN : NodesInvar crypto addr codec st) (id : Nat)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    st'.nodes[id]!.get!.cert.isSome = true →
      st'.nodes[id]!.get!.vproof.isSome = true := by
  intro st' hc
  obtain ⟨-, -, -, -, -, -, -, -, i9, -⟩ := hN id hid
  set node := st.nodes[id]!.get! with hnode
  rcases nextNode_at crypto (addr := addr) codec st tr id with heq | ⟨ctx, l, -, -, -, -, heq⟩
  · have hn : st'.nodes[id]!.get! = node := by simp only [st', heq, hnode]
    rw [hn] at hc ⊢; exact i9 hc
  · have hn : st'.nodes[id]!.get! =
        (RelayedVoteImplementation.handleHelper codec node
        (stepRt crypto st tr id ctx)).1 := by
      simp only [st', heq, Option.get!_some, hnode]
    rw [hn] at hc ⊢
    cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
    case true =>
      rw [handle_retire _ _ _ hr] at hc
      simp [RelayedVoteImplementation.init] at hc
    by_cases hc0 : node.cert.isSome = true
    · rw [handle_vproof _ _ _ hr (i9 hc0)]; exact i9 hc0
    rcases handle_votes codec node (stepRt crypto st tr id ctx) hr with
      ⟨-, -, e3⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, hvp, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, hvp, -⟩
    · rw [e3] at hc; exact absurd hc hc0
    · exact hvp
    · exact hvp

theorem invBNodeCert {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (hN : NodesInvar crypto addr codec st) (id : Nat)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    NodeCertInvar crypto codec st' st'.nodes[id]!.get! := by
  intro st'
  have hlen := next_length crypto (addr := addr) codec st tr
  have hhon := (next_honest crypto (addr := addr) codec st tr).1
  have hsig := invBSigned crypto (addr := addr) codec st tr
  obtain ⟨-, i2, -, -, -, -, -, i8, -, i10, i11, -⟩ := hN id hid
  set node := st.nodes[id]!.get! with hnode
  have mono : ∀ c v, RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      st.nodes.length c () = some v →
      RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st'.nodes) st'.sched.signed)
      st'.nodes.length c () = some v := by
    intro c v h
    simp only [st'] at hlen hhon hsig ⊢
    rw [hlen, hhon]
    exact verifyCertificate_mono crypto codec _ _ _ hsig _ _ _ h
  intro hc
  simp only
  rcases nextNode_at crypto (addr := addr) codec st tr id with heq | ⟨ctx, l, -, -, -, -, heq⟩
  · have hn : st'.nodes[id]!.get! = node := by simp only [st', heq, hnode]
    rw [hn] at hc ⊢; exact mono _ _ (i10 hc)
  · have hn : st'.nodes[id]!.get! =
        (RelayedVoteImplementation.handleHelper codec node
        (stepRt crypto st tr id ctx)).1 := by
      simp only [st', heq, Option.get!_some, hnode]
    rw [hn] at hc ⊢
    have hverify := (stepRt_node crypto (addr := addr) st tr id ctx i11 i2).2
    cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
    case true =>
      rw [handle_retire _ _ _ hr] at hc
      simp [RelayedVoteImplementation.init] at hc
    by_cases hc0 : node.cert.isSome = true
    · rw [handle_cert _ _ _ hr hc0]; exact mono _ _ (i10 hc0)
    rcases handle_votes codec node (stepRt crypto st tr id ctx) hr with
      ⟨-, -, e3⟩ |
      ⟨emsg, esigs, src, d0, proof, val, -, -, -, hsrc, hsrcl, -, hdv, hver,
        -, -, -, -, e5⟩ |
      ⟨_, _, _, _, _, _, -, -, -, hvc, -, -, -, e4⟩
    · rw [e3] at hc; exact absurd hc hc0
    ·
      obtain ⟨-, hsm, e6⟩ := e5 hc
      rw [e6]
      simp only [Option.get!_some]
      apply mono
      rw [invBDiteGet] at hsm ⊢
      rw [hverify, EnumeratedNetwork.nodeVerify_eq_true_iff] at hver
      replace hver := hver.2
      have hold : Partition.count
            (voterPartition st.nodes.length (node.voters.get! d0)) =
            (node.voters.get! d0).length ∧
          RelayedVoteImplementation.voterIDs (node.voters.get! d0) ⊆
            node.votes.keys ∧
          NodeVotersInvar crypto st d0 (node.voters.get! d0) := by
        by_cases hm : d0 ∈ node.voters
        · obtain ⟨a, b, c⟩ := i8 d0 hm
          exact ⟨b, a, c⟩
        · have : node.voters.get! d0 = [] := by
            simp [Dafny.Map.get!, (Dafny.Map.get?_eq_none_iff _ _).2 hm]; rfl
          rw [this]
          refine ⟨invBVPNil _, fun x hx => by
            simp [RelayedVoteImplementation.voterIDs,
                  Dafny.Set.mem_ofFn] at hx, ?_⟩
          intro i hi; simp at hi
      obtain ⟨b, a, c⟩ := hold
      have hsrcn : src ∉ RelayedVoteImplementation.voterIDs
          (node.voters.get! d0) := fun hx => hsrc (by simpa using a hx)
      rw [i2] at hsm hsrcl
      simp only [List.length_append, List.length_singleton] at hsm
      exact verifyCertificate_append codec _ _ d0 _ src _ val b hsrcn
        (fun i hi => c i hi) hsrcl hver hsm hdv
    ·
      rw [e4]
      simp only [Option.get!_some]
      apply mono
      have hl : (EnumeratedNetwork.honestNodes st.nodes).length =
          st.nodes.length := by simp [EnumeratedNetwork.honestNodes]
      rw [hverify, i2, ← hl, verifyCertificate_nodeVerify, hl] at hvc
      exact hvc

open RelayedVoteImplementation in
theorem handleHelper_votesDecodeRaw (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h : NodeVotesDecodeRaw codec node) :
    NodeVotesDecodeRaw codec (handleHelper codec node rt).1 := by
  by_cases hr : rt.ctx.retire () = true
  · rw [handle_retire codec node rt hr]
    intro src hs
    simp [init, Dafny.Map.empty] at hs
  · rw [handleActive_eq codec node rt (by simpa using hr)]
    unfold NodeVotesDecodeRaw
    rcases active_votes codec node rt with ⟨hv, -, -⟩ | hx |
        ⟨_, _, _, _, _, _, -, -, -, -, -, hv, -⟩
    · rw [hv]; exact h
    · obtain ⟨emsg, esigs, s, data, proof, val, -, -, -, -, -, -, hdv, -, -,
        hv, -⟩ := hx
      rw [hv]
      intro src hs
      by_cases he : src = s
      · subst he
        exact ⟨val, by simp [Dafny.Map.get!, hdv]⟩
      · have hs' : src ∈ node.votes := by
          simp only [Dafny.Map.mem_insert] at hs
          rcases hs with hs | hs
          · exact absurd hs he
          · exact hs
        obtain ⟨v, hv'⟩ := h src hs'
        refine ⟨v, ?_⟩
        rw [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ he]
        exact hv'
    · rw [hv]; exact h

theorem invBNodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (hN : NodesInvar crypto addr codec st) (id : Nat)
    (hid : id < (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).nodes.length ∧
      (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec)
      st tr).nodes[id]!.isSome = true) : NodeInvar crypto addr codec
      (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) id
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec)
        st tr).nodes[id]!.get! := by
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  have hsig := invBSigned crypto (addr := addr) codec st tr
  have hpar := invBInterpretParams crypto (addr := addr) codec st tr
  have m1 := nextNode_params crypto (addr := addr) codec st tr id
  have hcoll := fun data => reachable_nodeVotersCollectionInvar crypto (addr := addr) codec
      [] st tr id data
  rw [hlen, hiss] at hid
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, -, -, i11, i12, i13⟩ := hN id hid
  have hcoll' := fun data => hcoll data hid.1 hid.2 (hN id hid) (i8 data)
  have hnstep := nextNode_at crypto (addr := addr) codec st tr id
  have hstep := nextState_step crypto (addr := addr) codec st tr
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
    with hst'
  set node := st.nodes[id]!.get! with hnode
  have i13' : NodeVotesDecodeRaw codec st'.nodes[id]!.get! := by
    rcases hnstep with hn | ⟨ctx, l, -, -, -, -, hn⟩
    · rw [hn]; exact i13
    · rw [hn]; exact handleHelper_votesDecodeRaw codec node _ i13
  refine ⟨by rw [m1, hpar]; exact i1, by rw [m1, hlen]; exact i2, by rw [m1];
                                                                      exact i3,
    ?_, ?_, ?_, ?_, hcoll', invBCertVproof crypto (addr := addr) codec st tr hN id hid,
    invBNodeCert crypto (addr := addr) codec st tr hN id hid, by rw [m1]; exact i11,
    by rw [m1]; exact i12, i13'⟩
  rotate_left 2
  ·
    intro hs'
    rcases hstep with ⟨hn, -⟩ | ⟨dest, ctx, l, htr, hd, hsome, -, hn, hsch⟩
    · have : st'.nodes[id]!.get! = node := by rw [hn]
      rw [this] at hs' ⊢; exact hsig (i6 hs')
    · by_cases hdi : dest = id
      · subst hdi
        have hget : st'.nodes[dest]!.get! =
            (RelayedVoteImplementation.handleHelper codec node
            (stepRt crypto st tr dest ctx)).1 := by
          rw [hn, getElem!_pos _ dest (by simpa using hd)]; simp [hnode]
        rw [hget] at hs' ⊢
        have hr := handle_new_send_retire codec node _ hs'
        by_cases hs0 : node.send.isSome = true
        · rw [handle_send _ _ _ hr hs0]; exact hsig (i6 hs0)
        · obtain ⟨-, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
          have hnone : node.send = none := by simpa using hs0
          have hlt : RelayedVoteImplementation.leader node <
              node.params.dir.size :=
            ProtocolDefinitions.leader_lt _ _ _ i12
          have htx := handle_new_send_tx codec node _
            (stepRt_node crypto (addr := addr) st tr dest ctx i11 i2).1 hlt f2 f3 hnone hs'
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
          (RelayedVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn]
      cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
      case true =>
        rw [handle_retire _ _ _ hr]
        intro s hs; simp [RelayedVoteImplementation.init, Dafny.Map.empty] at hs
      rcases handle_votes codec node (stepRt crypto st tr id ctx)
          hr with ⟨e1, e2, -⟩ |
        ⟨emsg, esigs, src, d0, proof, val, -, -, -, hsrc, -, -, -, -, -, e1, e2,
          -, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, e1, e2, -⟩
      rotate_right
      · rw [e1, e2]; exact i7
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
              (by simp [RelayedVoteImplementation.voterIDs])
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
    intro hv
    rcases hnstep with heq | ⟨ctx, l, -, -, -, -, heq⟩
    · have hn : st'.nodes[id]!.get! = node := by rw [heq]
      rw [hn] at hv ⊢; exact i4 hv
    · have hn : st'.nodes[id]!.get! =
          (RelayedVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn] at hv ⊢
      cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
      case true => rw [handle_retire _ _ _ hr]; rfl
      have hv0 : node.vproof.isNone = true := by
        cases hh : node.vproof with
        | none => rfl
        | some _ =>
          have := handle_vproof codec node (stepRt crypto st tr id ctx)
              hr (by simp [hh])
          rw [this, hh] at hv; simp at hv
      rcases handle_votes codec node (stepRt crypto st tr id ctx)
          hr with ⟨e1, -, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, hvp, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, hvp, -⟩
      · rw [e1]; exact i4 hv0
      · exact absurd (Option.isNone_iff_eq_none.1 hv)
            (Option.isSome_iff_ne_none.1 hvp)
      · exact absurd (Option.isNone_iff_eq_none.1 hv)
            (Option.isSome_iff_ne_none.1 hvp)
  ·
    intro hc
    rcases hnstep with heq | ⟨ctx, l, -, -, -, -, heq⟩
    · have hn : st'.nodes[id]!.get! = node := by rw [heq]
      rw [hn] at hc ⊢; exact i5 hc
    · have hn : st'.nodes[id]!.get! =
          (RelayedVoteImplementation.handleHelper codec node
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp [hnode]
      rw [hn] at hc ⊢
      have hpar' := handle_params codec node (stepRt crypto st tr id ctx)
      cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
      case true =>
        rw [handle_retire _ _ _ hr]
        intro data hd; simp [RelayedVoteImplementation.init, Dafny.Map.empty]
            at hd
      rcases handle_votes codec node (stepRt crypto st tr id ctx)
          hr with ⟨-, e2, e3⟩ |
        ⟨emsg, esigs, src, d0, proof, val, -, -, -, -, -, -, -, -, -, -, e2, e3,
          -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, e4⟩
      rotate_right
      · rw [e4] at hc; simp at hc
      · rw [e3] at hc
        intro data hd
        rw [e2] at hd ⊢; rw [hpar']
        exact i5 hc data hd
      · obtain ⟨c1, c2⟩ := e3 hc
        intro data hd
        rw [e2] at hd ⊢; rw [hpar', Dafny.Map.get!_insert]
        split
        · rename_i hdd; subst hdd; exact c2
        next hdd =>
          rw [Dafny.Map.mem_insert] at hd
          exact i5 c1 data (hd.resolve_left hdd)

theorem next_isLeader {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat) :
    RelayedVoteImplementation.isLeader (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      tr).nodes[i]!.get! =
    RelayedVoteImplementation.isLeader st.nodes[i]!.get! := by
  rcases nextNode_at crypto (addr := addr) codec st tr
      i with h | ⟨ctx, l, htr, _, _, hok, h⟩ <;> rw [h]
  simp only [Option.get!_some, RelayedVoteImplementation.isLeader,
    RelayedVoteImplementation.leader, handle_params]

theorem invBSignedInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec)
    (hS : SignedEnvelopesInvar codec st) (hret : ¬ CRetiring st tr) :
    SignedEnvelopesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  intro env ⟨he, hsrc, hsome⟩
  rw [hlen] at hsrc; rw [hiss] at hsome
  obtain ⟨-, m2, -, m4⟩ :=
      nextNode_mono crypto (addr := addr) codec st tr env.src (not_retiringStep st tr hret _)
  have mL := next_isLeader crypto (addr := addr) codec st tr
  rcases invBSignedNew crypto (addr := addr) codec st tr env he with hold |
    ⟨dest, ctx, l, -, hd, hsd, hn, hseal⟩
  · obtain ⟨hA, hB⟩ := hS env ⟨hold, hsrc, hsome⟩
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨a, b⟩ := hA hr
      rw [m2 a]; exact ⟨a, b⟩
    · obtain ⟨a, b, c⟩ := hB hr
      rw [m4 b, mL]; exact ⟨a, b, c⟩
  · simp only
      [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
        at hseal
    obtain ⟨tx, htx, i, hi, rfl⟩ := hseal
    have hget : (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec)
        st tr).nodes[dest]!.get! = (RelayedVoteImplementation.handleHelper codec
          st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1 := by
      rw [hn, getElem!_pos _ dest (by simpa using hd)]; simp
    simp only
    rw [hget]
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    have hLd := mL dest
    rw [hget] at hLd
    rcases handle_buffer codec _ _ f1 f2 f3 tx htx with ⟨b1, b2, -⟩ | ⟨-, b2⟩ |
      ⟨pf, c1, c2, b2, -⟩
    · simp only [b2] at hi ⊢
      have : i = 0 := by simp at hi; omega
      subst this
      exact ⟨fun _ => ⟨b1, by simp⟩, fun h => absurd ⟨_, by simp; rfl⟩ h⟩
    · rw [b2] at hi; simp at hi
    · by_cases hl : RelayedVoteImplementation.isLeader st.nodes[dest]!.get! = true
      · simp only [b2, hl, ↓reduceIte] at hi ⊢
        have : i = 0 := by simp at hi; omega
        subst this
        refine ⟨fun ⟨v, hv⟩ => ?_, fun _ => ⟨by rw [hLd]; exact hl, c1, pf, by
          simp [c2]⟩⟩
        have := congrArg codec.dec hv
        simp [c2, invBInv codec h1] at this
      · simp only [b2, hl] at hi; simp at hi

theorem invBSignedRaw {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (hR : SignedRawsInvar codec st) :
    SignedRawsInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  intro env ⟨he, hsrc, hsome⟩
  rw [hlen] at hsrc; rw [hiss] at hsome
  rcases invBSignedNew crypto (addr := addr) codec st tr env he with hold |
    ⟨dest, ctx, l, -, hd, hsd, hn, hseal⟩
  · rw [next_isLeader crypto (addr := addr) codec st tr]
    exact hR env ⟨hold, hsrc, hsome⟩
  · simp only
      [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
        at hseal
    obtain ⟨tx, htx, i, hi, rfl⟩ := hseal
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rw [next_isLeader crypto (addr := addr) codec st tr]
    rcases handle_buffer codec _ _ f1 f2 f3 tx htx with ⟨-, b2, -⟩ | ⟨-, b2⟩ |
      ⟨pf, -, c2, b2, -⟩
    · simp only [b2] at hi ⊢
      have : i = 0 := by simp at hi; omega
      subst this
      simp [invBInv codec h1]
    · rw [b2] at hi; simp at hi
    · by_cases hl : RelayedVoteImplementation.isLeader st.nodes[dest]!.get! = true
      · simp only [b2, hl, ↓reduceIte] at hi ⊢
        have : i = 0 := by simp at hi; omega
        subst this
        simp [c2, invBInv codec h1, hl]
      · simp only [b2, hl] at hi; simp at hi

theorem signed_after_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (env : EnumeratedNetwork.Envelope) (h1 : Codec.Invertible codec) (h2 : env ∈
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.signed) (h3 : env ∉ st.sched.signed) :
    (match tr with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧ env.src = dest
      | .global _ => False) ∧
    (IsRawEnv codec env → match tr with
      | .local_ dest ctx _ =>
        let st' := EnumeratedNetwork.nextState crypto addr
            ((RelayedVoteImplementation.program).handle codec) st tr
        let node := st.nodes[dest]!.get!
        let node' := st'.nodes[dest]!.get!
        ¬ ctx.retire () = true ∧
        node'.send.isSome = true ∧
        env.msg = codec.enc (.rawVote node'.send.get!) ∧
        (node.send.isSome = true → node'.send = node.send)
      | .global _ => True) := by
  rcases invBSignedNew crypto (addr := addr) codec st tr env h2 with hold |
    ⟨dest, ctx, l, htr, hd, hsd, hn, hseal⟩
  · exact absurd hold h3
  subst htr
  simp only
      [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
      at hseal
  obtain ⟨tx, htx, i, hi, rfl⟩ := hseal
  obtain ⟨f1, f2, f3, f5, -⟩ :=
      stepRt_facts crypto st (.local_ dest ctx l) dest ctx
  have hget : (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.get! =
        (RelayedVoteImplementation.handleHelper codec
        st.nodes[dest]!.get!
          (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 := by
    rw [hn, getElem!_pos _ dest (by simpa using hd)]; simp
  cases hr : (stepRt crypto st (.local_ dest ctx l) dest ctx).ctx.retire ()
  case true =>
    rw [handle_retire _ _ _ hr, f3] at htx; simp at htx
  have hr' : ¬ ctx.retire () = true := by rw [← f5, hr]; simp
  refine ⟨⟨hd, hsd, rfl⟩, ?_⟩
  intro hraw
  simp only [hget]
  rcases handle_buffer codec _ _ f1 f2 f3 tx htx with ⟨b1, b2, -⟩ | ⟨-, b2⟩ |
    ⟨_, -, c2, b2, -⟩
  · simp only [b2] at hi ⊢
    have : i = 0 := by simp at hi; omega
    subst this
    exact ⟨hr', b1, by simp, fun hs => handle_send _ _ _ hr hs⟩
  · rw [b2] at hi; simp at hi
  ·
    by_cases hl : RelayedVoteImplementation.isLeader st.nodes[dest]!.get! = true
    · obtain ⟨v, hv⟩ := hraw
      simp only [b2, hl, ↓reduceIte] at hi hv
      have : i = 0 := by simp at hi; omega
      subst this
      have := congrArg codec.dec hv
      simp [c2, invBInv codec h1] at this
    · simp only [b2, hl] at hi; simp at hi

theorem schedHandle_sigsSigned {A N : Type} (s : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition A N) (h : SchedSigsSigned s) :
    SchedSigsSigned (EnumeratedNetwork.schedHandle s tr) := by
  intro evt he m hm
  unfold EnumeratedNetwork.schedHandle at he ⊢
  split at he
  · simp only [Finset.mem_sdiff] at he; exact h evt he.1 m hm
  · split_ifs at he ⊢
    all_goals first | exact h evt he m hm | skip
    all_goals simp_all
  · exact h evt he m hm

theorem schedTransmit_sigsSigned {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (s : EnumeratedNetwork.Schedule) (txs : Finset EnumeratedNetwork.Transmission)
    (src : Nat) (h : SchedSigsSigned s) :
    SchedSigsSigned (EnumeratedNetwork.schedTransmit crypto addr s txs src) := by
  intro evt he m hm
  unfold EnumeratedNetwork.schedTransmit at he ⊢
  split_ifs at he ⊢
  · simp only [Finset.mem_union] at he ⊢
    rcases he with he | he
    · exact Or.inl (h evt he m hm)
    · right
      simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion] at he
      obtain ⟨x, hx, he⟩ := he
      split at he
      · simp only [Finset.mem_singleton] at he
        subst he
        simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion,
          Dafny.Set.mem_ofFn]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact ⟨x, hx, i, hi, by simp [getElem!_pos x.sigs i hi]⟩
      · simp at he
  · simp only [Finset.mem_union]
    exact Or.inl (h evt he m hm)

theorem nextState_sigsSigned {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce)
    (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (h : SchedSigsSigned st.sched) :
    SchedSigsSigned (EnumeratedNetwork.nextState crypto addr handle st tr).sched := by
  unfold EnumeratedNetwork.nextState
  split
  · split
    · exact schedHandle_sigsSigned _ _ h
    · exact schedHandle_sigsSigned _ _ h
    · exact h
  · split
    · split <;> exact h
    · exact schedTransmit_sigsSigned _ _ _ _ _ (schedHandle_sigsSigned _ _ h)

theorem init_sigsSigned (size : Nat) (s : EnumeratedNetwork.Schedule)
    (h : EnumeratedNetwork.InitSched size s) : SchedSigsSigned s := by
  intro evt he
  have := h.2.2.1
  rw [Finset.card_eq_zero] at this
  simp [this] at he

theorem invBIsLeader {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (node : RelayedVoteImplementation.Node LazySignature)
    (h : NodeInvar crypto addr codec st (interpretLeader st.nodes) node) :
    RelayedVoteImplementation.isLeader node = true := by
  obtain ⟨hp, hsz, hid, -⟩ := h
  have h0 : node.params.leader0 = (interpretParams st.nodes).leader0 :=
    congrArg RelayedVoteAPI.PublicParameters.leader0 hp
  have hv : node.params.view = (interpretParams st.nodes).view :=
    congrArg RelayedVoteAPI.PublicParameters.view hp
  simp only [RelayedVoteImplementation.isLeader,
    RelayedVoteImplementation.leader, RelayedVoteAPI.leader, interpretLeader,
    AbstractRelayedVote.leaderOf, beq_iff_eq, hid, hsz, h0, hv]

theorem invBLeaderCertRelayed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (hN : NodesInvar crypto addr codec st)
    (hrel : LeaderCertRelayed codec st) :
    LeaderCertRelayed codec (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr) := by
  have hlen := next_length crypto (addr := addr) codec st tr
  have hsig := invBSigned crypto (addr := addr) codec st tr
  have hL' : interpretLeader (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).nodes =
      interpretLeader st.nodes := by
    simp only [interpretLeader, invBInterpretParams crypto (addr := addr) codec st tr,
      next_length crypto (addr := addr) codec st tr]
  intro hLl' hLs' hc'
  rw [hL'] at hLl' hLs' hc' ⊢
  rw [hlen] at hLl'
  have hLs : st.nodes[interpretLeader st.nodes]!.isSome = true := by
    rw [next_is_some crypto (addr := addr) codec st tr] at hLs'; exact hLs'
  set L := interpretLeader st.nodes with hLdef
  by_cases hc : st.nodes[L]!.get!.cert.isSome = true
  · obtain ⟨env, he, hs, hnr⟩ := hrel hLl' hLs hc
    exact ⟨env, hsig he, hs, hnr⟩
  have hc0 : st.nodes[L]!.get!.cert = none := by
    simpa using hc
  have hinv := hN L ⟨hLl', hLs⟩
  rcases nextState_step crypto (addr := addr) codec st tr with ⟨hn, -⟩ |
      ⟨dest, ctx2, l2, htr2, -, -, -, -, hsch⟩
  · rw [hn] at hc'; exact absurd hc' hc
  rcases nextNode_at crypto (addr := addr) codec st tr L with h | ⟨ctx, l, htr, -, -, -, h⟩
  · rw [h] at hc'; exact absurd hc' hc
  rw [htr] at htr2
  simp only [EnumeratedNetwork.Transition.local_.injEq] at htr2
  obtain ⟨rfl, rfl, rfl⟩ := htr2
  set node := st.nodes[L]!.get! with hnode
  set rt := stepRt crypto st tr L ctx with hrt
  have hcs : (RelayedVoteImplementation.handleHelper codec node
      rt).1.cert.isSome = true := by
    rw [h] at hc'; simpa using hc'
  cases hr : rt.ctx.retire ()
  case true =>
    rw [handle_retire _ _ _ hr] at hcs
    simp [RelayedVoteImplementation.init] at hcs
  have ht := (stepRt_node crypto (addr := addr) st tr L ctx
    hinv.2.2.2.2.2.2.2.2.2.2.1 hinv.2.1).1
  have hsz : 0 < node.params.size := by
    rw [hinv.2.1]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hLl'
  have hlead := invBIsLeader crypto (addr := addr) codec st node hinv
  have htx : EnumeratedNetwork.Transmission.mk (node.params.dir.address! 0)
      (codec.enc (.certificate
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.votedata
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.voters
        none)) [codec.enc (.certificate
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.votedata
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.voters
        none)] ∈
      (RelayedVoteImplementation.handleHelper codec node rt).2 := by
    rcases handle_votes codec node rt hr with
      ⟨-, -, hce⟩ |
      ⟨emsg, esigs, vs, data, proof, val, hevt, hdm, -⟩ |
      ⟨emsg, esigs, vd, vvs, proof, val, hevt, hdm, -⟩
    · rw [hce, hc0] at hcs; simp at hcs
    · exact handle_cert_broadcast_tx codec node rt ht (le_refl _) rfl hc0 hcs emsg
        esigs vs data proof hevt hdm 0 hsz
    · exact handle_cert_adopt_broadcast_tx codec node rt ht (le_refl _) rfl hc0 hcs
        hlead emsg esigs vd vvs proof hevt hdm 0 hsz
  refine ⟨⟨L, codec.enc (.certificate
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.votedata
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.voters
        none)⟩, ?_, rfl, ?_⟩
  · rw [hsch, invBSchedTransmitSigned, invBSchedHandleSigned]
    refine Finset.mem_union_right _ ?_
    unfold EnumeratedNetwork.sealMessages
    refine Finset.mem_biUnion.2 ⟨_, htx, ?_⟩
    simp [Dafny.Set.ofFn]
  · rintro ⟨v, hv⟩
    have h := congrArg codec.dec hv
    simp only [invBInv codec h1] at h
    cases h

theorem invBIsLeaderIff {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (node : RelayedVoteImplementation.Node LazySignature)
    (h : NodeInvar crypto addr codec st id node) :
    RelayedVoteImplementation.isLeader node = true ↔
      id = interpretLeader st.nodes := by
  obtain ⟨hp, hsz, hid, -⟩ := h
  have h0 : node.params.leader0 = (interpretParams st.nodes).leader0 :=
    congrArg RelayedVoteAPI.PublicParameters.leader0 hp
  have hv : node.params.view = (interpretParams st.nodes).view :=
    congrArg RelayedVoteAPI.PublicParameters.view hp
  simp only [RelayedVoteImplementation.isLeader,
    RelayedVoteImplementation.leader, RelayedVoteAPI.leader, interpretLeader,
    AbstractRelayedVote.leaderOf, beq_iff_eq, hid, hsz, h0, hv]

theorem invBLeaderEq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (node : RelayedVoteImplementation.Node LazySignature)
    (h : NodeInvar crypto addr codec st id node) :
    RelayedVoteImplementation.leader node = interpretLeader st.nodes := by
  obtain ⟨hp, hsz, hid, -⟩ := h
  have h0 : node.params.leader0 = (interpretParams st.nodes).leader0 :=
    congrArg RelayedVoteAPI.PublicParameters.leader0 hp
  have hv : node.params.view = (interpretParams st.nodes).view :=
    congrArg RelayedVoteAPI.PublicParameters.view hp
  simp only [RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
    interpretLeader, AbstractRelayedVote.leaderOf, hsz, h0, hv]

section NonLeaderCert
open RelayedVoteImplementation

theorem active_cert_fromLeader (codec : Codec.Bytes Message) (node : Node LazySignature)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h : (handleActive codec node rt).1.cert ≠ node.cert) :
    isLeader node = true ∨
    ∃ emsg esigs votedata voters proof val, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.certificate votedata voters proof) ∧
      certificateFromLeader node rt.sys.verify emsg esigs = true ∧
      (handleActive codec node rt).1.cert =
        some ({ votedata := votedata, voters := voters }, val) := by
  rcases active_votes codec node rt with ⟨-, -, hc⟩ | ⟨_, _, _, _, _, _, -, -, c0, -⟩ |
      ⟨emsg, esigs, votedata, voters, proof, val, hev, hd, -, -, -, -, -, hcert⟩
  · exact absurd hc h
  · exact Or.inl c0
  · right
    refine ⟨emsg, esigs, votedata, voters, proof, val, hev, hd, ?_, hcert⟩
    by_contra hcf
    apply h
    rcases rt with ⟨sys, env, ctx, evt⟩
    simp only at hev hcf
    subst hev
    simp only [handleActive, hd]
    split_ifs <;> simp_all
theorem invBNonLeaderCertSigned {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (hN : NodesInvar crypto addr codec st) (hsr : SignedRawsInvar codec st)
    (hnl : NonLeaderCertSigned codec st) :
    NonLeaderCertSigned codec (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr) := by
  set st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr with hst'
  have hlen : st'.nodes.length = st.nodes.length :=
    next_length crypto (addr := addr) codec st tr
  have hsig := invBSigned crypto (addr := addr) codec st tr
  have hL' : interpretLeader st'.nodes = interpretLeader st.nodes := by
    simp only [hst', interpretLeader, invBInterpretParams crypto (addr := addr) codec st tr,
      next_length crypto (addr := addr) codec st tr]
  intro hLl' hLs' i hil' his' hiL' hci'
  rw [hL'] at hLl' hLs' hiL' ⊢
  rw [hlen] at hLl' hil'
  have his : st.nodes[i]!.isSome = true := by
    rw [hst', next_is_some crypto (addr := addr) codec st tr] at his'; exact his'
  have hLs : st.nodes[interpretLeader st.nodes]!.isSome = true := by
    rw [hst', next_is_some crypto (addr := addr) codec st tr] at hLs'; exact hLs'
  rcases nextNode_at crypto (addr := addr) codec st tr i with heq | ⟨ctx, l, -, -, -, -, heq⟩
  · have hn : st'.nodes[i]!.get! = st.nodes[i]!.get! := by simp only [hst', heq]
    rw [hn] at hci' ⊢
    obtain ⟨p, hp⟩ := hnl hLl' hLs i hil' his hiL' hci'
    exact ⟨p, hsig hp⟩
  set node := st.nodes[i]!.get! with hnode
  have hn : st'.nodes[i]!.get! =
      (handleHelper codec node (stepRt crypto st tr i ctx)).1 := by
    simp only [hst', heq, Option.get!_some, hnode]
  rw [hn] at hci' ⊢
  have hni := hN i ⟨hil', his⟩
  obtain ⟨-, i2, -, -, -, -, -, -, -, -, i11, -⟩ := hN i ⟨hil', his⟩
  have hverify := (stepRt_node crypto (addr := addr) st tr i ctx i11 i2).2
  cases hr : (stepRt crypto st tr i ctx).ctx.retire ()
  case true =>
    rw [handle_retire _ _ _ hr] at hci'
    simp [RelayedVoteImplementation.init] at hci'
  rw [handleActive_eq codec node _ hr] at hci' ⊢
  by_cases hsame : (handleActive codec node (stepRt crypto st tr i ctx)).1.cert = node.cert
  · rw [hsame] at hci' ⊢
    obtain ⟨p, hp⟩ := hnl hLl' hLs i hil' his hiL' hci'
    exact ⟨p, hsig hp⟩
  have hld : isLeader node = false := by
    cases hb : isLeader node
    · rfl
    · exfalso; apply hiL'
      exact (invBIsLeaderIff crypto (addr := addr) codec st i node hni).1 hb
  rcases active_cert_fromLeader codec node _ hsame with hb | ⟨emsg, esigs, votedata, voters, proof,
      val, -, hd, hfl, hcert⟩
  · rw [hld] at hb; exact absurd hb (by decide)
  rw [hcert]
  simp only [Option.get!_some]
  simp only [certificateFromLeader, hld, Bool.false_or, Bool.and_eq_true] at hfl
  obtain ⟨-, hv⟩ := hfl
  rw [hverify, EnumeratedNetwork.nodeVerify_eq_true_iff] at hv
  have hv2 := hv.2
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv2
  rw [invBLeaderEq crypto (addr := addr) codec st i node hni] at hv2
  have hmem := hv2.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hLl',
    by
      have h0 := hLs
      rw [getElem!_pos st.nodes (interpretLeader st.nodes) hLl'] at h0
      simp [EnumeratedNetwork.honestNodes, List.getElem?_eq_getElem hLl', h0]⟩
  have hcan := (hsr _ ⟨hmem, hLl', hLs⟩).2.2
  simp only [hd, Option.get!_some] at hcan
  refine ⟨proof, ?_⟩
  rw [← hcan]
  exact hsig hmem

end NonLeaderCert

theorem reachable_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  obtain ⟨hN, hS, hP, hQ, hSS, hLR, hNL⟩ := h2
  refine ⟨fun id hid => invBNodeInvar crypto (addr := addr) codec st tr hN id hid,
    invBSignedRaw crypto (addr := addr) codec st tr h1 hS,
    fun evt => reachable_pendingMessageInvar crypto (addr := addr) codec st tr evt h1
      hN (hP evt), ?_, nextState_sigsSigned crypto addr _ st tr hSS,
    invBLeaderCertRelayed crypto (addr := addr) codec st tr h1 hN hLR,
    invBNonLeaderCertSigned crypto (addr := addr) codec st tr hN hS hNL⟩
  rw [next_length crypto (addr := addr) codec st tr, (next_honest crypto (addr := addr) codec st tr).2]
  exact hQ

theorem reachable_signedEnvelopesInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedEnvelopesInvar codec st) (h4 : ¬ CRetiring st tr) :
    SignedEnvelopesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) :=
  invBSignedInvar crypto (addr := addr) codec st tr h1 h3 h4

theorem chooseVote_spec (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (signed : Finset EnumeratedNetwork.Envelope) (id : NodeID) :
    ((chooseVote codec signed id).isSome = true ↔
      ∃ v : ViewValue,
        ({ src := id, msg := codec.enc
            (.rawVote v) } : EnumeratedNetwork.Envelope) ∈
          signed) ∧
    (∀ v, chooseVote codec signed id = some v →
      ({ src := id, msg := codec.enc
          (.rawVote v) } : EnumeratedNetwork.Envelope) ∈
        signed) := by
  unfold chooseVote
  split
  next h =>
    refine ⟨by simp [h], fun v hv => ?_⟩
    simp only [Option.some.injEq] at hv
    rw [← hv]; exact Classical.choose_spec h
  next h => exact ⟨by simp [h], fun v hv => by simp at hv⟩

theorem mem_signedBy (st : RelayedNetwork.State) (id : NodeID)
    (env : EnumeratedNetwork.Envelope) :
    env ∈ signedBy st id ↔ env ∈ st.sched.signed ∧ env.src = id := by
  simp [signedBy]

theorem rawVote_inj (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (h : Codec.Invertible codec) (v w : ViewValue)
    (he : codec.enc (.rawVote v) = codec.enc (.rawVote w)) : v = w := by
  have := congrArg codec.dec he
  rw [invBInv codec h, invBInv codec h] at this
  simpa using this

theorem signed_sendOf {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (env : EnumeratedNetwork.Envelope) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st) (h3 : SignedRawsInvar codec st)
    (h4 : SignedVotesInvar codec st) (h5 : env ∈ st.sched.signed)
    (h6 : env.src < st.nodes.length ∧ st.nodes[env.src]!.isSome = true)
    (hraw : IsRawEnv codec env) :
    (sendOf codec st env.src st.nodes[env.src]!.get!).isSome = true ∧
    env.msg = codec.enc
      (.rawVote (sendOf codec st env.src st.nodes[env.src]!.get!).get!) := by
  obtain ⟨hsrc, hsome⟩ := h6
  set id := env.src with hid
  set node := st.nodes[id]!.get! with hnode
  obtain ⟨-, -, -, -, -, i6, -, -, -, -⟩ := h2 id ⟨hsrc, hsome⟩
  cases hs : node.send with
  | some x =>
    have hso : sendOf codec st id node = some x := by simp [sendOf, hs]
    rw [hso]
    have h0 := i6 (by rw [hs]; rfl)
    rw [hs] at h0
    have := h4 env ⟨id, codec.enc (.rawVote x)⟩ ⟨h5, h0, rfl, hsrc, hsome⟩
      hraw ⟨x, rfl⟩
    exact ⟨rfl, this⟩
  | none =>
    obtain ⟨v0, hv0⟩ := hraw
    have hmem :
        ({ src := id, msg := codec.enc
            (.rawVote v0) } : EnumeratedNetwork.Envelope) ∈
        signedBy st id := by
      rw [mem_signedBy]
      refine ⟨?_, rfl⟩
      have : env = { src := id, msg := codec.enc (.rawVote v0) } := by
        cases env
        simp only [EnumeratedNetwork.Envelope.mk.injEq]
        exact ⟨hid.symm, hv0⟩
      rw [← this]; exact h5
    obtain ⟨hc1, hc2⟩ := chooseVote_spec codec (signedBy st id) id
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hc1.2 ⟨v0, hmem⟩)
    have hso : sendOf codec st id node = some v := by simp [sendOf, hs, hv]
    rw [hso]
    have h1' := (mem_signedBy st id _).1 (hc2 v hv)
    exact ⟨rfl, h4 env _ ⟨h5, h1'.1, rfl, hsrc, hsome⟩ ⟨v0, hv0⟩ ⟨v, rfl⟩⟩

theorem sendOf_signed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (id : NodeID) (v : ViewValue)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto addr codec st)
    (h3 : SignedRawsInvar codec st) (h4 : SignedVotesInvar codec st)
    (h5 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h6 : SignedVote codec st id v) :
    sendOf codec st id st.nodes[id]!.get! = some v := by
  obtain ⟨a, b⟩ := signed_sendOf crypto (addr := addr) codec st ⟨id, codec.enc (.rawVote v)⟩
      h1 h2 h3 h4 h6 h5 ⟨v, rfl⟩
  simp only at a b
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 a
  rw [hx] at b ⊢
  rw [rawVote_inj codec h1 v x b]

theorem sendOf_signedVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID)
    (h : NodeInvar crypto addr codec st id st.nodes[id]!.get!) (x : ViewValue)
    (hx : sendOf codec st id st.nodes[id]!.get! = some x) :
      SignedVote codec st id x := by
  obtain ⟨-, -, -, -, -, i6, -, -⟩ := h
  unfold sendOf at hx
  split at hx
  next hs =>
    have := i6 hs
    rw [hx] at this; exact this
  · exact ((mem_signedBy st id _).1 ((chooseVote_spec codec _ id).2 x hx)).1

theorem durable_send_stable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (h3 : SignedVotesInvar codec
      (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : (sendOf codec st id st.nodes[id]!.get!).isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    sendOf codec st' id st'.nodes[id]!.get! =
      sendOf codec st id st.nodes[id]!.get! := by
  intro st'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h5
  have hni := h2.1 id h4
  have hsv : SignedVote codec st id x :=
      sendOf_signedVote crypto (addr := addr) codec st id hni x hx
  have hsv' : SignedVote codec st' id x := invBSigned crypto (addr := addr) codec st tr hsv
  have h2' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
  have h4' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true := by
    rw [next_length crypto (addr := addr) codec st tr, next_is_some crypto (addr := addr) codec st tr]; exact
        h4
  rw [hx]
  exact sendOf_signed crypto (addr := addr) codec st' id x h1 h2'.1 h2'.2.1 h3 h4' hsv'

theorem computeSend_monotonic {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedVotesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr)) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
    (AbstractRelayedVote.computeSend ast.nodes).isSome = true →
      AbstractRelayedVote.computeSend ast.nodes =
        AbstractRelayedVote.computeSend ast'.nodes := by
  intro st' ast ast' hsome
  have hinvert := h1
  have hinv := h2
  have hlen : ast.nodes.length = st.nodes.length :=
      interp_nodes_length codec cparams st
  have hlen' : ast'.nodes.length = st.nodes.length :=
    (interp_nodes_length codec cparams st').trans
      (next_length crypto (addr := addr) codec st tr)
  have hiss : ∀ i : Nat, ast.nodes[i]!.isSome = st.nodes[i]!.isSome :=
    fun i => (interp_nodesAt codec cparams st i).1
  have hiss' : ∀ i : Nat, ast'.nodes[i]!.isSome = st.nodes[i]!.isSome :=
      fun i =>
    ((interp_nodesAt codec cparams st' i).1).trans
        (next_is_some crypto (addr := addr) codec st tr i)
  have hhon : AbstractRelayedVote.seqHonest ast.nodes =
      AbstractRelayedVote.seqHonest ast'.nodes :=
    (honestNodes_eq _ _ (hlen.trans hlen'.symm)
        (fun i => (hiss i).trans (hiss' i).symm)).2
  have hsend : ∀ i : Nat, i < st.nodes.length →
      (AbstractRelayedVote.nodesSends ast.nodes)[i]!.isSome = true →
      (AbstractRelayedVote.nodesSends ast'.nodes)[i]! =
        (AbstractRelayedVote.nodesSends ast.nodes)[i]! := by
    intro i hi hs
    rw [nodesSends_at _ i (by omega)] at hs ⊢
    rw [nodesSends_at _ i (by omega)]
    split at hs
    next h1 =>
      have h2 : ast'.nodes[i]!.isSome = true := by rw [hiss']; rwa [hiss] at h1
      have hst : st.nodes[i]!.isSome = true := by rwa [hiss] at h1
      have hga :
          ast.nodes[i]!.get!.send = sendOf codec st i st.nodes[i]!.get! := by
        have := (interp_nodesAt codec cparams st i).2 hst
        exact congrArg (·.send) this
      have hga' : ast'.nodes[i]!.get!.send =
          sendOf codec st' i st'.nodes[i]!.get! := by
        have := (interp_nodesAt codec cparams st' i).2 (by rwa [next_is_some])
        exact congrArg (·.send) this
      rw [ite_eq_left h1, ite_eq_left h2, hga, hga']
      rw [hga] at hs
      exact durable_send_stable crypto (addr := addr) codec cparams st tr i hinvert hinv
          h3 ⟨hi, hst⟩ hs
    · simp at hs
  set sends := AbstractRelayedVote.nodesSends ast.nodes with hsends
  set hc := Partition.count (AbstractRelayedVote.seqHonest ast.nodes) with hhc
  set id := SeqUtil.find (SpecLibrary.honestMajorities hc sends) with hid
  have hcs : AbstractRelayedVote.computeSend ast.nodes =
      if id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true then
        ast.nodes[id]!.get!.send
      else none := ifHonest_eq_ite_get! _ _ _ _
  have hidl : id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true := by
    by_contra hc'; rw [hcs, ite_eq_right hc'] at hsome; simp at hsome
  have hcs' : AbstractRelayedVote.computeSend ast.nodes = sends[id]! := by
    rw [hcs, ite_eq_left hidl, hsends, nodesSends_at _ id hidl.1,
        ite_eq_left hidl.2]
  rw [hcs'] at hsome ⊢
  have hmlen : (SpecLibrary.honestMajorities hc sends).length =
      st.nodes.length := by
    simp [SpecLibrary.honestMajorities, hsends, AbstractRelayedVote.nodesSends,
        hlen]
  have hm : (SpecLibrary.honestMajorities hc sends)[id]! = true := by
    rw [getElem!_pos _ id (by omega)]; exact (SeqUtil.find_spec _).2 (by omega)
  have hmaj : Quorum.majority hc
      (Partition.count (SpecLibrary.seqMatch sends sends[id]!)) = true := by
    rw [getElem!_pos _ id (by omega)] at hm
    rw [getElem!_pos sends id
        (by simp [hsends, AbstractRelayedVote.nodesSends]; omega)]
    simp [SpecLibrary.honestMajorities] at hm
    exact hm.2
  set sends' := AbstractRelayedVote.nodesSends ast'.nodes with hsends'
  have hid' : sends'[id]! = sends[id]! := hsend id (by omega) hsome
  have hsub : Partition.sub_ (SpecLibrary.seqMatch sends sends[id]!)
      (SpecLibrary.seqMatch sends' sends'[id]!) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [SpecLibrary.seqMatch, hsends, hsends',
                AbstractRelayedVote.nodesSends,
      hlen, hlen'], fun i h h' hi => ?_⟩
    have hil : i < st.nodes.length := by
      simpa [SpecLibrary.seqMatch, hsends, AbstractRelayedVote.nodesSends, hlen]
          using h
    have hl1 : i < sends.length := by
      simp [hsends, AbstractRelayedVote.nodesSends]; omega
    have hl2 : i < sends'.length := by
      simp [hsends', AbstractRelayedVote.nodesSends]; omega
    simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, decide_eq_true_eq,
               Fin.getElem_fin] at hi ⊢
    have e1 : sends[i] = sends[i]! := (getElem!_pos sends i hl1).symm
    have e2 : sends'[i] = sends'[i]! := (getElem!_pos sends' i hl2).symm
    rw [e1] at hi; rw [e2, hid', hsend i hil (by rw [hi]; exact hsome), hi]
  have hmaj' : Quorum.majority hc
      (Partition.count (SpecLibrary.seqMatch sends' sends'[id]!)) = true :=
    Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ hsub) hmaj
  have hm' : (SpecLibrary.honestMajorities
      (Partition.count (AbstractRelayedVote.seqHonest ast'.nodes))
        sends')[id]! = true := by
    rw [← hhon, ← hhc]
    rw [getElem!_pos _ id (by simp [SpecLibrary.honestMajorities, hsends',
      AbstractRelayedVote.nodesSends]; omega)]
    have hl' : id < sends'.length := by
      simp [hsends', AbstractRelayedVote.nodesSends]; omega
    rw [getElem!_pos sends' id hl'] at hmaj' hid'
    simp only [SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
      Bool.and_eq_true, Fin.getElem_fin]
    exact ⟨by rw [hid']; exact hsome, hmaj'⟩
  have hidl' :
      id < ast'.nodes.length := by rw [hlen']; rw [hlen] at hidl; exact hidl.1
  rw [nodesSends_unique ast'.nodes id hidl' hm' (by rw [hid']; exact hsome)]
  exact hid'.symm

theorem signedBy_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (h1 : Codec.Invertible codec)
    (h2 :
        ¬ (match tr with | .local_ dest _ _ => dest = id | .global _ => False))
      :
    signedBy (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr)
      id = signedBy st id := by
  ext env
  rw [mem_signedBy, mem_signedBy]
  constructor
  · rintro ⟨he, hsrc⟩
    refine ⟨?_, hsrc⟩
    by_contra hn
    have := (signed_after_step crypto (addr := addr) codec st tr env h1 he hn).1
    apply h2
    cases tr with
    | global g => exact this.elim
    | local_ dest ctx l => simp only at this ⊢; rw [← this.2.2, hsrc]
  · rintro ⟨he, hsrc⟩
    exact ⟨invBSigned crypto (addr := addr) codec st tr he, hsrc⟩

theorem chooseVote_congr (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (s s' : Finset EnumeratedNetwork.Envelope) (id : NodeID)
    (h : ∀ v : ViewValue,
      ({ src := id, msg := codec.enc (.rawVote v) } :
        EnumeratedNetwork.Envelope) ∈ s ↔
      ({ src := id, msg := codec.enc (.rawVote v) } :
        EnumeratedNetwork.Envelope) ∈ s') :
    chooseVote codec s id = chooseVote codec s' id := by
  have hs : ∀ P Q : ViewValue → Prop, P = Q →
      (if h : ∃ v, P v then some (Classical.choose h) else none) =
      (if h : ∃ v, Q v then some (Classical.choose h) else none) := by
    intro P Q e; subst e; rfl
  exact hs _ _ (funext fun v => propext (h v))

theorem signedBy_stepped {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec)
    (h2 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    match tr with
    | .local_ dest _ _ =>
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      st'.nodes[dest]!.get!.send.isNone = true →
          chooseVote codec (signedBy st' dest) dest =
            chooseVote codec (signedBy st dest) dest
    | .global _ => True := by
  cases tr with
  | global g => exact h2.elim
  | local_ dest ctx l =>
    intro hnone
    apply chooseVote_congr
    intro v
    rw [mem_signedBy, mem_signedBy]
    constructor
    · rintro ⟨he, hsrc⟩
      refine ⟨?_, hsrc⟩
      by_contra hn
      have := (signed_after_step crypto (addr := addr) codec st _ _ h1 he hn).2
        ⟨v, rfl⟩
      simp only at this
      have h' := this.2.1
      rw [Option.isNone_iff_eq_none] at hnone
      rw [hnone] at h'; simp at h'
    · rintro ⟨he, hsrc⟩
      exact ⟨invBSigned crypto (addr := addr) codec st _ he, hsrc⟩

theorem signedBy_unchanged {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (id : Nat)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hnone : (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      tr).nodes[id]!.get!.send.isNone = true) :
    chooseVote codec (signedBy (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr)
      id) id = chooseVote codec (signedBy st id) id := by
  by_cases hloc :
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)
  · cases tr with
    | global g => exact hloc.elim
    | local_ dest ctx l =>
      simp only at hloc
      subst hloc
      exact signedBy_stepped crypto (addr := addr) codec st (.local_ dest ctx l) h1 hid hnone
  · rw [signedBy_other crypto (addr := addr) codec st tr id h1 hloc]

theorem reachable_retiredReset {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : RetiredReset codec st)
    (h4 : match tr with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          RetiredOf codec st dest st.nodes[dest]!.get! → ctx.retire () = true
      | .global _ => True) :
    RetiredReset codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  intro id ⟨hi, hs⟩ hret'
  rw [next_length crypto (addr := addr) codec st tr] at hi
  rw [next_is_some crypto (addr := addr) codec st tr] at hs
  have hnone' := hret'.1
  have hsb := signedBy_unchanged crypto (addr := addr) codec st tr h1 id ⟨hi, hs⟩ hnone'
  have hch : (chooseVote codec (signedBy st id) id).isSome = true := by
    rw [← hsb]; exact hret'.2
  rcases nextNode_at crypto (addr := addr) codec st tr
      id with heq | ⟨ctx, l, htr, -, -, hok, heq⟩
  · have hn : (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[id]!.get! = st.nodes[id]!.get! := by rw [heq]
    rw [hn] at hnone' ⊢
    exact h3 id ⟨hi, hs⟩ ⟨hnone', hch⟩
  · have hn : (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[id]!.get! =
          (RelayedVoteImplementation.handleHelper codec st.nodes[id]!.get!
          (stepRt crypto st tr id ctx)).1 := by rw [heq]; simp
    rw [hn] at hnone' ⊢
    obtain ⟨-, -, -, f5, -⟩ := stepRt_facts crypto st tr id ctx
    cases hr : (stepRt crypto st tr id ctx).ctx.retire ()
    case true =>
      rw [handle_retire _ _ _ hr]
      exact ⟨rfl, rfl⟩
    have hnr : ¬ RetiredOf codec st id st.nodes[id]!.get! := by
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

theorem reachable_signedVotesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedVotesInvar codec st)
    (h4 : match tr with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          RetiredOf codec st dest st.nodes[dest]!.get! → ctx.retire () = true
      | .global _ => True) :
    SignedVotesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  have key : ∀ envn envo : EnumeratedNetwork.Envelope, envn ∈
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.signed →
      envn ∉ st.sched.signed →
      envo ∈ (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.signed →
      envo.src = envn.src → IsRawEnv codec envn → IsRawEnv codec envo →
      envn.msg = envo.msg := by
    intro envn envo hn hnn ho hsrc hrn hro
    obtain ⟨a, b⟩ := signed_after_step crypto (addr := addr) codec st tr envn h1 hn hnn
    cases tr with
    | global g => exact a.elim
    | local_ dest ctx l =>
      simp only at a b h4
      obtain ⟨hd, hsd, hsn⟩ := a
      obtain ⟨hr, hs', hm, hkeep⟩ := b hrn
      rw [hm]
      by_cases hoo : envo ∈ st.sched.signed
      ·
        obtain ⟨v0, hv0⟩ := hro
        · have hmem : ({ src := dest, msg := codec.enc (.rawVote v0) } :
              EnumeratedNetwork.Envelope) ∈ signedBy st dest := by
            rw [mem_signedBy]
            refine ⟨?_, rfl⟩
            have : envo = { src := dest, msg := codec.enc (.rawVote v0) } := by
              cases envo
              simp only [EnumeratedNetwork.Envelope.mk.injEq]
              exact ⟨hsrc.trans hsn, hv0⟩
            rw [← this]; exact hoo
          have hch :=
              (chooseVote_spec codec (signedBy st dest) dest).1.2 ⟨v0, hmem⟩
          have hsend : st.nodes[dest]!.get!.send.isSome = true := by
            by_contra hc
            exact hr (h4 ⟨hd, hsd, by simpa using hc, hch⟩)
          obtain ⟨-, -, -, -, -, i6, -, -⟩ := h2.1 dest ⟨hd, hsd⟩
          have h0 := i6 hsend
          rw [hkeep hsend]
          exact (h3 envo _ ⟨hoo, h0, by rw [hsrc, hsn], by rw [hsrc, hsn]; exact
                                                            hd,
            by rw [hsrc, hsn]; exact hsd⟩ ⟨v0, hv0⟩ ⟨_, rfl⟩).symm
      · obtain ⟨-, b'⟩ := signed_after_step crypto (addr := addr) codec st _ envo h1 ho hoo
        simp only at b'
        exact (b' hro).2.2.1.symm
  intro env1 env2 ⟨he1, he2, hsrc, hl, hsm⟩ hr1 hr2
  rw [next_length crypto (addr := addr) codec st tr] at hl
  rw [next_is_some crypto (addr := addr) codec st tr] at hsm
  by_cases ho1 : env1 ∈ st.sched.signed
  · by_cases ho2 : env2 ∈ st.sched.signed
    · exact h3 env1 env2 ⟨ho1, ho2, hsrc, hl, hsm⟩ hr1 hr2
    · exact (key env2 env1 he2 ho2 he1 hsrc hr2 hr1).symm
  · exact key env1 env2 he1 ho1 he2 hsrc.symm hr1 hr2

theorem reachable_pendingVoteInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st) (h3 : PendingVoteInvar codec st evt)
    (h4 : ¬ CRetiring st tr) : PendingVoteInvar codec
        (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) evt := by
  obtain ⟨-, -, -, hpend⟩ := invBStep crypto (addr := addr) codec st tr
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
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
    set n' := (RelayedVoteImplementation.handleHelper codec node
      (stepRt crypto st tr dest ctx)) with hn
    have hget : st'.nodes[evt.src]!.get! = n'.1 := by
      rw [hn', hsrc, getElem!_pos _ dest (by simpa using hd)]; simp
    have hid : node.params.id = dest := (h2 dest ⟨hd, hsome⟩).2.2.1
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    rw [hget, emsg, esigs, hsrc]
    rcases handle_buffer codec node _ f1 f2 f3 tx
        htx with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨p, -, b1, -, -⟩
    · rw [hid] at b3
      rcases b3 with b3 | ⟨v1, b3⟩
      · rw [b3]; exact fun _ => ⟨b1, Or.inl rfl, b2⟩
      · rw [b3]; exact fun _ => ⟨b1, Or.inr ⟨v1, rfl⟩, b2⟩
    · rw [hid] at b1
      rw [b1, invBInv codec h1]
      exact False.elim
    ·
      rw [b1, invBInv codec h1]
      exact False.elim

theorem reachable_pendingCertificateInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingCertificateInvar codec st evt)
    (h4 : ¬ CRetiring st tr) : PendingCertificateInvar codec
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr) evt := by
  obtain ⟨-, -, -, hpend⟩ := invBStep crypto (addr := addr) codec st tr
  have hlen := next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
    with hst'
  have hleader : interpretLeader st'.nodes = interpretLeader st.nodes := by
    simp only [interpretLeader, st', invBInterpretParams crypto (addr := addr) codec st tr,
      next_length crypto (addr := addr) codec st tr]
  intro ⟨hin, hsl, hss, hdl, hds, hdec⟩
  rw [hlen] at hsl hdl; rw [hiss] at hss hds
  rcases hpend evt hin with hold |
    ⟨dest, ctx, l, htr, hd, hsome, hstable, hcr, hsrc, hn', tx, htx,
        edest, emsg, esigs⟩
  · obtain ⟨-, -, m3, m4⟩ :=
        nextNode_mono crypto (addr := addr) codec st tr evt.src (not_retiringStep st tr h4 _)
    intro hv
    obtain ⟨s1, s2, s3⟩ := h3 ⟨hold, hsl, hss, hdl, hds, hdec⟩ hv
    refine ⟨by rw [m4 s1]; exact s1, ?_, by rw [hleader]; exact s3⟩
    rcases s2 with ⟨s2a, s2⟩ | ⟨v1, v2⟩
    · left; rw [m4 s1, hleader]; exact ⟨s2a, s2⟩
    · right; rw [m4 s1, m3 v1]; exact ⟨v1, v2⟩
  · set node := st.nodes[dest]!.get! with hnode
    set n' := (RelayedVoteImplementation.handleHelper codec node
      (stepRt crypto st tr dest ctx)) with hn
    have hget : st'.nodes[evt.src]!.get! = n'.1 := by
      rw [hn', hsrc, getElem!_pos _ dest (by simpa using hd)]; simp
    have hid : node.params.id = dest := (h2 dest ⟨hd, hsome⟩).2.2.1
    obtain ⟨f1, f2, f3, -, -⟩ := stepRt_facts crypto st tr dest ctx
    have hLiff : (evt.src = interpretLeader st'.nodes) ↔
        RelayedVoteImplementation.isLeader node = true := by
      obtain ⟨i1, i2, i3, -⟩ := h2 dest ⟨hd, hsome⟩
      have key : RelayedVoteImplementation.leader node =
          interpretLeader st.nodes := by
        simp only [RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
          interpretLeader, AbstractRelayedVote.leaderOf, ← i1]
        rw [show st.nodes.length = node.params.size from i2.symm]
      rw [hleader, hsrc, ← key, ← i3]
      simp only [RelayedVoteImplementation.isLeader, beq_iff_eq]
      exact Iff.rfl
    rw [hget, emsg, esigs]
    rcases handle_buffer codec node _ f1 f2 f3 tx
        htx with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨p, b1, b2, b3, b4⟩
    ·
      rw [hid] at b3
      rcases b3 with b3 | ⟨v1, b3⟩ <;>
        (rw [b3, invBInv codec h1]; exact False.elim)
    ·
      rw [b1, invBInv codec h1]
      exact False.elim
    · rw [b2]
      rcases b4 with ⟨rfl, hl⟩ | ⟨v1, rfl⟩
      ·
        obtain ⟨i1, i2, i3, -⟩ := h2 dest ⟨hd, hsome⟩
        have hdl' : evt.src = interpretLeader st'.nodes := by
          rw [hleader, hsrc, ← i3]
          simp only [RelayedVoteImplementation.isLeader, beq_iff_eq] at hl
          rw [hl]
          simp only [RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
            interpretLeader, AbstractRelayedVote.leaderOf, ← i1]
          rw [show st.nodes.length = node.params.size from i2.symm]
        exact fun _ => ⟨b1, Or.inl ⟨hdl', rfl⟩, by rw [b3, b2]; simp [hLiff]⟩
      · exact fun _ => ⟨b1, Or.inr ⟨v1, rfl⟩, by rw [b3, b2]; simp [hLiff]⟩

theorem nextState_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).nodes
      = st.nodes.set dest (some (RelayedVoteImplementation.handleHelper codec
          st.nodes[dest]!.get!
            (stepRt crypto st (.local_ dest ctx l) dest ctx)).1) ∧
    (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).sched = EnumeratedNetwork.schedTransmit crypto addr
          (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
              (stepRt crypto st (.local_ dest ctx l) dest ctx)).2 dest := by
  constructor
  · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
        Option.get_eq_get!]
    rfl
  · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false,
        Option.get_eq_get!]
    rfl

theorem retiringStep_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h1 : Codec.Invertible codec)
    (hr : CRetiring st (.local_ dest ctx l))
    (hd : dest < st.nodes.length) (hsd : st.nodes[dest]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      (.local_ dest ctx l)
    st'.nodes[dest]!.get! =
      RelayedVoteImplementation.init st.nodes[dest]!.get!.params ∧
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
      RelayedVoteImplementation.init st.nodes[dest]!.get!.params := by
    simp only [st', hn, handle_retire _ _ _ hr']
    rw [getElem!_pos _ dest (by simpa using hd)]; simp
  have hsg : st'.sched.signed = st.sched.signed := by
    simp only [st', hs, handle_retire _ _ _ hr', f3, invBSchedTransmitSigned,
      invBSchedHandleSigned]
    simp [EnumeratedNetwork.sealMessages]
  exact ⟨hnode, hsg, by simp only [signedBy, hsg]⟩

theorem retiring_deadline_none {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : CRetiring st tr)
    (h4 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    (interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr)).isNone = true := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨hd, hsd⟩ := h4
    obtain ⟨hnode, -, -⟩ :=
        retiringStep_facts crypto (addr := addr) codec st dest ctx l h1 h3 hd hsd
    set st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      (.local_ dest ctx l) with hst'
    have hd' : dest < st'.nodes.length := by rw [next_length]; exact hd
    have hsd' :
        st'.nodes[dest]!.isSome = true := by rw [next_is_some]; exact hsd
    simp only [interpretDeadline]
    split_ifs with c1 c2 c3 <;> try rfl
    · exfalso
      obtain ⟨hstab, -, hs0, hun⟩ := c3
      rcases hun with hun | hLH
      swap
      ·
        have := hLH.2.2 dest hd' hsd'
        rw [hnode] at this
        simp [RelayedVoteImplementation.init] at this
      cases hch : chooseVote codec (signedBy st' dest) dest with
      | some v =>
        have hmem :=
            (mem_signedBy st' dest _).1 ((chooseVote_spec codec _ dest).2 v hch)
        have := hstab.2.1 _ ⟨hmem.1, hd', hsd'⟩
        rw [hnode] at this
        simp [RelayedVoteImplementation.init] at this
      | none =>
        have := (forall_honestNode_iff_get! _ dest _).1 (hun dest)
            ⟨by rw [interp_nodes_length]; exact hd', by
          rw [(interp_nodesAt codec cparams st' dest).1]; exact hsd'⟩
        rw [(interp_nodesAt codec cparams st' dest).2 hsd'] at this
        simp only [interpretNodeHelper, sendOf, hnode,
          RelayedVoteImplementation.init,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hch] at this
        rw [← this] at hs0; simp at hs0

theorem certCountAnd (a b : Partition.T) (h : a.length = b.length) :
    Partition.count a + Partition.count b ≤
      Partition.count (Partition.and_ a b) + a.length := by
  rw [Partition.and_eq h]
  induction a generalizing b with
  | nil => simp [Partition.count_nil]; cases b <;>
            simp_all [Partition.count_nil]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have := ih b (by simpa using h)
      simp only [List.zipWith_cons_cons, Partition.count_cons, List.length_cons]
      cases x <;> cases y <;> simp <;> omega

theorem certVoterPartitionAt (n : Nat)
    (voters : List (NodeID × Signature)) (i : Nat) (h : i < n) :
    (voterPartition n voters)[i]! =
      decide (i ∈ RelayedVoteImplementation.voterIDs voters) := by
  rw [getElem!_pos _ i (by simp [voterPartition]; exact h)]
  simp [voterPartition]

theorem certSeqHonestAt {T : Type} (nodes : List (Option T)) (i : Nat)
    (h : i < nodes.length) :
    (AbstractRelayedVote.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i
      (by simp [AbstractRelayedVote.seqHonest,
          EnumeratedNetwork.honestNodes]; exact h)]
  simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
      getElem!_pos nodes i h]

theorem certHonestVoter {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (cert : RelayedVoteImplementation.Certificate) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (hsv : SignedVotesInvar codec st)
    (h4 : ∀ i : Nat, i < cert.voters.length →
      EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        cert.voters[i]!.1 cert.votedata cert.voters[i]!.2 () =
          true) (i : Nat) (hi : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome = true)
    (hv : i ∈ RelayedVoteImplementation.voterIDs cert.voters)
    (hrv : ∃ v, codec.dec cert.votedata = some (.rawVote v)) :
    (sendOf codec st i st.nodes[i]!.get!).isSome = true ∧
    codec.dec cert.votedata =
      some (.rawVote (sendOf codec st i st.nodes[i]!.get!).get!) := by
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hv
  obtain ⟨k, hk, hki⟩ := hv
  have hver := h4 k hk
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq, hki] at hver
  have hhon : (EnumeratedNetwork.honestNodes st.nodes)[i]! = true := by
    rw [← convert_seqHonest st.nodes i hi, certSeqHonestAt st.nodes i hi, hs]
  have hmem := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hi, hhon⟩
  have hraw : IsRawEnv codec ⟨i, cert.votedata⟩ := by
    obtain ⟨v, hv⟩ := hrv
    obtain ⟨-, -, d3⟩ := h2.2.1 ⟨i, cert.votedata⟩ ⟨hmem, hi, hs⟩
    exact ⟨v, by simpa [hv] using d3⟩
  obtain ⟨hsend, hmsg⟩ :=
    signed_sendOf crypto (addr := addr) codec st ⟨i, cert.votedata⟩ h1 h2.1 h2.2.1 hsv
    hmem ⟨hi, hs⟩ hraw
  refine ⟨hsend, ?_⟩
  simp only at hmsg
  rw [hmsg]
  exact invBInv codec h1 _

theorem certSendsAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (i : Nat) (hi : i < st.nodes.length) : (AbstractRelayedVote.nodesSends
        (ProofBuilder.interpretNodes interpretNode codec cparams st))[i]! =
      if st.nodes[i]!.isSome =
        true then sendOf codec st i st.nodes[i]!.get! else none := by
  rw [nodesSends_at _ i (by rw [interp_nodes_length]; exact hi)]
  have h := interp_nodesAt codec cparams st i
  rw [h.1]
  split
  · rename_i hs; rw [h.2 hs]; rfl
  · rfl

theorem certSeqHonestInterp
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature)) :
    AbstractRelayedVote.seqHonest
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      = AbstractRelayedVote.seqHonest st.nodes := by
  have hl := interp_nodes_length codec cparams st
  apply List.ext_getElem
  · simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes, hl]
  · intro i h h'
    have hi : i < st.nodes.length := by
      simpa [AbstractRelayedVote.seqHonest,
          EnumeratedNetwork.honestNodes] using h'
    have := (interp_nodesAt codec cparams st i).1
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at this
    simpa [AbstractRelayedVote.seqHonest,
        EnumeratedNetwork.honestNodes] using this

theorem certMatchesGlobalSend {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (cert : RelayedVoteImplementation.Certificate)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hsv : SignedVotesInvar codec st) (h3 : Quorum.supermajority st.nodes.length
      (Partition.count (voterPartition st.nodes.length cert.voters)) = true)
    (h4 : ∀ i : Nat, i < cert.voters.length →
      EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        cert.voters[i]!.1 cert.votedata cert.voters[i]!.2 () = true)
    (hrv : ∃ v, codec.dec cert.votedata = some (.rawVote v)) :
    (codec.dec cert.votedata).isSome = true ∧ (match
        (codec.dec cert.votedata).get! with | .rawVote .. =>
                                             True | _ => False) ∧
    (let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st;
      (AbstractRelayedVote.computeSend ast.nodes).isSome = true) ∧
    (let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st; (match
        (codec.dec cert.votedata).get! with | .rawVote val =>
                                             val | _ => default) =
        (AbstractRelayedVote.computeSend ast.nodes).get!) := by
  set n := st.nodes.length with hn
  set hpart := AbstractRelayedVote.seqHonest st.nodes with hhpart
  set vpart := voterPartition n cert.voters with hvpart
  have hlh : hpart.length = n := by
    simp [hhpart, AbstractRelayedVote.seqHonest,
        EnumeratedNetwork.honestNodes, hn]
  have hlv : vpart.length = n := by simp [hvpart, voterPartition]
  have hlh' : (AbstractRelayedVote.seqHonest st.nodes).length = n := hlh
  have hlv' : (voterPartition n cert.voters).length = n := hlv
  have hcnt := certCountAnd hpart vpart (by omega)
  have hsh := h2.2.2.2
  simp only [Quorum.supermajority, decide_eq_true_eq] at h3 hsh
  rw [← hhpart, ← hn] at hsh
  set hvp := Partition.and_ hpart vpart with hhvp
  have hlhv : hvp.length =
      n := by rw [(Partition.and_spec hpart vpart).1 (by omega)]; exact hlh
  have hboth : ∀ i (hi : i < hvp.length), hvp[i] = true →
      i < n ∧ st.nodes[i]!.isSome = true ∧
        (sendOf codec st i st.nodes[i]!.get!).isSome = true ∧
      codec.dec cert.votedata =
        some (.rawVote (sendOf codec st i st.nodes[i]!.get!).get!) := by
    intro i hi hb
    simp
      only [hhvp, Partition.and_eq (show hpart.length = vpart.length by omega),
      List.getElem_zipWith, Bool.and_eq_true] at hb
    have hin : i < n := by omega
    have hs : st.nodes[i]!.isSome = true := by
      rw [← certSeqHonestAt st.nodes i hin, getElem!_pos _ i (by omega)]; exact
          hb.1
    have hv : i ∈ RelayedVoteImplementation.voterIDs cert.voters := by
      have := certVoterPartitionAt n cert.voters i hin
      rw [getElem!_pos _ i (by omega)] at this
      have h' := hb.2
      simp only [hvpart] at h'
      rw [this] at h'
      simpa using h'
    exact ⟨hin, hs, certHonestVoter crypto (addr := addr) codec cparams st cert h1 h2 hsv
        h4 i hin hs hv hrv⟩
  have hpos : Partition.count hvp > 0 := by omega
  obtain ⟨id0, hid0, hb0⟩ := (Partition.count1 hvp).1 hpos
  obtain ⟨hid0n, hs0, hsend0, hdec0⟩ := hboth id0 hid0 hb0
  set val := (sendOf codec st id0 st.nodes[id0]!.get!).get! with hval
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  have hastn :
      ast.nodes = ProofBuilder.interpretNodes interpretNode codec cparams st :=
      rfl
  set asends := AbstractRelayedVote.nodesSends ast.nodes with hasends
  have hlas : asends.length = n := by
    simp [hasends, AbstractRelayedVote.nodesSends, hastn,
        interp_nodes_length, hn]
  have hsendsAt : ∀ i, i < n → asends[i]! =
      if st.nodes[i]!.isSome =
        true then (sendOf codec st i st.nodes[i]!.get!) else none := by
    intro i hi; rw [hasends, hastn]; exact certSendsAt codec cparams st i hi
  have hs0' : asends[id0]! = some val := by
    rw [hsendsAt id0 hid0n]; simp only [hs0, ↓reduceIte, hval]
    exact (Option.some_get! _ hsend0).symm
  set mtch := SpecLibrary.seqMatch asends asends[id0]! with hmtch
  have hlm : mtch.length = n := by simp [hmtch, SpecLibrary.seqMatch, hlas]
  have hsub : Partition.sub_ hvp mtch = true := by
    rw [Partition.sub_iff]
    refine ⟨by omega, fun i hi hi' hb => ?_⟩
    obtain ⟨hin, hs, hsend, hdec⟩ := hboth i hi hb
    have heq : (sendOf codec st i st.nodes[i]!.get!).get! = val := by
      rw [hdec0] at hdec
      simp only [Option.some.injEq,
          RelayedVoteImplementation.Message.rawVote.injEq] at hdec
      exact hdec.symm
    have key : asends[i]! = asends[id0]! := by
      rw [hsendsAt i hin, hs0', ← heq]; simp only [hs, ↓reduceIte]
      exact (Option.some_get! _ hsend).symm
    rw [getElem!_pos asends i (by omega)] at key
    simpa [hmtch, SpecLibrary.seqMatch] using key
  have hle := Partition.less_eq _ _ hsub
  have hhon : AbstractRelayedVote.seqHonest ast.nodes = hpart := by
    rw [hastn, hhpart]; exact certSeqHonestInterp codec cparams st
  have hmaj : Quorum.majority
      (Partition.count (AbstractRelayedVote.seqHonest ast.nodes))
      (Partition.count mtch) = true := by
    rw [hhon]
    simp only [Quorum.majority, decide_eq_true_eq]
    omega
  have hastl : ast.nodes.length = n := by rw [hastn, interp_nodes_length]
  have hhm := establish_honestMajorities_partition _ asends id0
    (by rw [hlas]; exact hid0n) (by rw [hs0']; rfl) hmaj
  have hcs := nodesSends_unique ast.nodes id0 (by rw [hastl]; exact hid0n) hhm
      (by rw [hs0']; rfl)
  rw [← hasends, hs0'] at hcs
  refine ⟨by rw [hdec0]; rfl, by rw [hdec0]; trivial, ?_, ?_⟩
  · show (AbstractRelayedVote.computeSend ast.nodes).isSome = true
    rw [hcs]; rfl
  · show _ = (AbstractRelayedVote.computeSend ast.nodes).get!
    rw [hcs, hdec0]; rfl

theorem verifiedCertificate_global_send {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (cert : RelayedVoteImplementation.Certificate) (val : ViewValue)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hsv : SignedVotesInvar codec st)
    (h3 : RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      st.nodes.length cert () = some val) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractRelayedVote.computeSend ast.nodes = some val := by
  intro ast
  set n := st.nodes.length with hn
  set verify := EnumeratedNetwork.verify crypto
      (EnumeratedNetwork.honestNodes st.nodes)
    st.sched.signed with hverify
  have hparts : Quorum.supermajority n
        (RelayedVoteImplementation.voterIDs cert.voters).card = true ∧
      RelayedVoteImplementation.checkCertificateVoterIDs n cert.voters = true ∧
      codec.dec cert.votedata = some (.rawVote val) ∧
      RuntimeLibrary.futureAllTrue
        (RelayedVoteImplementation.asyncVerifyCertificateSigs codec verify
          cert) () = true := by
    revert h3
    unfold RelayedVoteImplementation.verifyCertificate
    rcases hd : codec.dec cert.votedata with _ | (v0 | _ | _ | _) <;>
      (try simp only) <;> split_ifs <;>
      simp_all [RuntimeLibrary.futureNone, RuntimeLibrary.futureSome]
  obtain ⟨hsm, hids, hdec, hall⟩ := hparts
  have hsub : RelayedVoteImplementation.voterIDs cert.voters ⊆
      Finset.range n := by
    intro x hx
    simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have := (certCheckVoterIDsIff n cert.voters).1 hids i hi
    simpa using this
  have hcnt : Partition.count (voterPartition n cert.voters) =
      (RelayedVoteImplementation.voterIDs cert.voters).card := by
    rw [certVoterPartitionCount, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hsub]
  have h3' : Quorum.supermajority st.nodes.length
      (Partition.count (voterPartition st.nodes.length cert.voters)) = true :=
    by rw [← hn, hcnt]; exact hsm
  have h4 : ∀ i : Nat, i < cert.voters.length →
      EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        cert.voters[i]!.1 cert.votedata cert.voters[i]!.2 () = true := by
    intro i hi
    rw [certFutureAllTrueIff] at hall
    have hi2 : i < (RelayedVoteImplementation.asyncVerifyCertificateSigs codec
        verify cert).length := by
      simpa [RelayedVoteImplementation.asyncVerifyCertificateSigs] using hi
    have he : (RelayedVoteImplementation.asyncVerifyCertificateSigs codec
        verify cert)[i] =
        verify cert.voters[i].1 cert.votedata cert.voters[i].2 := by
      simp [RelayedVoteImplementation.asyncVerifyCertificateSigs]
    have := hall i hi2
    rw [he] at this
    rw [getElem!_pos cert.voters i hi]
    exact this
  obtain ⟨-, -, hsome, heq⟩ :=
    certMatchesGlobalSend crypto (addr := addr) codec cparams st cert h1 h2 hsv h3' h4
      ⟨_, hdec⟩
  simp only [hdec, Option.get!_some] at heq
  show AbstractRelayedVote.computeSend ast.nodes = some val
  rw [heq]
  exact (Option.some_get! _ hsome).symm

theorem heldCertificate_global_send {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (id : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (hsv : SignedVotesInvar codec st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : st.nodes[id]!.get!.cert.isSome = true) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractRelayedVote.computeSend ast.nodes =
      some st.nodes[id]!.get!.cert.get!.2 := by
  intro ast
  obtain ⟨-, -, -, -, -, -, -, -, -, i10, -⟩ := h2.1 id h3
  exact verifiedCertificate_global_send crypto (addr := addr) codec cparams st _ _ h1 h2 hsv
    (i10 h4)

end RelayedRemoveNetwork
