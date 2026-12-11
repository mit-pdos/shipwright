import Lib4H.HotStuffView.Simplify
import Lib4H.HotStuffRound.Node
import Framework.Std.Lemmas

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffViewRestriction

theorem next_nodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes = nextNodes args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => cases g <;> simp only [next, nextNodes] <;> split <;> rfl
  | local_ dest ctx l => simp [next]

theorem nextNodes_length {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (nextNodes args).length = args.st.nodes.length := by
  unfold nextNodes
  split
  · split <;> simp
  · rfl

noncomputable def stepNode {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context) : Node :=
  let pcall := applyCodec args.pcall0 args.codec
  let codec1 := AbstractProtocol2Sum.codec1 args.codec
  let codec2 := AbstractProtocol2Sum.codec2 args.codec
  let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
  let st1 :=
    proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
    ctx.unseal_
  let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
  let st2 :=
    proxy2 args.crypto pcall.second args.st tr2 args.st.nodes[dest]!.get!.second
  { first := AbstractHotStuffRound.nextNodeLocal pcall.first args.crypto
      codec1 st1 tr1,
    second := AbstractHSViewChangeVote.nextNodeLocal pcall.second args.crypto
      codec2 st2 tr2 }

theorem nextNodes_getElem! {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (i : Nat) : (nextNodes args)[i]! =
      match args.tr.base with
      | .local_ dest ctx _ =>
        if i = dest ∧ dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true then
          some (stepNode args dest ctx)
        else args.st.nodes[i]!
      | .global _ => args.st.nodes[i]! := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [nextNodes]
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · simp only [hv, and_self, ↓reduceIte, and_true]
      by_cases hi : i = dest
      · subst hi
        rw [getElem!_pos _ i (by simpa using hv.1)]
        simp [stepNode]
      · simp only [hi, ↓reduceIte]
        by_cases hl : i < st.nodes.length
        · rw [getElem!_pos _ i (by simpa using hl), getElem!_pos _ i hl,
            List.getElem_set_ne (Ne.symm hi)]
        · rw [getElem!_neg _ i (by simpa using hl), getElem!_neg _ i hl]
    · simp only [hv, ↓reduceIte, and_false]

theorem nextNodes_cases {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (nextNodes args)[i]! = args.st.nodes[i]! ∨
    ∃ ctx l, args.tr.base = .local_ i ctx l ∧ i < args.st.nodes.length ∧
      args.st.nodes[i]!.isSome = true ∧
        (nextNodes args)[i]! = some (stepNode args i ctx) := by
  rw [nextNodes_getElem!]
  split
  next dest ctx l hb =>
    split
    next h =>
      obtain ⟨rfl, h2, h3⟩ := h
      exact Or.inr ⟨ctx, l, hb, h2, h3, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem stepNodes_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    stepNodes args = some (args.st.nodes[dest]!.get!, stepNode args dest ctx) := by
  unfold stepNodes
  rw [hb]
  simp only [hv, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
    true_and]
  rw [nextNodes_getElem!, hb]
  simp only [hv, and_self, ↓reduceIte, Option.get!_some]

theorem nextNodes_isSome {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (nextNodes args)[i]!.isSome = args.st.nodes[i]!.isSome := by
  rcases nextNodes_cases args i with h | ⟨ctx, l, -, -, hs, h⟩ <;> rw [h]
  rw [hs]; rfl

theorem vc_nextNodeLocal_send {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (h : st.node.send.isSome = true) :
    (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr).send.isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => simp [AbstractHSViewChangeVote.nextNodeLocal,
                 AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, h]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractHSViewChangeVote.nextNodeLocal,
        AbstractHSViewChangeVote.TimeoutOk,
        apply_ite AbstractHSViewChangeVote.Node.send, ↓reduceIte]
      split_ifs
      · split <;> exact h
      · exact h
    | timeout t =>
      simp only [AbstractHSViewChangeVote.nextNodeLocal,
        AbstractHSViewChangeVote.InterruptWakeOk,
        apply_ite AbstractHSViewChangeVote.Node.send, false_and,
          ↓reduceIte]
      split_ifs <;> simp [h]
    | message cr src msg ps =>
      simp only [AbstractHSViewChangeVote.nextNodeLocal,
        AbstractHSViewChangeVote.InterruptWakeOk,
        AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractHSViewChangeVote.Node.send, apply_ite Option.isSome,
          Option.isSome_some,
        h, ite_self, false_and, ↓reduceIte]

theorem nextNodes_send {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) (hp : args.st.nodes[i]!.get!.second.send.isSome = true) :
    (nextNodes args)[i]!.get!.second.send.isSome = true := by
  rcases nextNodes_cases args i with h' | ⟨ctx, l, -, -, -, h'⟩ <;> rw [h']
  · exact hp
  simp only [Option.get!_some, stepNode]
  exact vc_nextNodeLocal_send _ _ _ _ _ hp

theorem viewChange_sent_monotonic_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let st' := next args
    AbstractHotStuffView.seqHonest st'.nodes =
      AbstractHotStuffView.seqHonest args.st.nodes ∧
    Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent st'.nodes) = true ∧
    (MajorityViewChangeSent args.st.nodes → MajorityViewChangeSent
        st'.nodes) := by
  intro st'
  simp only [st', next_nodes]
  have hl := nextNodes_length args
  have hh : AbstractHotStuffView.seqHonest (nextNodes args) =
      AbstractHotStuffView.seqHonest args.st.nodes := by
    apply List.ext_getElem
    · simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes, hl]
    · intro i h1 h2
      rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, seqHonest_getElem!,
        seqHonest_getElem!, nextNodes_isSome]
  have hsub : Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent (nextNodes args)) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [nodesViewChangeSent, hl], fun i h h' hi => ?_⟩
    have hil :
        i < args.st.nodes.length := by simpa [nodesViewChangeSent] using h
    simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true] at hi ⊢
    rw [← getElem!_pos _ i hil] at hi
    rw [← getElem!_pos _ i (by rw [hl]; exact hil), nextNodes_isSome]
    exact ⟨hi.1, nextNodes_send args i hi.2⟩
  refine ⟨hh, hsub, fun hm => ?_⟩
  unfold MajorityViewChangeSent at hm ⊢
  rw [hh]
  have := Partition.less_eq _ _ hsub
  simp only [Quorum.majority, decide_eq_true_eq] at hm ⊢
  omega

theorem queryValidity_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h : QueryValidity args) :
    ∃ q, args.qy = some q ∧ AbstractHotStuffRound.QueryValid
        (applyCodec args.pcall0 args.codec).first
        args.crypto (AbstractProtocol2Sum.codec1 args.codec)
        (AbstractProtocol2Sum.state1 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q.first ∧
      AbstractHSViewChangeVote.QueryValidHelper
        (applyCodec args.pcall0 args.codec).second
        (AbstractProtocol2Sum.codec2 args.codec)
        (AbstractProtocol2Sum.state2 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base)
          q.second := by
  obtain ⟨hiff, hq⟩ := h
  simp only [hb] at hiff hq
  obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp (hiff.mp hv)
  have := hq q hq'
  simp only [AbstractProtocol2Sum.QueryOk,
    AbstractHotStuffRound.spec,
    AbstractHSViewChangeVote.spec, AbstractHotStuffRound.QueryValid,
    AbstractHSViewChangeVote.QueryValid] at this
  exact ⟨q, hq', by rw [hb]; exact this.1, by rw [hb]; exact this.2⟩

theorem interpret_next_dest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ id ctx l)
    (hv : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :
    interpretNode args.codec (next args) id (next args).nodes[id]!.get! =
      interpretNodeHelper (stepNode args id ctx) := by
  rw [next_nodes, nextNodes_getElem!, hb]
  simp only [hv, and_self, ↓reduceIte, Option.get!_some]
  rfl

theorem interpret_next_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h : match args.tr.base with
      | .local_ dest _ _ => ¬ (id = dest ∧ dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true)
      | .global _ => True) :
    interpretNode args.codec (HotStuffViewRestriction.next args) id
      (HotStuffViewRestriction.next args).nodes[id]!.get! =
      interpretNode args.codec args.st id args.st.nodes[id]!.get! := by
  rw [next_nodes, nextNodes_getElem!]
  split
  next dest ctx l hb =>
    rw [hb] at h
    simp only [h, ↓reduceIte]
    rfl
  · rfl

theorem abstract_nextNode_dest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ id ctx l) (hd : id < args.st.nodes.length)
    (x : AbstractHotStuffView.Node) :
    AbstractHotStuffView.nextNode ((interpretPrivateCall args.pcall0)
        args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ id x =
      AbstractHotStuffView.nextNodeLocal
        (interpretPrivateCall args.pcall0 args.codec) args.crypto args.codec
        (AbstractHotStuffView.proxy
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st) x)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  have hd' : id < (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length := by simpa [ProofBuilder.semiInterpretNodes] using hd
  simp only [AbstractHotStuffView.nextNode, hb,
    ProofBuilder.semiInterpretStateExtra, hd', and_self, ↓reduceIte]

theorem abstract_nextNode_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h : match args.tr.base with
      | .local_ dest _ _ => id ≠ dest
      | .global _ => True)
    (x : AbstractHotStuffView.Node) :
    AbstractHotStuffView.nextNode ((interpretPrivateCall args.pcall0)
        args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ id x = x := by
  simp only [AbstractHotStuffView.nextNode]
  split
  next dest ctx l hb =>
    rw [hb] at h
    simp [h]
  · rfl

theorem transition2_some {M1 M2 P1 P2 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (tr : Transition P1 P2 Nonce)
    (c c' : Context) (q : Query) : transition2 crypto codec tr c (some q) =
      transition2 crypto codec tr c' (some q) := by
  obtain ⟨base, abs⟩ := tr
  cases base <;> rfl

theorem transition1_some {M1 M2 P1 P2 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (tr : Transition P1 P2 Nonce)
    (c c' : Context) (q : Query) : transition1 crypto codec tr c (some q) =
      transition1 crypto codec tr c' (some q) := by
  obtain ⟨base, abs⟩ := tr
  cases base <;> rfl

theorem nodesSent_semi_interpret {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    AbstractHotStuffView.nodesSent
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesViewChangeSent st.nodes := by
  apply List.ext_getElem
  · simp [AbstractHotStuffView.nodesSent, nodesViewChangeSent,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [AbstractHotStuffView.nodesSent, nodesViewChangeSent,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all [interpretNode, interpretNodeHelper]

theorem interpretNodeHelper_vcsent (x : Node) :
    (interpretNodeHelper x).vcsent = x.second.send.isSome :=
  rfl

theorem interpretNodeHelper_nvrecv (x : Node) :
    (interpretNodeHelper x).nvrecv = x.second.recv :=
  rfl

theorem interpretPrivateCall_nvrecv {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).nvrecv =
      interpretEnterNewView codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_vproof {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).vproof =
      interpretViewProof codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_eproof {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).eproof =
      interpretEntryProof codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_commit {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).commit =
      interpretCommit codec (applyCodec pcall0 codec) := rfl

theorem messageEnterOk_true_iff {Private : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (node : AbstractHSViewChangeVote.Node)
    (snode : Option AbstractHSViewChangeVote.Node)
    (vote : AbstractHSViewChangeVote.Vote)
    (check : HSViewChangeVoteAPI.CheckViewProofQ) :
    AbstractHSViewChangeVote.MessageEnterOk vv node snode vote check ↔
      AbstractHSViewChangeVote.MessageEnterOk vv node snode vote
        (fun _ => Runtime.Future.const true) ∧
      (node.vproof.isNone = true → check vote.proof () = true) := by
  simp only [AbstractHSViewChangeVote.MessageEnterOk]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun _ => rfl, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩

theorem interpretPrivateCall_pproof {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).pproof =
      interpretProposalProof codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_precommit {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).precommit =
      interpretPrecommit codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_prepare {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    (interpretPrivateCall pcall0 codec).prepare =
      interpretPrepare codec (applyCodec pcall0 codec) := rfl

theorem nodeInvar_some {P1 P2 : Type} (st : State P1 P2) (h : NodesInvar st)
    (i : Nat) (n : Node) (hn : st.nodes[i]! = some n) :
    (n.second.time ≤ st.time) ∧ (n.second.start ≤ n.second.time) ∧
    (n.second.vproof.isNone = true → n.second.start = 0) ∧
    (n.second.vproof.isNone = true → n.second.send.isNone = true) ∧
    EntryProofBare n.second.vproof ∧
    CvoteIsFlagNodeAt n ∧
    (n.first.pcert.isSome = true ∨ n.first.pccert.isSome = true →
      st.extra.first.send.isSome = true) ∧
    PvoteMatch n.first := by
  have hi : i < st.nodes.length := by
    by_contra hc; rw [getElem!_neg st.nodes i hc] at hn; cases hn
  have := h i ⟨hi, by rw [hn]; rfl⟩
  simp only [hn, Option.get!_some] at this
  exact this

theorem av_node_ext (a b : AbstractHotStuffView.Node)
    (h1 : a.start = b.start) (h2 : a.time = b.time) (h3 : a.eproof = b.eproof)
    (h4 : a.vproof = b.vproof) (h5 : a.pvote = b.pvote)
    (h6 : a.pcert = b.pcert) (h7 : a.pcommit = b.pcommit)
    (h8 : a.lock = b.lock) (h9 : a.cvote = b.cvote) (h10 : a.ccert = b.ccert)
    (h11 : a.vcsent = b.vcsent) (h12 : a.payload = b.payload)
    (h13 : a.nvrecv = b.nvrecv) : a = b := by
  cases a; cases b; simp_all

noncomputable def avBase {Private Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) :
    AbstractHotStuffView.Node :=
  let eproof := AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr
  let vproof := AbstractHotStuffView.nextNodeViewProof pcall crypto st tr
  { st.node with
    start := if st.node.eproof.isNone = true ∧ eproof.isSome = true then
      st.node.time else st.node.start,
    vproof := vproof,
    eproof := eproof,
    pvote := AbstractHotStuffView.nextPrepareVote pcall
      (EnumeratedNetwork.transitionEvent crypto tr.base) st tr vproof }

theorem av_nnl_interrupt {Private Message Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (d : NodeID)
    (c : HotStuffViewAPI.Context) (hb : tr.base = .local_ d c .interrupt) :
    AbstractHotStuffView.nextNodeLocal pcall crypto codec st tr =
      avBase pcall crypto st tr := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp [AbstractHotStuffView.nextNodeLocal, avBase,
    AbstractHotStuffView.CommitReceiveTransitionOk,
    AbstractHotStuffView.TimeoutOk, EnumeratedNetwork.transitionEvent]

theorem av_nnl_timeout {Private Message Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (d : NodeID)
    (c : HotStuffViewAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    AbstractHotStuffView.nextNodeLocal pcall crypto codec st tr =
      let b := avBase pcall crypto st tr
      let time := if t > st.node.time then t else st.node.time
      if t ≤ st.time then
        if AbstractHotStuffView.NodeFirstSendOk st tr then
          { b with time := time, vcsent := true,
                   payload := c.getPrepareCertificate () }
        else { b with time := time }
      else b := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp [AbstractHotStuffView.nextNodeLocal, avBase,
    AbstractHotStuffView.CommitReceiveTransitionOk,
    AbstractHotStuffView.TimeoutOk, EnumeratedNetwork.transitionEvent]

theorem av_nnl_message {Private Message Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (d : NodeID)
    (c : HotStuffViewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps)) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let b := avBase pcall crypto st tr
    let vproof := AbstractHotStuffView.nextNodeViewProof pcall crypto st tr
    let eproof := AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr
    let priv := if AbstractHotStuffView.NextCheckCertificateValid pcall
        st.extra.priv tr.abs.priv then tr.abs.priv else st.extra.priv
    let NV := AbstractHotStuffView.NewViewReceiveTransitionOk codec pcall st d
      evt c.unseal_ c.checkEntry c.checkEarlierCertificate
    AbstractHotStuffView.nextNodeLocal pcall crypto codec st tr =
    if AbstractHotStuffView.CommitReceiveTransitionOk codec pcall st d evt
        c.unseal_ then
      match evt with
      | .message msg sigs =>
        let ccert := pcall.commit (HotStuffRoundAPI.checkViewProof c.unseal_)
          st.extra.priv d msg sigs
        let cert := { ccert.get!.1 with view := st.extra.params.view }
        { b with ccert := some (cert, st.extra.send.get!.1) }
      | _ => b
    else if vproof.isSome = true ∧
        AbstractHotStuffView.PrecommitReceiveTransitionOk codec pcall st d evt
          c.unseal_ ∧ ¬ NV then
      let lock := AbstractHotStuffView.setCertificateView
        (pcall.precommit (HotStuffRoundAPI.checkViewProof c.unseal_)
          st.extra.priv d msg (EnumeratedNetwork.signMessages crypto ps src))
        st.extra.params.view
      if st.node.lock.isNone = true ∧ st.extra.send.isSome = true ∧
          pcall.pccertx priv lock.get!.1 = some lock.get!.2 ∧
          pcall.pccertx st.extra.priv lock.get!.1 =
            some st.extra.send.get!.1 then
        { b with lock := lock,
                 cvote := decide (AbstractHotStuffView.NotStopped st.node c) }
      else b
    else if vproof.isSome = true ∧
        AbstractHotStuffView.PrepareReceiveTransitionOk codec pcall st d evt
          c.unseal_ ∧ ¬ NV then
      let pcert := AbstractHotStuffView.setCertificateView
        (pcall.prepare (HotStuffRoundAPI.checkViewProof c.unseal_)
          st.extra.priv d msg (EnumeratedNetwork.signMessages crypto ps src))
        st.extra.params.view
      if st.node.pcert.isNone = true ∧ st.extra.send.isSome = true ∧
          pcall.pcertx priv pcert.get!.1 = some pcert.get!.2 ∧
          pcall.pcertx st.extra.priv pcert.get!.1 =
            some st.extra.send.get!.1 then
        { b with pcert := pcert,
                 pcommit := decide (AbstractHotStuffView.NotStopped st.node c) }
      else b
    else
      let early := decide (AbstractHotStuffView.NodeEarlySendOk st tr ∧
        eproof.isSome = true)
      { b with nvrecv := st.node.nvrecv || decide NV,
               vcsent := st.node.vcsent || early,
               payload := if early then c.getPrepareCertificate ()
                 else st.node.payload } := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [AbstractHotStuffView.nextNodeLocal, avBase, true_and]
  rfl

open HotStuffRoundRestriction (RuleCtxOk) in
theorem round_nnl_nonmsg {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) (d : NodeID)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hl : ∀ cr src msg ps, l ≠ .message cr src msg ps)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hc : RuleCtxOk sp tr = true) :
    let n' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    n' = { sp.node with vproof := n'.vproof, precv := n'.precv,
                        pvote := n'.pvote } := by
  intro n'
  have hn' :
      n' = AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr :=
      rfl
  clear_value n'
  subst hn'
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hc2 := hc
  simp only [RuleCtxOk, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hc2
  obtain ⟨hok, hA | hB⟩ := hc2
  all_goals
    unfold AbstractHotStuffRound.nextNodeLocal
    simp only [hk, not_false_eq_true, ↓reduceIte]
    unfold AbstractHotStuffRound.nextNodeRule
    simp only [hr, ↓reduceIte]
  all_goals cases l with
  | message cr src msg ps => exact absurd rfl (hl cr src msg ps)
  | interrupt => simp_all [EnumeratedNetwork.transitionEvent,
      AbstractHotStuffRound.CommitReceiveTransitionOk,
      AbstractHotStuffRound.PhaseReceiveOk]
  | timeout t => simp_all [EnumeratedNetwork.transitionEvent,
      AbstractHotStuffRound.CommitReceiveTransitionOk,
      AbstractHotStuffRound.PhaseReceiveOk]

open HotStuffRoundRestriction (RuleCtxOk) in
theorem round_nnl_msg {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) (d : NodeID)
    (c : HotStuffRoundAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hc : RuleCtxOk sp tr = true) :
    let sigs := EnumeratedNetwork.signMessages crypto ps src
    let rest : AbstractHotStuffRound.Node :=
      { sp.node with
        vproof := (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
          tr).vproof,
        precv := (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
          tr).precv,
        pvote := (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
          tr).pvote }
    AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr =
    if AbstractHotStuffRound.CommitReceiveTransitionOk codec c.unseal_ pcall
        sp.xz.csend sp.size sp.extra.priv sp.node d (.message msg sigs) then
      (match pcall.phase (HotStuffRoundAPI.checkViewProof c.unseal_)
          sp.extra.priv d msg sigs with
      | .commit pcert _ =>
        { rest with
          ccert := if sp.extra.send.isSome then
            some ({ pcert with view := sp.extra.params.view },
              sp.extra.send.get!.1) else none }
      | .noop => rest)
    else if AbstractHotStuffRound.PhaseReceiveOk codec pcall.pcphase c.unseal_
          sp.xz.pcsend sp.extra.priv sp.node.pccert.isSome d (.message msg sigs) ∧
        sp.extra.send.isSome ∧
        (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
          tr).vproof.isSome then
      let rcv := AbstractHotStuffRound.phaseCert pcall.pcphase c.unseal_
        sp.extra.priv d (.message msg sigs)
      let pcrt := { rcv.1 with view := sp.extra.params.view }
      let pccert := if pcall.pccertx sp.extra.priv pcrt =
          some sp.extra.send.get!.1 then
          some (pcrt, sp.extra.send.get!.1, !c.stopped ())
        else sp.node.pccert
      { rest with pccert := pccert,
                  cvote := if pccert.isSome ∧ pccert.get!.2.2 then
                    some pccert.get!.2.1 else sp.node.cvote }
    else if AbstractHotStuffRound.PhaseReceiveOk codec pcall.pphase c.unseal_
          sp.xz.psend sp.extra.priv sp.node.pcert.isSome d (.message msg sigs) ∧
        sp.extra.send.isSome ∧
        (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
          tr).vproof.isSome then
      let rcv := AbstractHotStuffRound.phaseCert pcall.pphase c.unseal_
        sp.extra.priv d (.message msg sigs)
      let pcrt := { rcv.1 with view := sp.extra.params.view }
      let pcert := if pcall.certx sp.extra.priv pcrt =
          some sp.extra.send.get!.1 then
          some (pcrt, sp.extra.send.get!.1, !c.stopped ())
        else sp.node.pcert
      { rest with pcert := pcert,
                  pcvote := if pcert.isSome ∧ pcert.get!.2.2 then
                    some pcert.get!.2.1 else sp.node.pcvote }
    else rest := by
  intro sigs rest
  have hv' := HotStuffRoundRestriction.abstract_nextNodeLocal_vproof pcall
    crypto codec sp tr hk hr
  have hpv := HotStuffRoundRestriction.abstract_nextNodeLocal_precv pcall
    crypto codec sp tr d c _ hb hr
  have hpo := HotStuffRoundRestriction.abstract_nextNodeLocal_pvote pcall
    crypto codec sp tr d c _ hb hk hr
  simp only at hpo
  simp only [rest]
  rw [hpo, hv']
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hpv2 : (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
      ⟨.local_ d c (.message cr src msg ps), abs⟩).precv =
      if sp.node.precv.isSome then sp.node.precv
      else if abs.precv.isSome ∧
          (pcall.pproof c.unseal_ sp.extra.priv d msg
            (EnumeratedNetwork.signMessages crypto ps src) =
              some abs.precv.get!.2 ∧
          (c.unseal_ abs.precv.get!.2 ()).isSome ∧
          (c.unseal_ abs.precv.get!.2 ()).get!.1 = abs.precv.get!.1) then
        abs.precv
      else sp.node.precv := by
    rw [hpv]
    exact if_congr Iff.rfl rfl (if_congr (by
      unfold AbstractHotStuffRound.PrecvAdopted; exact Iff.rfl) rfl rfl)
  rw [hpv2]
  have hc2 := hc
  simp only [RuleCtxOk, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hc2
  obtain ⟨hok, hA | hB⟩ := hc2
  all_goals
    unfold AbstractHotStuffRound.nextNodeLocal
    simp only [hk, not_false_eq_true, ↓reduceIte]
    unfold AbstractHotStuffRound.nextNodeRule
    simp only [hr, ↓reduceIte, EnumeratedNetwork.transitionEvent]
  · simp only [hok, hA.2.1, hA.2.2.1, hA.2.2.2, and_self, decide_true,
      Bool.and_self, Bool.true_or, Bool.true_and, ↓reduceIte]
    simp only [and_true]
    rfl
  · simp only [hok, hB, Bool.or_true, Bool.and_true, Bool.and_self,
      ↓reduceIte]
    simp only [and_true]
    rfl

theorem vc_nnl_interrupt {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce) (d : NodeID)
    (c : HSViewChangeVoteAPI.Context) (hb : tr.base = .local_ d c .interrupt) :
    AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr =
      match c.interrupt () with
      | .wake p v o =>
        if st.node.vproof.isNone = true then
          { st.node with start := st.node.time, vproof := some (p, v, o) }
        else st.node
      | _ => st.node := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [AbstractHSViewChangeVote.nextNodeLocal,
    AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk, true_and, if_false]
  split <;> rename_i h
  · cases hv : st.node.vproof <;> simp [h]
  · split <;> simp_all

theorem vc_nnl_timeout {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce) (d : NodeID)
    (c : HSViewChangeVoteAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr =
      let time := if t > st.node.time then t else st.node.time
      if t ≤ st.time then
        if AbstractHSViewChangeVote.NodeFirstSendOk st tr then
          let pcert0 := c.getPrepareCertificate ()
          let vpcert := if st.node.vproof.get!.2.2.isSome then
            some (st.node.vproof.get!.2.2.get!, st.node.vproof.get!.2.1)
            else none
          { st.node with time := time,
                         send := some (if pcert0.isSome then pcert0
                           else vpcert) }
        else { st.node with time := time }
      else st.node := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp [AbstractHSViewChangeVote.nextNodeLocal,
    AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk]

theorem vc_nnl_message_facts {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce) (d : NodeID)
    (c : HSViewChangeVoteAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hint : ∃ op : Option ViewProof, c.interrupt () =
        match op with
        | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
        | none => .noop)
    (hbare : st.node.vproof.isSome = true →
      st.node.vproof.get!.2.2 = none) :
    let v' := AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr
    let sigs := EnumeratedNetwork.signMessages crypto ps src
    v'.time = st.node.time ∧
    (st.node.vproof.isSome = true → v'.vproof = st.node.vproof) ∧
    v'.start = (if st.node.vproof.isNone = true ∧ v'.vproof.isSome = true then
      st.node.time else st.node.start) ∧
    (st.node.send.isNone = true ∧ v'.send.isSome = true →
      v'.send = some (c.getPrepareCertificate ()) ∧ st.xz.esent = true ∧
      v'.vproof.isSome = true) ∧
    (¬ (st.node.send.isNone = true ∧ v'.send.isSome = true) →
      v'.send = st.node.send) ∧
    v'.recv = (st.node.recv || decide (AbstractHSViewChangeVote.MessageReceiveOk
      vv codec st.size st.xz.msent st.extra.priv st.node st.snode d
      (.message msg sigs) c.checkPrepareCertificate c.checkViewProof)) ∧
    (st.node.vproof.isNone = true → v'.vproof.map (·.1) =
      if (vv.vote msg sigs).isSome = true ∧
          (vv.vote msg sigs).get!.src < st.size ∧
          (codec.dec msg).isSome = true ∧
          AbstractHSViewChangeVote.MessageEnterOk vv st.node st.snode
            (vv.vote msg sigs).get! c.checkViewProof then
        some (vv.vote msg sigs).get!.proof
      else if AbstractHSViewChangeVote.AcceptEntry c.checkViewProof vv
          codec st.node msg sigs then some (vv.entry msg).get!
      else none) := by
  intro v' sigs
  have hv : v' = AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr :=
    rfl
  simp only [sigs]
  clear_value v'
  obtain ⟨op, hop⟩ := hint
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hvs : ∀ x : Option ValueCertificate × ViewValue × Option ValueCertificate,
      True := fun _ => trivial
  simp only [AbstractHSViewChangeVote.nextNodeLocal,
    AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
    false_and, ↓reduceIte, hop] at hv
  cases op <;> simp only at hv
  all_goals
    split_ifs at hv with h1 h2 h3
    all_goals subst hv
    all_goals simp_all [AbstractHSViewChangeVote.NodeEarlySendOk,
      AbstractHSViewChangeVote.MessageReceiveOk,
      AbstractHSViewChangeVote.MessageOk, AbstractHSViewChangeVote.AcceptEntry]
  all_goals
    intro hn
    rw [if_neg (by tauto), if_neg (by tauto)]

theorem messageReceiveOk_congr {Private Message : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (codec : Codec.Bytes Message)
    (size : NodeID) (msent : Bool) (priv : Private)
    (node : AbstractHSViewChangeVote.Node)
    (snode : Option AbstractHSViewChangeVote.Node) (id : NodeID)
    (evt : Event) (c c' : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pf : HSViewChangeVoteAPI.CheckViewProofQ)
    (hc : AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence c c')
    (hv : AbstractHSViewChangeVote.VoteNewCertificateEquivalent
        vv.voteNewCertificate) :
    AbstractHSViewChangeVote.MessageReceiveOk vv codec size msent priv node
      snode id evt c pf ↔
      AbstractHSViewChangeVote.MessageReceiveOk vv codec size msent priv node
        snode id evt c' pf := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractHSViewChangeVote.MessageReceiveOk,
        AbstractHSViewChangeVote.MessageOk]
    rw [hv c c' priv id _ _ sigs hc]
    have : ∀ p, (c p ()).isSome = (c' p ()).isSome := fun p => by rw [hc p]
    simp only [this]
  | _ => simp [AbstractHSViewChangeVote.MessageReceiveOk]

theorem vc_step_invar {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce) (d : NodeID)
    (c : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hint : ∃ op : Option ViewProof, c.interrupt () =
        match op with
        | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
        | none => .noop)
    (h1 : st.node.time ≤ st.time) (h2 : st.node.start ≤ st.node.time)
    (h3 : st.node.vproof.isNone = true → st.node.start = 0)
    (h4 : st.node.vproof.isNone = true → st.node.send.isNone = true)
    (h5 : EntryProofBare st.node.vproof) :
    let v' := AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr
    v'.time ≤ st.time ∧ v'.start ≤ v'.time ∧
    (v'.vproof.isNone = true → v'.start = 0) ∧
    (v'.vproof.isNone = true → v'.send.isNone = true) ∧
    EntryProofBare v'.vproof := by
  intro v'
  have hv : v' = AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr :=
    rfl
  clear_value v'
  obtain ⟨op, hop⟩ := hint
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  unfold EntryProofBare at h5 ⊢
  cases l with
  | interrupt =>
    simp only [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
      hop, true_and] at hv
    cases op <;> simp only at hv
    all_goals
      split_ifs at hv
      all_goals subst hv
      all_goals simp_all
  | timeout t =>
    simp only [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
      false_and, ↓reduceIte] at hv
    split_ifs at hv
    all_goals subst hv
    all_goals simp_all [AbstractHSViewChangeVote.NodeFirstSendOk,
      AbstractHSViewChangeVote.TimeoutOk]
    all_goals first
      | omega
      | (refine ⟨Nat.le_trans h2 (Nat.le_of_lt ‹_›), ?_⟩; intro hx; simp_all)
      | exact Nat.le_trans h2 (Nat.le_of_lt ‹_›)
      | (intro hx; simp_all)
  | message cr src msg ps =>
    simp only [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
      false_and, ↓reduceIte, hop] at hv
    cases op <;> simp only at hv
    all_goals
      split_ifs at hv
      all_goals subst hv
      all_goals simp_all

theorem round_nextExtra_facts {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.StateProxy Private)
    (xz : AbstractHotStuffRound.Summary)
    (tr : AbstractHotStuffRound.Transition Private Nonce) (d : NodeID)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken st.extra st.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring st.time tr)
    (hstep : AbstractHotStuffRound.ValidContextExtra st.extra c.unseal_ ∧
      st.xz.validContext = true ∧ AbstractHotStuffRound.RetireOk st.node tr)
    (hok : st.extra.ctxok = true) :
    let ex := AbstractHotStuffRound.nextExtra pcall crypto codec st xz tr
    ex.params = st.extra.params ∧
    (st.extra.send.isSome = true → ex.send = st.extra.send) ∧
    (ex.send.isSome = true ∧ ex.send.get!.2.isSome = true →
      st.extra.send.isSome = true ∨ st.leaderok = true) ∧
    ex.ctxok = true ∧ ex.broken = false := by
  intro ex
  have hx : ex = AbstractHotStuffRound.nextExtra pcall crypto codec st xz tr :=
    rfl
  clear_value ex
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  obtain ⟨h1, h2, h3⟩ := hstep
  simp only [AbstractHotStuffRound.nextExtra, hk, hr, decide_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, hok,
    and_self, decide_true, Bool.and_self, Bool.true_or] at hx
  subst hx
  refine ⟨rfl, fun h => by simp [AbstractHotStuffRound.nextSend, h], ?_,
    rfl, rfl⟩
  intro h
  by_cases hs : st.extra.send.isSome = true
  · exact Or.inl hs
  right
  simp only [AbstractHotStuffRound.nextSend, hs, Bool.false_eq_true,
    ↓reduceIte] at h
  by_cases hh : AbstractHotStuffRound.HonestSendTransitionOk st
      ({ base := .local_ d c l, abs := abs } :
        AbstractHotStuffRound.Transition Private Nonce)
  · simp only [AbstractHotStuffRound.HonestSendTransitionOk] at hh
    exact hh.2.2.1
  · simp only [hh, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
      false_and] at h
    split_ifs at h <;> simp_all

open HotStuffRoundRestriction (RuleCtxOk) in
theorem round_step_invar {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) (d : NodeID)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hc : RuleCtxOk sp tr = true) (hpvm : PvoteMatch sp.node) :
    let r' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    (r'.pcert = sp.node.pcert ∨ sp.extra.send.isSome = true) ∧
    (r'.pccert = sp.node.pccert ∨ sp.extra.send.isSome = true) ∧
    PvoteMatch r' := by
  intro r'
  simp only [r']
  have hpv := HotStuffRoundRestriction.abstract_nextNodeLocal_precv pcall
    crypto codec sp tr d c l hb hr
  have hpo := HotStuffRoundRestriction.abstract_nextNodeLocal_pvote pcall
    crypto codec sp tr d c l hb hk hr
  simp only at hpo
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · intro hs
    rw [hpo] at hs ⊢
    split_ifs at hs ⊢ with h
    · exact ⟨h.2.2.1, rfl⟩
    · obtain ⟨h1, h2⟩ := hpvm hs
      rw [hpv, if_pos h1]
      exact ⟨h1, h2⟩
  all_goals
    cases l with
    | message cr src msg ps =>
      have hRm := round_nnl_msg pcall crypto codec sp tr d c cr src msg ps hb
        hk hr hc
      simp only at hRm
      rw [hRm]
      clear hRm hpv hpo
      split_ifs
      all_goals first
        | (simp; done)
        | (right; simp_all; done)
        | (split <;> simp <;> done)
        | (split <;> (right; simp_all) <;> done)
    | interrupt =>
      have hR := round_nnl_nonmsg pcall crypto codec sp tr d c .interrupt hb
        (by intros; simp) hk hr hc
      simp only at hR
      rw [hR]; simp
    | timeout t =>
      have hR := round_nnl_nonmsg pcall crypto codec sp tr d c (.timeout t) hb
        (by intros; simp) hk hr hc
      simp only at hR
      rw [hR]; simp

theorem invar_next_vc_nextDeadline_bounds {Private : Type}
    (stable pstable' : Bool)
    (time delay duration : Time) (deadline : Option Time)
    (maj maj' delivered' : Bool)
    (tr : AbstractHSViewChangeVote.ExtraTransition Private)
    (hd : deadline.isSome = true → deadline.get! ≤ time +
        (delay + 1) + (delay + 1)) (hm : maj = true → maj' = true) :
    let d := AbstractHSViewChangeVote.nextDeadline stable pstable' time delay
      duration deadline maj maj' delivered' tr
    (d.isSome = true → d.get! ≤ time + (delay + 1) + (delay + 1)) ∧
    (maj' = false → d.isNone = true) := by
  intro d
  unfold Time at *
  have hb : ∀ x : Nat, x ≤ time + (delay + 1) + (delay + 1) →
      (some x).isSome = true →
      (some x).get! ≤ time + (delay + 1) + (delay + 1) := fun x hx _ => hx
  simp only [d, AbstractHSViewChangeVote.nextDeadline,
      AbstractHSViewChangeVote.ValidAcquireDeadline]
  by_cases c1 : delivered' = true
  · simp [c1]
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : (stable && pstable' && maj && deadline.isSome) = true
  · simp only [c2, ↓reduceIte]
    simp only [Bool.and_eq_true] at c2
    have hdl := hd c2.2
    refine ⟨fun _ => ?_, fun h => by simp [hm c2.1.2] at h⟩
    simp only [Option.get!_some]
    split
    next h => exact le_trans h.2.2 hdl
    · exact hdl
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : (stable && pstable' && (!maj && maj')) = true
  · simp only [c3, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at c3
    refine ⟨fun _ => ?_, fun h => by simp [c3.2.2] at h⟩
    simp only [Option.get!_some]
    apply Nat.ite_le_of
    · exact fun h => h.2.2
    · intro _; omega
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : (!maj') = true
  · simp [c4]
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at c4
  refine ⟨fun hs => ?_, fun h => by simp [c4] at h⟩
  by_cases c5 : tr.deadline.isSome = true
  · simp only [c5, ↓reduceIte, true_and] at hs ⊢
    apply Option.get!_ite_le_of
    · exact fun h => hd h.1
    · intro _
      simp only [Option.get!_some]
      apply Nat.ite_le_of
      · exact fun h => h.2
      · intro _
        apply Nat.ite_le_of
        · exact hd
        · intro _; omega
  · simp only [c5, Bool.false_eq_true, ↓reduceIte] at hs

theorem invar_next_vc_nextExtra {Private Message Nonce : Type}
    (pcall : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (xz : AbstractHSViewChangeVote.Summary)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (hd : st.extra.deadline.isSome = true →
      st.extra.deadline.get! ≤ st.time + (st.delay + 1) + (st.delay + 1))
    (hm : st.xz.msent = true → xz.msent = true) :
    let ex := AbstractHSViewChangeVote.nextExtra pcall crypto codec st xz tr
    ex.params = st.extra.params ∧
    (ex.deadline.isSome = true → ex.deadline.get! ≤ st.time + (st.delay + 1) +
        (st.delay + 1)) ∧
    (xz.msent = false → ex.deadline.isNone = true) := by
  intro ex
  have := invar_next_vc_nextDeadline_bounds st.stable
    ((st.extra.pstable && (st.stable || !decide
        (AbstractHSViewChangeVote.PerturbProtocolStable pcall crypto
          codec st tr))) ||
      tr.abs.pstable) st.time st.delay
    (ProtocolDefinitions.duration st.extra.params.duration0 st.size
        (AbstractHSViewChangeVote.stepFailures tr))
    st.extra.deadline st.xz.msent xz.msent xz.delivered tr.abs hd hm
  exact ⟨rfl, this.1, this.2⟩

theorem transitions_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (q : Query) (hq : args.qy = some q) :
    transition1 args.crypto args.codec args.tr args.ctx0 args.qy =
      ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ dest ctx l)) q ctx) l), args.tr.abs.first⟩ ∧
    transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
      ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ dest ctx l)) q ctx) l), args.tr.abs.second⟩ := by
  constructor
  · simp only [transition1, base1, hb, hq]
  · simp only [transition2, hb, hq]

theorem next_ctx0_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (c : Context)
    (h : args.qy.isSome = true) :
    nextNodes { args with ctx0 := c } = nextNodes args ∧
    next { args with ctx0 := c } = next args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h
  have hN : nextNodes ⟨crypto, cparams, codec, c, pcall0, st, ⟨base, abs⟩,
      some q⟩ = nextNodes ⟨crypto, cparams, codec, ctx0, pcall0, st,
        ⟨base, abs⟩, some q⟩ := by
    simp only [nextNodes, transition1_some _ _ _ c ctx0,
      transition2_some _ _ _ c ctx0]
  refine ⟨hN, ?_⟩
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [next, hN, nextExtra, transition1_some _ _ _ c ctx0,
      transition2_some _ _ _ c ctx0]

theorem interpretTransition_witnesses {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h : args.qy.isSome = true) :
    let atr := interpretTransition args.pcall0 args.cparams args.crypto
      args.codec args.st args.tr args.qy
    atr.priv = (interpretExtra args.codec (next args)).priv ∧
    atr.prepare = interpretNextPrepareCertificate args ∧
    atr.precommit = interpretNextPrecommitCertificate args ∧
    atr.earlysend = decide (InterpretNextEarlySend args) ∧
    atr.vproof = interpretNextViewProof args ∧
    atr.eproof = interpretNextEntryProof args ∧
    atr.pvote = interpretNextPrepareVote args := by
  intro atr
  have e := fun c => next_ctx0_node_next_local args c h
  have hs : ∀ c, stepNodes { args with ctx0 := c } = stepNodes args := by
    intro c
    simp only [stepNodes, (e c).1]
  simp only [atr, interpretTransition, interpretNextPrepareCertificate,
    interpretNextPrecommitCertificate, InterpretNextEarlySend,
    interpretNextViewProof, interpretNextEntryProof, interpretNextPrepareVote]
  simp only [hs, (e _).2, and_self, true_and, and_true]
  exact decide_eq_decide.mpr Iff.rfl

theorem eb_step_is_rule_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h4 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st) :
    let pcall := applyCodec args.pcall0 args.codec
    let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
    let st1 :=
      proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
      ctx.unseal_
    ¬ args.st.nodes[dest]!.get!.first.retired ∧
    ¬ AbstractHotStuffRound.Retiring st1.time tr1 ∧
    AbstractHotStuffRound.RetireOk st1.node tr1 ∧
    ¬ AbstractHotStuffRound.Broken st1.extra st1.node tr1 ∧
    AbstractHotStuffRound.nextNodeLocal pcall.first args.crypto
        (AbstractProtocol2Sum.codec1 args.codec) st1 tr1 =
      AbstractHotStuffRound.nextNodeRule pcall.first args.crypto
        (AbstractProtocol2Sum.codec1 args.codec) st1 tr1 ∧
    (let leader := HotStuffViewRestriction.leader args.st.extra
        args.st.nodes.length
     st1.leaderok = decide (leader < args.st.nodes.length ∧
         args.st.nodes[leader]!.isSome = true)) := by
  have hR := eb_step_is_rule args (by rw [hb]; trivial) (by rw [hb]; exact hv.1)
    (by rw [hb]; exact hv.2) h4 h5
  rw [hb] at hR
  obtain ⟨-, -, -, -, a, b, c, e, f, g⟩ := hR
  exact ⟨a, b, c, e, f, g⟩

theorem context_step_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hctx : ContextStepArgs args) :
    (∀ i, i < args.st.nodes.length ∧ args.st.nodes[i]!.isSome = true →
      AbstractHotStuffView.ValidContextNodeAt
        (interpretPrivateCall args.pcall0 args.codec)
        (interpretPrivate args.st) (interpretNodeHelper args.st.nodes[i]!.get!)
        ctx.toReads args.st.extra.first.params.view) ∧
    AbstractHotStuffRound.ValidContextExtra args.st.extra.first ctx.unseal_ := by
  simp only [ContextStepArgs, AbstractHotStuffView.ContextStep, hb] at hctx
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  have hhon : ∃ node : AbstractHotStuffView.Node, HonestNode
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes dest node := by
    refine ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩
    · simpa [ProofBuilder.semiInterpretStateExtra, hl] using hv.1
    · simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, Option.isSome_map]
      exact hv.2
  obtain ⟨hn, he, -⟩ := hctx hhon
  refine ⟨fun i hi => ?_, he⟩
  have := (AbstractHotStuffView.validContextNodes_iff _ _ _ _ _).1 hn i
    (by
      refine ⟨by simpa [ProofBuilder.semiInterpretStateExtra, hl] using hi.1,
        ?_⟩
      simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, Option.isSome_map]
      exact hi.2)
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp hi.2
  simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_getElem!,
    hn', Option.map_some, Option.get!_some] at this
  rw [hn', Option.get!_some]
  exact this

theorem round_ruleCtxOk_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h4 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (hctx : ContextStepArgs args) :
    let pcall := applyCodec args.pcall0 args.codec
    let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
    let st1 :=
      proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
      ctx.unseal_
    (match tr1.base with
      | .local_ _ c1 _ =>
        AbstractHotStuffRound.ValidContextExtra st1.extra c1.unseal_ ∧
          st1.xz.validContext = true ∧ AbstractHotStuffRound.RetireOk st1.node tr1
      | .global _ => True) ∧
    st1.extra.ctxok = true ∧
    HotStuffRoundRestriction.RuleCtxOk st1 tr1 = true := by
  intro pcall tr1 st1
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h4
  obtain ⟨-, -, hro, -, -, -⟩ := eb_step_is_rule_local args dest ctx l hb hv h4 h5
  obtain ⟨hvn, hve⟩ := context_step_local args dest ctx l hb hv hctx
  have hok : st1.extra.ctxok = true := h5.2.2.2.2.2.2.2.1.1
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx)
    l
  have htr1 : tr1.base = .local_ dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    simp only [tr1, transition1, base1, hb, hq, e1]
  have hstep : AbstractHotStuffRound.ValidContextExtra st1.extra ctx.unseal_ ∧
      st1.xz.validContext = true ∧
      AbstractHotStuffRound.RetireOk st1.node tr1 := by
    refine ⟨hve, ?_, hro⟩
    simp only [st1, proxy1, summarize1, decide_eq_true_eq]
    intro i hi hvp
    exact (hvn i hi).1 hvp
  refine ⟨?_, hok, ?_⟩
  · rw [htr1]; exact hstep
  · unfold HotStuffRoundRestriction.RuleCtxOk
    rw [htr1]
    simp only [hok, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    left
    exact hstep

theorem viewChange_check_equivalences {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : QueryValidity args)
    (h2 : args.qy.isSome = true) :
    match args.tr.base, args.qy with
    | .local_ _ ctx _, some qy =>
      let pcall := applyCodec args.pcall0 args.codec
      let ccheck := checkPrepareCertificate args.st.extra.second.params.view
        args.st.extra.first.priv
        (roundAnyCertx pcall.first) ctx.checkEarlierCertificate
      let ccheck' := HotStuffViewImplementation.routedCheck qy
        ctx.checkEarlierCertificate
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      AbstractHSViewChangeVote.VoteNewCertificateEquivalent
          pcall.second.voteNewCertificate ∧
      AbstractHSViewChangeVote.AddPrepareCertificateEquivalent
          pcall.second.Pcert' ∧
      AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence ccheck
        ccheck' ∧
      (match tr2.base with
        | .local_ _ ctx2 _ =>
          AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence ccheck
            ctx2.checkPrepareCertificate ∧
          AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence
            ctx2.checkPrepareCertificate ccheck ∧
          ctx2.checkViewProof = ctx.checkEntry
        | .global _ => True)
    | _, _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => cases qy <;> trivial
  | local_ dest ctx l =>
  have hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := h1.1; simp only at this; exact this.mpr h2
  obtain ⟨q, hq, ⟨hE, -⟩, hV⟩ := queryValidity_local _ dest ctx l rfl hv h1
  simp only at hq; subst hq
  obtain ⟨hview, -, -, -, hvn, hap⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hany, -, -, -, -, -, hlp, hlpc, hlc, -⟩ := hE
  simp only [AbstractProtocol2Sum.state2] at hview
  simp only [AbstractProtocol2Sum.state1] at hlp hlpc hlc
  have hcc : AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence
      (checkPrepareCertificate st.extra.second.params.view st.extra.first.priv
        (roundAnyCertx (applyCodec pcall0 codec).first)
          ctx.checkEarlierCertificate)
      (HotStuffViewImplementation.routedCheck q
        ctx.checkEarlierCertificate) := by
    intro pcert
    simp only [AbstractHSViewChangeVote.CheckPrepareCertificateEquivalenceAt,
      checkPrepareCertificate, HotStuffViewImplementation.routedCheck,
      HotStuffViewImplementation.checkCertificate, hview]
    split
    · simp only [hany pcert, hlp pcert, hlpc pcert, hlc pcert, roundAnyCertx]
    · rfl
  obtain ⟨l2, e2⟩ := lockstep2_local codec dest
    (HotStuffViewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
  refine ⟨hvn, hap, hcc, ?_⟩
  simp only [transition2, e2]
  exact ⟨hcc, fun p => (hcc p).symm, rfl⟩

theorem nodesCommitSends_semi_interpret {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    AbstractHotStuffView.nodesCommitSends
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesCommitSends st.nodes := by
  apply List.ext_getElem
  · simp [AbstractHotStuffView.nodesCommitSends, nodesCommitSends,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [AbstractHotStuffView.nodesCommitSends, nodesCommitSends,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have hi : i < st.nodes.length := by simpa [nodesCommitSends] using h2
    cases hn : st.nodes[i] with
    | none => simp
    | some n =>
      simp only [interpretNode, interpretNodeHelper, Option.isSome_some,
        Option.get!_some, true_and, Bool.and_eq_true, Option.isSome_map]
      rcases hp : n.first.pccert with _ | ⟨a, b, c⟩ <;> simp

theorem computeCommittable_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    AbstractHotStuffView.ComputeCommittable
      (ProofBuilder.semiInterpretNodes interpretNode codec st) ↔
      (computeCommitSend st.nodes).isSome = true := by
  rw [AbstractHotStuffView.computeCommittable_iff]
  simp only [nodesCommitSends_semi_interpret codec st,
    seqHonest_semiInterpretNodes, computeCommitSend,
      semiInterpretNodes_getElem!]
  generalize SeqUtil.find _ = id0
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [hl]
  by_cases hi : id0 < st.nodes.length
  · cases hn : st.nodes[id0]! with
    | none => simp
    | some n =>
      simp only [hi, Option.map_some, Option.isSome_some, Option.get!_some,
        interpretNodeHelper, true_and, Bool.and_eq_true, Option.isSome_map]
      by_cases hp : n.first.pccert.isSome = true ∧ n.first.cvote.isSome = true
      · simp [hp]
      · simp only [hp, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
          iff_false]
        tauto
  · simp [hi]

theorem computeCommitSend_send {P1 P2 : Type} (st : State P1 P2)
    (hic : InterpretContextOkNodes st.extra st.nodes)
    (hc : (computeCommitSend st.nodes).isSome = true) :
    st.extra.first.send.isSome = true ∧
    computeCommitSend st.nodes = some st.extra.first.send.get!.1 := by
  simp only [computeCommitSend] at hc ⊢
  generalize SeqUtil.find _ = id0 at hc ⊢
  split at hc
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have := (hic id0 ⟨hcond.1, hcond.2.1⟩).2.1 hcond.2.2.1
    exact ⟨this.1, by rw [this.2]⟩
  · simp at hc

theorem commit_receive_transition_correspondence {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2))
    (cparams : List (Option HotStuffViewImplementation.Parameters2))
    (st : State P1 P2) (id : NodeID) (evt : Event) (qy : Query)
    (unseal_ : PreprepareAPI.UnsealQ)
    (h1 : Invar crypto codec st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 :
      let _apcall := interpretPrivateCall pcall0
      let spec1 := AbstractHotStuffRound.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractHSViewChangeVote.spec (Private := P2)
        (Message := M2) (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
        (spec1.Qyp crypto (AbstractProtocol2Sum.codec1 codec)
          pcall0.first)
        (spec2.Qyp crypto (AbstractProtocol2Sum.codec2 codec)
          pcall0.second)
      qyp st id evt qy) :

    let pcall := applyCodec pcall0 codec
    let codec1 := AbstractProtocol2Sum.codec1 codec
    let csend := computeCommitSend st.nodes

    let apcall := interpretPrivateCall pcall0 codec
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let asp := AbstractHotStuffView.proxy ast
      (interpretNodeHelper st.nodes[id]!.get!)

    AbstractHotStuffView.CommitReceiveTransitionOk codec apcall asp id evt
      unseal_
    ↔
    AbstractHotStuffRound.CommitReceiveTransitionOk codec1 unseal_
      pcall.first csend
      st.nodes.length st.extra.first.priv st.nodes[id]!.get!.first id evt := by
  intro pcall codec1 csend apcall ast asp
  have hNI : NodesInvar st := h1.2.2.2.2.1
  have hicn : InterpretContextOkNodes st.extra st.nodes := h1.2.2.2.2.2.2.1.1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have e_node : st.nodes[id]!.get! = n := by rw [hn]; rfl
  have g_node : asp.node = interpretNodeHelper n := by
    simp only [asp, AbstractHotStuffView.proxy_old, e_node]
  have g_extra : asp.extra = interpretExtra codec st := rfl
  have g_comm : asp.xz.committable = decide (AbstractHotStuffView.ComputeCommittable
      (ProofBuilder.semiInterpretNodes interpretNode codec st)) := rfl
  rw [e_node]
  clear_value asp
  cases evt with
  | message msg sigs =>
    simp only [AbstractHotStuffView.CommitReceiveTransitionOk,
      AbstractHotStuffRound.CommitReceiveTransitionOk,
      g_node, g_extra, g_comm]
    simp only [interpretExtra, interpretPrivate, interpretNodeHelper, apcall,
      interpretPrivateCall_commit, interpretCommit, decide_eq_true_eq,
      computeCommittable_iff codec st, codec1,
        AbstractProtocol2Sum.codec1,
      AbstractProtocol2Sum.decode1, SumCodec2.decode1, csend, pcall]
    generalize hph : (applyCodec pcall0 codec).first.phase
      (HotStuffRoundAPI.checkViewProof unseal_)
      st.extra.first.priv id msg sigs = ph
    cases hd : codec.dec msg with
    | none => simp
    | some u =>
      cases u with
      | second m => simp
      | first b =>
        have hcv : AbstractHotStuffView.CheckViewProof
            (interpretPrivateCall pcall0 codec) unseal_
            (interpretPrivate st) (interpretNodeHelper n) id
              (Runtime.Event.message msg sigs) ↔
            AbstractHotStuffRound.CheckViewProof
              (applyCodec pcall0 codec).first unseal_
              st.extra.first.priv n.first id
                (Runtime.Event.message msg sigs) := by
          simp only [AbstractHotStuffView.CheckViewProof,
            AbstractHotStuffRound.CheckViewProof,
            interpretPrivateCall_vproof, interpretViewProof, hd,
              interpretNodeHelper]
          rfl
        simp only [interpretPrivate, interpretNodeHelper] at hcv
        cases ph with
        | noop => simp
        | commit cert val =>
          simp only [Option.isSome_some, true_and]
          rw [hcv]
          cases hc : computeCommitSend st.nodes with
          | none => simp
          | some c =>
            obtain ⟨hsend, hceq⟩ :=
              computeCommitSend_send st hicn (by rw [hc]; rfl)
            rw [hc] at hceq
            simp only [Option.isSome_some, Option.get!_some, hsend,
                true_and, ne_eq]
            by_cases hv : val = c
            · subst hv
              simp only [not_true_eq_false, ↓reduceIte,
                  Option.isSome_some, true_and, Option.get!_some]
              have := Option.some.inj hceq
              constructor
              · rintro ⟨-, hcc, hcv⟩; exact ⟨hcv, hcc⟩
              · rintro ⟨hcv, hcc⟩
                exact ⟨this, hcc, hcv⟩
            · simp [hv]
  | _ =>
     simp [AbstractHotStuffView.CommitReceiveTransitionOk,
      AbstractHotStuffRound.CommitReceiveTransitionOk]

theorem query_phase_send_bridge {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (fV : AbstractHotStuffView.Node → Option ViewValue)
    (fR : AbstractHotStuffRound.Node → Option ViewValue)
    (h : ∀ i n, i < st.nodes.length → st.nodes[i]! = some n →
      fV (interpretNodeHelper n) = fR n.first) :
    let anodes := ProofBuilder.semiInterpretNodes interpretNode codec st
    let rnodes := AbstractProtocol2Sum.nodes1 st.nodes
    (Dafny.Seq.gen anodes.length (fun i : Fin anodes.length =>
      if anodes[i].isSome = true then fV anodes[i].get! else none)) =
      (Dafny.Seq.gen rnodes.length (fun i : Fin rnodes.length =>
        if rnodes[i].isSome = true then fR rnodes[i].get! else none)) ∧
    (∀ id, ifHonest anodes id fV none = ifHonest rnodes id fR none) := by
  intro anodes rnodes
  have hl : anodes.length = st.nodes.length := by
    simp [anodes, ProofBuilder.semiInterpretNodes]
  have hl1 : rnodes.length = st.nodes.length := by
    simp [rnodes]
  have ha : ∀ i, anodes[i]! = Option.map interpretNodeHelper st.nodes[i]! :=
    fun i => semiInterpretNodes_getElem! codec st i
  have hr : ∀ i,
      rnodes[i]! = Option.map (fun n : Node => n.first) st.nodes[i]! :=
    fun i => nodes1_getElem! st.nodes i
  have key : ∀ i, i < st.nodes.length →
      (if anodes[i]!.isSome = true then fV anodes[i]!.get! else none) =
      (if rnodes[i]!.isSome = true then fR rnodes[i]!.get! else none) := by
    intro i hi
    rw [ha, hr]
    cases hn : st.nodes[i]! with
    | none => simp
    | some n => simpa using h i n hi hn
  refine ⟨?_, fun id => ?_⟩
  · apply List.ext_getElem
    · simp [hl, hl1]
    · intro i h1 h2
      simp only [Dafny.Seq.getElem_gen, Fin.getElem_fin]
      have hi : i < st.nodes.length := by simpa [hl] using h1
      have := key i hi
      rwa [getElem!_pos anodes i (by rw [hl]; exact hi),
        getElem!_pos rnodes i (by rw [hl1]; exact hi)] at this
  · rw [ifHonest_eq_ite_get!, ifHonest_eq_ite_get!, hl, hl1]
    by_cases hid : id < st.nodes.length
    · have := key id hid
      simp only [hid, true_and]
      split_ifs at this ⊢ <;> simp_all
    · simp [hid]

theorem query_seqHonest_bridge {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    AbstractHotStuffView.seqHonest
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.seqHonest
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
  rw [seqHonest_semiInterpretNodes, seqHonest_nodes1]

theorem prepare_send_bridge {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (h : NodesInvar st) :
    AbstractHotStuffView.computePrepareSend
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.computePrepareSend
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
  have hb := query_phase_send_bridge codec st (fun n => n.pvote.map (·.1))
    (·.pvote) (by
      intro i n hi hn
      have hm := (h i ⟨hi, by rw [hn]; rfl⟩)
      simp only [hn, Option.get!_some] at hm
      have hp : PvoteMatch n.first := hm.2.2.2.2.2.2.2
      simp only [interpretNodeHelper]
      cases hv : n.first.pvote with
      | none => simp
      | some v =>
        have := (hp (by rw [hv]; rfl)).1
        simp [this])
  dsimp only at hb
  have hL : AbstractHotStuffView.nodesPrepareSends
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.nodesPrepareSends
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
    refine Eq.trans ?_ hb.1
    simp only [AbstractHotStuffView.nodesPrepareSends]
    congr 1; funext i
    cases (ProofBuilder.semiInterpretNodes interpretNode codec st)[i].isSome
      <;> cases (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[i].get!.pvote <;> simp
  simp only [AbstractHotStuffView.computePrepareSend,
    AbstractHotStuffRound.computePrepareSend, hL, query_seqHonest_bridge]
  exact hb.2 _

theorem precommit_send_bridge {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (h : NodesInvar st) :
    AbstractHotStuffView.computePrecommitSend
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.computePrecommitSend
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
  have hb := query_phase_send_bridge codec st
    (fun n => if n.pcommit = true then n.pcert.map (·.2) else none)
    (·.pcvote) (by
      intro i n hi hn
      have hm := (h i ⟨hi, by rw [hn]; rfl⟩)
      simp only [hn, Option.get!_some] at hm
      obtain ⟨hr, -, hf⟩ := hm.2.2.2.2.2.1
      have e := hf hr
      simp only [interpretNodeHelper]
      simp only [e]
      rcases n.first.pcert with _ | ⟨a, b, c⟩
      · simp
      · cases c <;> simp)
  dsimp only at hb
  have hL : AbstractHotStuffView.nodesPrecommitSends
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.nodesPrecommitSends
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
    refine Eq.trans ?_ hb.1
    simp only [AbstractHotStuffView.nodesPrecommitSends]
    congr 1; funext i
    cases (ProofBuilder.semiInterpretNodes interpretNode codec st)[i].isSome
      <;> cases (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[i].get!.pcert <;>
      cases (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[i].get!.pcommit <;> simp
  simp only [AbstractHotStuffView.computePrecommitSend,
    AbstractHotStuffRound.computePrecommitSend, hL, query_seqHonest_bridge]
  exact hb.2 _

theorem pvote_corr_node_next_local {Private Nonce : Type}
    (r r' : AbstractHotStuffRound.Node) (v : AbstractHSViewChangeVote.Node)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (c1 : HotStuffRoundAPI.Context) (w : Option (ViewValue × ViewProof))
    (G : Prop)
    (pcall : AbstractHotStuffView.PrivateCall Private) (evt : Event)
    (hG : G → (c1.unseal_ w.get!.2 ()).isSome ∧
      (c1.unseal_ w.get!.2 ()).get!.1 = w.get!.1)
    (hGm : G → match evt with
      | .message msg sigs =>
        pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs = some w.get!.2
      | _ => False)
    (hb : tr.base = .local_ dest ctx l)
    (hnode : st.node.pvote = (interpretNodeHelper ⟨r, v⟩).pvote)
    (hvc : st.node.vcsent = v.send.isSome)
    (hpvm : PvoteMatch r)
    (hprecv' : r'.precv = if r.precv.isSome then r.precv
      else if w.isSome ∧ G then w
      else r.precv)
    (hpvote' : r'.pvote = if r.pvote.isNone ∧ r.precv.isNone ∧
        r'.precv.isSome ∧ AbstractHotStuffRound.MayVoteOk c1 r'.precv.get!.2 ∧
        r'.vproof.isSome
      then some r'.precv.get!.1 else r.pvote)
    (hc1 : c1.unseal_ = ctx.unseal_ ∧ c1.mayVote = ctx.mayVote ∧
      c1.stopped () = (v.send.isSome || ctx.left ()))
    (hw : tr.abs.pvote = if r.pvote.isNone ∧ r'.pvote.isSome ∧
        r'.precv.isSome then some r'.precv.get!.2 else none) :
    (interpretNodeHelper ⟨r', v⟩).pvote =
      AbstractHotStuffView.nextPrepareVote pcall evt st tr r'.vproof := by
  obtain ⟨hu, hm, hs⟩ := hc1
  simp only [interpretNodeHelper] at hnode ⊢
  unfold AbstractHotStuffView.nextPrepareVote
  rw [hb]
  cases hp : r.pvote with
  | some a =>
    obtain ⟨hpr, -⟩ := hpvm (by rw [hp]; rfl)
    have e1 : r'.precv = r.precv := by rw [hprecv', if_pos hpr]
    have e2 : r'.pvote = r.pvote := by
      rw [hpvote', hp]; simp
    rw [hnode, hp, e1, e2, hp]
    simp [hpr]
  | none =>
    have hn0 : st.node.pvote = none := by rw [hnode, hp]; simp
    rw [hn0]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases hp' : r'.pvote with
    | none =>
      rw [hw, hp']
      simp
    | some b =>
      have hp0 := hp'
      have hcond : r.pvote.isNone = true ∧ r.precv.isNone = true ∧
          r'.precv.isSome = true ∧
          AbstractHotStuffRound.MayVoteOk c1 r'.precv.get!.2 ∧
          r'.vproof.isSome = true := by
        by_contra hx
        rw [hpvote', if_neg hx, hp] at hp'; cases hp'
      obtain ⟨-, hrn, hrs, hmv, hvs⟩ := hcond
      rw [hpvote', if_pos ⟨by rw [hp]; rfl, hrn, hrs, hmv, hvs⟩] at hp0
      have hpre : ((c1.unseal_ r'.precv.get!.2 ()).isSome = true ∧
          (c1.unseal_ r'.precv.get!.2 ()).get!.1 = r'.precv.get!.1) ∧
          (match (generalizing := false) evt with
            | .message msg sigs =>
              pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs =
                some r'.precv.get!.2
            | _ => False) := by
        have hrn' : r.precv.isSome = false := by
          simpa using hrn
        rw [hprecv'] at hrs ⊢
        simp only [hrn', Bool.false_eq_true, ↓reduceIte] at hrs ⊢
        split
        next h => exact ⟨hG h.2, hGm h.2⟩
        next h =>
          rw [if_neg h] at hrs
          simp only [Option.isSome_iff_ne_none, ne_eq] at hrs hrn
          exact absurd (Option.isNone_iff_eq_none.mp (by simpa using hrn)) hrs
      rw [hw]
      simp only [hp, Option.isNone_none, hp', Option.isSome_some, hrs,
        and_self, ↓reduceIte, Option.get!_some, true_and]
      have hb' : b = r'.precv.get!.1 := (Option.some.inj hp0).symm
      obtain ⟨hmv1, hmv2⟩ := hmv
      rw [hs] at hmv2
      have hns : AbstractHotStuffView.NotStopped st.node ctx := by
        unfold AbstractHotStuffView.NotStopped
        rw [hvc]
        simpa [Bool.or_eq_true, not_or] using hmv2
      obtain ⟨hpre, hmsg⟩ := hpre
      rw [hu] at hpre
      rw [if_pos ⟨hmsg, hpre.1, by rw [← hm]; exact hmv1, hns, hvs⟩, hpre.2, hb']

theorem pvote_rise_msg {Private Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private) (evt : Event)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce)
    (vp : Option (ViewProof × ViewValue × Option ValueCertificate))
    {x : ViewValue × ViewProof} (h0 : st.node.pvote = none)
    (h : AbstractHotStuffView.nextPrepareVote pcall evt st tr vp = some x) :
    ∃ dest ctx l msg sigs, tr.base = .local_ dest ctx l ∧
      evt = .message msg sigs ∧
      pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs = some x.2 := by
  unfold AbstractHotStuffView.nextPrepareVote at h
  simp only [h0, Option.isSome_none, Bool.false_eq_true, ite_false] at h
  cases hb : tr.base with
  | global _ => rw [hb] at h; simp at h
  | local_ dest ctx l =>
    rw [hb] at h
    simp only at h
    split_ifs at h with hc
    · cases h
      have hm := hc.2.1
      cases evt with
      | message msg sigs => exact ⟨dest, ctx, l, msg, sigs, rfl, rfl, hm⟩
      | _ => exact (hm : False).elim

theorem stepped_query_facts {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query) (n : Node)
    (hn : st.nodes[id]! = some n) (hid : id < st.nodes.length)
    (hE : AbstractHotStuffRound.QueryValidHelper (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.codec1 codec)
      (AbstractProtocol2Sum.state1 st) id evt qy.first)
    (hV : AbstractHSViewChangeVote.QueryValidHelper
      (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.state2 st) id evt qy.second)
    (hok : st.extra.first.ctxok = true) (hret : ¬ n.first.retired = true) :
    AbstractHotStuffRound.NowEnterViewOk (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.codec1 codec)
      (AbstractProtocol2Sum.state1 st) id evt n.first qy.first.nowEnterView ∧
    AbstractHSViewChangeVote.NowEnterViewOk (applyCodec pcall0 codec).second
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
      evt n.second qy.second.nowEnterView ∧
    (∀ unseal_ : PreprepareAPI.UnsealQ,
      AbstractHotStuffRound.PhaseReceiveOk (AbstractProtocol2Sum.codec1 codec)
        (applyCodec pcall0 codec).first.pphase unseal_
        (AbstractHotStuffRound.computePrepareSend
          (AbstractProtocol2Sum.nodes1 st.nodes))
        st.extra.first.priv n.first.pcert.isSome id evt →
      st.extra.first.send.isSome = true ∧
      AbstractHotStuffRound.computePrepareSend
        (AbstractProtocol2Sum.nodes1 st.nodes) =
        some st.extra.first.send.get!.1) ∧
    (∀ unseal_ : PreprepareAPI.UnsealQ,
      AbstractHotStuffRound.PhaseReceiveOk (AbstractProtocol2Sum.codec1 codec)
        (applyCodec pcall0 codec).first.pcphase unseal_
        (AbstractHotStuffRound.computePrecommitSend
          (AbstractProtocol2Sum.nodes1 st.nodes))
        st.extra.first.priv n.first.pccert.isSome id evt →
      st.extra.first.send.isSome = true ∧
      AbstractHotStuffRound.computePrecommitSend
        (AbstractProtocol2Sum.nodes1 st.nodes) =
        some st.extra.first.send.get!.1) := by
  obtain ⟨-, -, hnodeR, -⟩ := hE
  obtain ⟨-, hnodeV, -⟩ := hV
  have hn1 : (AbstractProtocol2Sum.state1 st).nodes[id]! = some n.first := by
    simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, hn,
      Option.map_some]
  have hn2 : (AbstractProtocol2Sum.state2 st).nodes[id]! = some n.second :=
    by simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
      Option.map_some]
  have hhon1 : HonestNode (AbstractProtocol2Sum.state1 st).nodes id
      n.first := honestNode_iff_get!.2
    ⟨by simpa [AbstractProtocol2Sum.state1] using hid, by rw [hn1]; rfl,
      by rw [hn1]; rfl⟩
  have hhon2 : HonestNode (AbstractProtocol2Sum.state2 st).nodes id
      n.second := honestNode_iff_get!.2
    ⟨by simpa [AbstractProtocol2Sum.state2] using hid, by rw [hn2]; rfl,
      by rw [hn2]; rfl⟩
  obtain ⟨-, -, -, -, -, hNP, -, -, -, -, -, -, hNEV, -⟩ := hnodeR n.first hhon1
  obtain ⟨hNEVv, -⟩ := hnodeV n.second hhon2
  obtain ⟨hNP1, hNP2⟩ := hNP ⟨hok, hret⟩
  refine ⟨hNEV, hNEVv, fun u hP => ?_, fun u hP => ?_⟩
  · obtain ⟨hc, hs⟩ := hNP1 u
    obtain ⟨hs1, hs2, hs3, -⟩ := hs (hc ⟨hok, hP⟩)
    exact ⟨hs1, hs3.trans (congrArg some hs2)⟩
  · obtain ⟨hc, hs⟩ := hNP2 u
    obtain ⟨hs1, hs2, hs3, -⟩ := hs (hc ⟨hok, hP⟩)
    exact ⟨hs1, hs3.trans (congrArg some hs2)⟩

theorem roundEntry_eq {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (qy : Query) (n : Node)
    (hR : AbstractHotStuffRound.NowEnterViewOk (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.codec1 codec)
      (AbstractProtocol2Sum.state1 st) id (.message msg sigs) n.first
      qy.first.nowEnterView)
    (unseal_ : PreprepareAPI.UnsealQ) :
    HotStuffViewImplementation.roundEntry qy unseal_ =
      if n.first.vproof.isNone = true then
        (AbstractHotStuffView.messageViewProof
          (interpretPrivateCall pcall0 codec) unseal_ false
          (interpretPrivate st) id msg sigs).bind
          AbstractHotStuffView.proposalEntry
      else none := by
  have hk := hR unseal_ (fun () => false)
  simp only [HotStuffViewImplementation.roundEntry]
  generalize he : qy.first.nowEnterView unseal_ (fun () => false) = e at hk ⊢
  obtain ⟨hk1, hk2⟩ := hk
  cases hvn : n.first.vproof with
  | some v =>
    have hpn : (AbstractHotStuffRound.proxy unseal_
        (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.state1 st)
        n.first).node.vproof = some v := hvn
    simp only [hpn, Option.isNone_some, Bool.false_and] at hk1
    cases e with
    | none => simp
    | some x => simp at hk1
  | none =>
    have hpn : (AbstractHotStuffRound.proxy unseal_
        (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.state1 st)
        n.first).node.vproof = none := hvn
    simp only [hpn, Option.isNone_none, Bool.true_and] at hk1 hk2
    have hM : AbstractHotStuffView.messageViewProof
        (interpretPrivateCall pcall0 codec) unseal_ false (interpretPrivate st)
        id msg sigs =
        (AbstractHotStuffRound.nextMessageViewProof unseal_ false
          (applyCodec pcall0 codec).first crypto
          (AbstractProtocol2Sum.codec1 codec)
          (AbstractHotStuffRound.proxy unseal_ (applyCodec pcall0 codec).first
            crypto (AbstractProtocol2Sum.state1 st) n.first)
          id (.message msg sigs)).map (·.1) := by
      simp only [AbstractHotStuffView.messageViewProof,
        AbstractHotStuffRound.nextMessageViewProof, hpn,
        interpretPrivateCall_vproof,
        interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof,
        Option.isNone_none, and_true]
      have hpx : (AbstractHotStuffRound.proxy unseal_
          (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.state1 st)
          n.first).extra.priv = (interpretPrivate st).extra.first.priv := rfl
      rw [hpx]
      cases hd : codec.dec msg with
      | none =>
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
          SumCodec2.decode1, hd]
      | some u =>
        cases u with
        | second w =>
          simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
            SumCodec2.decode1, hd]
        | first b =>
          have hdec1 : ((AbstractProtocol2Sum.codec1 codec).dec msg).isSome =
              true := by
            simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
              SumCodec2.decode1, hd]
          simp only [hdec1, ↓reduceIte]
          generalize (applyCodec pcall0 codec).first.vproof unseal_
            (interpretPrivate st).extra.first.priv id msg sigs = VP
          generalize (applyCodec pcall0 codec).first.pproof unseal_
            (interpretPrivate st).extra.first.priv id msg sigs = PP
          cases VP <;> cases PP <;> simp <;> split_ifs <;> simp_all
    rw [hM]
    generalize AbstractHotStuffRound.nextMessageViewProof unseal_ false
      (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
      (AbstractHotStuffRound.proxy unseal_ (applyCodec pcall0 codec).first
        crypto (AbstractProtocol2Sum.state1 st) n.first)
      id (.message msg sigs) = N at hk1 hk2
    cases N with
    | none =>
      cases e with
      | none => simp
      | some x => simp at hk1
    | some y =>
      have hes : e.isSome = true := by simpa using hk1
      obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp hes
      have hx := hk2 rfl
      simp only [Option.get!_some] at hx
      subst hx
      simp [HotStuffViewImplementation.proposalEntry,
        AbstractHotStuffView.proposalEntry]

theorem vote_nowEnterView_none {Pv Mv : Type}
    (vpcall : AbstractHSViewChangeVote.PrivateCall Pv)
    (vcodec : Codec.Bytes Mv) (vst : AbstractHSViewChangeVote.State Pv)
    (msg : Runtime.Message) (sigs : List Signature)
    (vnode : AbstractHSViewChangeVote.Node)
    (check : HSViewChangeVoteAPI.CheckPrepareCertificateQ →
      HSViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption ViewProof)
    (hV : AbstractHSViewChangeVote.NowEnterViewOk vpcall vcodec vst
      (.message msg sigs) vnode check)
    (hd : vcodec.dec msg = none) (cc : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pf : HSViewChangeVoteAPI.CheckViewProofQ) : check cc pf () = none := by
  have h := (hV cc pf).1
  simp only [AbstractHSViewChangeVote.AcceptVote,
    AbstractHSViewChangeVote.AcceptEntry, hd, Option.isSome_none,
    Bool.false_eq_true, false_and, and_false, or_self, iff_false] at h
  simpa using h

theorem precommit_receive_iff {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (codec : Codec.Bytes (Message M1 M2))
    (st : State P1 P2) (hNI : NodesInvar st) (n : Node) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (unseal_ : PreprepareAPI.UnsealQ) :
    AbstractHotStuffView.PrecommitReceiveTransitionOk codec
      (interpretPrivateCall pcall0 codec)
      (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra codec
        interpretExtra interpretNode st) (interpretNodeHelper n)) id
      (.message msg sigs) unseal_ ↔
    (AbstractHotStuffRound.PhaseReceiveOk (AbstractProtocol2Sum.codec1 codec)
      (applyCodec pcall0 codec).first.pcphase unseal_
      (AbstractHotStuffRound.computePrecommitSend
        (AbstractProtocol2Sum.nodes1 st.nodes))
      st.extra.first.priv n.first.pccert.isSome id (.message msg sigs) ∧
      st.extra.first.send.isSome = true) := by
  have hb := precommit_send_bridge codec st hNI
  have hx : (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra
      codec interpretExtra interpretNode st) (interpretNodeHelper n)).xz.pcsend =
      AbstractHotStuffRound.computePrecommitSend
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
    rw [← hb]; rfl
  have hnode : (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra
      codec interpretExtra interpretNode st) (interpretNodeHelper n)).node =
      interpretNodeHelper n := rfl
  have hextra : (AbstractHotStuffView.proxy
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st) (interpretNodeHelper n)).extra = interpretExtra codec st := rfl
  unfold AbstractHotStuffView.PrecommitReceiveTransitionOk
  simp only [hx, hnode, hextra]
  simp only [interpretExtra, interpretNodeHelper,
    interpretPrivateCall_precommit, interpretPrecommit, interpretPrivate,
    Option.isNone_map, AbstractHotStuffRound.PhaseReceiveOk]
  cases hd : codec.dec msg with
  | none =>
    simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
      SumCodec2.decode1, hd]
  | some u =>
    cases u with
    | second w =>
      simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]
    | first b =>
      simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd, Option.isSome_some, true_and]
      cases (applyCodec pcall0 codec).first.pcphase
          (HotStuffRoundAPI.checkViewProof unseal_) st.extra.first.priv id msg
          sigs with
      | noop => simp
      | commit cert val =>
        cases AbstractHotStuffRound.computePrecommitSend
            (AbstractProtocol2Sum.nodes1 st.nodes) with
        | none => simp
        | some x =>
          by_cases hv : x = val
          · subst hv; simp; tauto
          · simp [hv, Ne.symm hv]

theorem prepare_receive_iff {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (codec : Codec.Bytes (Message M1 M2))
    (st : State P1 P2) (hNI : NodesInvar st) (n : Node) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (unseal_ : PreprepareAPI.UnsealQ) :
    AbstractHotStuffView.PrepareReceiveTransitionOk codec
      (interpretPrivateCall pcall0 codec)
      (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra codec
        interpretExtra interpretNode st) (interpretNodeHelper n)) id
      (.message msg sigs) unseal_ ↔
    (AbstractHotStuffRound.PhaseReceiveOk (AbstractProtocol2Sum.codec1 codec)
      (applyCodec pcall0 codec).first.pphase unseal_
      (AbstractHotStuffRound.computePrepareSend
        (AbstractProtocol2Sum.nodes1 st.nodes))
      st.extra.first.priv n.first.pcert.isSome id (.message msg sigs) ∧
      st.extra.first.send.isSome = true) := by
  have hb := prepare_send_bridge codec st hNI
  have hx : (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra
      codec interpretExtra interpretNode st) (interpretNodeHelper n)).xz.psend =
      AbstractHotStuffRound.computePrepareSend
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
    rw [← hb]; rfl
  have hnode : (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra
      codec interpretExtra interpretNode st) (interpretNodeHelper n)).node =
      interpretNodeHelper n := rfl
  have hextra : (AbstractHotStuffView.proxy
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st) (interpretNodeHelper n)).extra = interpretExtra codec st := rfl
  unfold AbstractHotStuffView.PrepareReceiveTransitionOk
  simp only [hx, hnode, hextra]
  simp only [interpretExtra, interpretNodeHelper,
    interpretPrivateCall_prepare, interpretPrepare, interpretPrivate,
    Option.isNone_map, AbstractHotStuffRound.PhaseReceiveOk]
  cases hd : codec.dec msg with
  | none =>
    simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
      SumCodec2.decode1, hd]
  | some u =>
    cases u with
    | second w =>
      simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]
    | first b =>
      simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd, Option.isSome_some, true_and]
      cases (applyCodec pcall0 codec).first.pphase
          (HotStuffRoundAPI.checkViewProof unseal_) st.extra.first.priv id msg
          sigs with
      | noop => simp
      | commit cert val =>
        cases AbstractHotStuffRound.computePrepareSend
            (AbstractProtocol2Sum.nodes1 st.nodes) with
        | none => simp
        | some x =>
          by_cases hv : x = val
          · subst hv; simp; tauto
          · simp [hv, Ne.symm hv]

theorem ite_vote_entry_isSome {α : Type} {P E : Prop} [Decidable P] [Decidable E]
    (x y : α) :
    ((if P then some x else if E then some y else none).isSome = true) ↔ (P ∨ E) := by
  by_cases hP : P <;> by_cases hE : E <;> simp [hP, hE]

theorem acceptVote_iff_guard {A B C D : Prop} :
    (C ∧ A ∧ B ∧ D) ↔ (A ∧ B ∧ C ∧ D) := by
  constructor
  · rintro ⟨c, a, b, d⟩; exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨c, a, b, d⟩

set_option maxHeartbeats 1000000 in
theorem reachable_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    interpretNode args.codec st' id st'.nodes[id]!.get! =
      AbstractHotStuffView.nextNode ((interpretPrivateCall args.pcall0)
          args.codec)
        args.crypto args.codec ast atr id
        (interpretNode args.codec args.st id args.st.nodes[id]!.get!) := by
  intro ast atr st'
  simp only [ast, atr, st']
  obtain ⟨dest, ctx, l, hb⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l := by revert h4; cases args.tr.base <;> simp
  by_cases hid : id = dest
  swap
  · rw [interpret_next_other args id (by rw [hb]; simp [hid]),
      abstract_nextNode_other args id (by rw [hb]; exact hid)]
  subst hid
  rw [interpret_next_dest args id ctx l hb h2, abstract_nextNode_dest args
      id ctx l hb h2.1]
  obtain ⟨q, hq, ⟨hE, hLQ⟩, hV⟩ := queryValidity_local args id ctx l hb h2 h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  have hIN : interpretNode args.codec args.st id args.st.nodes[id]!.get! =
      interpretNodeHelper n := by rw [e_node]; rfl
  rw [hIN]
  obtain ⟨-, hr, -, hk, -, -⟩ := eb_step_is_rule_local args id ctx l hb h2 h3 h1
  obtain ⟨-, hok, hc⟩ := round_ruleCtxOk_local args id ctx l hb h2 h3 h1 hctx
  obtain ⟨ht1, ht2⟩ := transitions_node_next_local args id ctx l hb q hq
  obtain ⟨wpriv, wprep, wprec, wearly, wvp, wep, wpv⟩ :=
    interpretTransition_witnesses args (by rw [hq]; rfl)
  have hsn := stepNodes_local args id ctx l hb h2
  have h1' := h1
  obtain ⟨-, hview, -, -, hNI, -, hico, -⟩ := h1'
  obtain ⟨-, -, -, hvs, hbare, ⟨hret, hcf, hpcf⟩, hcs, hpvm⟩ :=
    nodeInvar_some _ hNI id n hn
  generalize hC : HotStuffViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx
      = C at ht1 ht2
  rw [e_node] at hr hk hc hok hsn
  rw [ht1] at hr hk hc
  have hS : stepNode args id ctx =
      { first := AbstractHotStuffRound.nextNodeLocal
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
          ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ id C l),
            args.tr.abs.first⟩,
        second := AbstractHSViewChangeVote.nextNodeLocal
          (applyCodec args.pcall0 args.codec).second args.crypto
          (AbstractProtocol2Sum.codec2 args.codec)
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ id C l),
              args.tr.abs.second⟩ n.second)
          ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ id C l),
            args.tr.abs.second⟩ } := by
    simp only [stepNode, e_node, ht1, ht2]
  rw [hS] at hsn ⊢
  have hl2 := AbstractProtocol2Sum.nodes2_spec args.st.nodes
  have hto : q.second.checkTimedOut () = n.second.send.isSome := by
    obtain ⟨-, hV2, -⟩ := hV
    have p2 : id < (AbstractProtocol2Sum.state2 args.st).nodes.length ∧
        (AbstractProtocol2Sum.state2 args.st).nodes[id]!.isSome = true := by
      simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn, ← hl2]
      exact ⟨h2.1, rfl⟩
    have g2 : (AbstractProtocol2Sum.state2 args.st).nodes[id]!.get! =
        n.second := by
      simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
          Option.map_some, Option.get!_some]
    obtain ⟨-, -, -, hto, -⟩ := (forall_honestNode_iff_get! _ _ _).1 hV2 p2
    rw [g2] at hto
    exact hto
  have hu1 : C.first.unseal_ = ctx.unseal_ := by rw [← hC]; rfl
  have hm1 : C.first.mayVote = ctx.mayVote := by rw [← hC]; rfl
  have hs1 : C.first.stopped () = (n.second.send.isSome || ctx.left ()) := by
    rw [← hC]
    simp [HotStuffViewImplementation.context, hto]
  generalize hW : interpretTransition args.pcall0 args.cparams args.crypto
    args.codec args.st args.tr args.qy = W at *
  rw [hb]
  set r' := AbstractHotStuffRound.nextNodeLocal
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
          ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ id C l),
            args.tr.abs.first⟩ with hr'
  set v' := AbstractHSViewChangeVote.nextNodeLocal
          (applyCodec args.pcall0 args.codec).second args.crypto
          (AbstractProtocol2Sum.codec2 args.codec)
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ id C l),
              args.tr.abs.second⟩ n.second)
          ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ id C l),
            args.tr.abs.second⟩ with hv'
  have hwpv : W.pvote = if n.first.pvote.isNone = true ∧
      r'.pvote.isSome = true ∧ r'.precv.isSome = true then
        some r'.precv.get!.2 else none := by
    rw [wpv]; unfold interpretNextPrepareVote; rw [hsn]
  have hwvp : W.vproof = if n.first.vproof.isNone = true ∧
      r'.vproof.isSome = true then some r'.vproof.get!.1 else none := by
    rw [wvp]; unfold interpretNextViewProof; rw [hsn]
  have hwep : W.eproof = if n.second.vproof.isNone = true ∧
      v'.vproof.isSome = true then some v'.vproof.get!.1 else none := by
    rw [wep]; unfold interpretNextEntryProof; rw [hsn]
  have hwprec : W.precommit = if n.first.pccert.isNone = true ∧
      r'.pccert.isSome = true then
        some (r'.pccert.get!.1, r'.pccert.get!.2.1) else none := by
    rw [wprec]; unfold interpretNextPrecommitCertificate; rw [hsn]
  have hwprep : W.prepare = if n.first.pcert.isNone = true ∧
      r'.pcert.isSome = true then
        some (r'.pcert.get!.1, r'.pcert.get!.2.1) else none := by
    rw [wprep]; unfold interpretNextPrepareCertificate; rw [hsn]
  have hwearly : W.earlysend = true ↔ ((∃ cr src msg ps,
      l = .message cr src msg ps) ∧
      n.second.send.isNone = true ∧ v'.send.isSome = true) := by
    rw [wearly, decide_eq_true_iff]; unfold InterpretNextEarlySend
    rw [hsn]; simp only [hb]
    clear_value r' v'
    cases l <;> simp
  generalize hasp : AbstractHotStuffView.proxy
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
      interpretNode args.st) (interpretNodeHelper n) = asp
  have a_node : asp.node = interpretNodeHelper n := by rw [← hasp]; rfl
  have hPV : (interpretNodeHelper ⟨r', v'⟩).pvote =
      AbstractHotStuffView.nextPrepareVote
        (interpretPrivateCall args.pcall0 args.codec)
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l))
        asp ⟨.local_ id ctx l, W⟩ r'.vproof
      := by
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec id C l
    have hpv0 := HotStuffRoundRestriction.abstract_nextNodeLocal_precv
      (applyCodec args.pcall0 args.codec).first args.crypto
      (AbstractProtocol2Sum.codec1 args.codec)
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
      ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ id C l),
        args.tr.abs.first⟩ id C.first l1 e1 hr
    have hpo0 := HotStuffRoundRestriction.abstract_nextNodeLocal_pvote
      (applyCodec args.pcall0 args.codec).first args.crypto
      (AbstractProtocol2Sum.codec1 args.codec)
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
      ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ id C l),
        args.tr.abs.first⟩ id C.first l1 e1 hk hr
    simp only at hpo0
    exact pvote_corr_node_next_local n.first r' n.second asp
      ⟨.local_ id ctx l, W⟩ id ctx l C.first args.tr.abs.first.precv _
      (interpretPrivateCall args.pcall0 args.codec)
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l))
      (fun h => HotStuffRoundRestriction.precvAdopted_unseal h e1)
      (fun h => by
        unfold AbstractHotStuffRound.PrecvAdopted at h
        clear e1
        cases l with
        | message cr src msg ps =>
          simp only [EnumeratedNetwork.transitionEvent]
          rw [interpretPrivateCall_pproof]
          unfold interpretProposalProof
          simp only [AbstractProtocol2Sum.lockstep1] at h
          rcases hd : args.codec.dec msg with _ | ⟨m | m⟩
          · simp [hd] at h
          · simp only [hd] at h ⊢
            rw [← hu1, ← hasp]; exact h.1
          · simp [hd] at h
        | _ => simp only [AbstractProtocol2Sum.lockstep1] at h; exact h.1.elim) rfl
      (by rw [a_node]) (by rw [a_node]; rfl) hpvm hpv0 hpo0 ⟨hu1, hm1, hs1⟩
      hwpv
  have hvp0 := HotStuffRoundRestriction.abstract_nextNodeLocal_vproof
      (applyCodec args.pcall0 args.codec).first args.crypto
      (AbstractProtocol2Sum.codec1 args.codec)
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
      ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ id C l),
        args.tr.abs.first⟩ hk hr
  rw [← hr'] at hvp0
  have f1 : ∀ (c : Cryptosystem Nonce) u, (proxy1 c (applyCodec args.pcall0 args.codec).first args.st
      n.first u).node = n.first := fun _ _ => rfl
  have f2 : ∀ (c : Cryptosystem Nonce) tr2, (proxy2 c (applyCodec args.pcall0 args.codec).second
      args.st tr2 n.second).node = n.second := fun _ _ => rfl
  have f2t : ∀ (c : Cryptosystem Nonce) tr2, (proxy2 c (applyCodec args.pcall0 args.codec).second
      args.st tr2 n.second).time = args.st.time := fun _ _ => rfl
  have f2x : ∀ (c : Cryptosystem Nonce) tr2, (proxy2 c
      (applyCodec args.pcall0 args.codec).second args.st tr2 n.second).extra =
        args.st.extra.second := fun _ _ => rfl
  have f2s : ∀ (c : Cryptosystem Nonce) tr2, (proxy2 c
      (applyCodec args.pcall0 args.codec).second args.st tr2 n.second).size =
        args.st.nodes.length := fun _ _ => rfl
  have f1s : ∀ (c : Cryptosystem Nonce) u, (proxy1 c (applyCodec args.pcall0 args.codec).first
      args.st n.first u).size = args.st.nodes.length := fun _ _ => rfl
  have a_size : asp.size = args.st.nodes.length := by
    rw [← hasp]; simp [AbstractHotStuffView.proxy,
      ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
  have a_time : asp.time = args.st.time := by rw [← hasp]; rfl
  have a_extra : asp.extra = interpretExtra args.codec args.st := by
    rw [← hasp]; rfl
  clear_value r' v'
  cases l with
  | interrupt =>
    have e1 : AbstractProtocol2Sum.lockstep1 (NN := Nonce) args.codec
        (.local_ id C .interrupt) = .local_ id C.first .interrupt := rfl
    have e2 : AbstractProtocol2Sum.lockstep2 (NN := Nonce) args.codec
        (.local_ id C .interrupt) = .local_ id C.second .interrupt := rfl
    have hR := round_nnl_nonmsg (applyCodec args.pcall0 args.codec).first
      args.crypto (AbstractProtocol2Sum.codec1 args.codec) _ _ id C.first
      .interrupt e1 (by intros; simp) hk hr hc
    simp only [← hr'] at hR
    have hVt := vc_nnl_interrupt (applyCodec args.pcall0 args.codec).second
      args.crypto (AbstractProtocol2Sum.codec2 args.codec)
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec
              (.local_ id C .interrupt), args.tr.abs.second⟩ n.second)
      ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ id C .interrupt),
        args.tr.abs.second⟩ id C.second e2
    simp only [← hv'] at hVt
    rw [av_nnl_interrupt _ _ _ _ _ id ctx rfl]
    simp only [f1, f2] at hR hVt
    have hCi : C.second.interrupt () = (match ctx.interrupt () with
      | .wake p => HSViewChangeVoteAPI.InterruptR.wake p none none
      | .propose _ pay _ =>
        match HotStuffViewImplementation.proposalEntry pay with
        | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
        | none => .noop
      | .noop => .noop) := by
      rw [← hC]; rfl
    have hCf : C.first.interrupt () = (match ctx.interrupt () with
      | .propose val pay oc => HotStuffRoundAPI.InterruptR.send val pay oc
      | _ => .noop) := by
      rw [← hC]; rfl
    rw [hvp0, e1] at hR
    have hFVc : r'.vproof = AbstractHotStuffView.nextNodeViewProof
        (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
        ⟨.local_ id ctx .interrupt, W⟩ := by
      rw [hR]
      simp only [AbstractHotStuffRound.nextNodeViewProof, AbstractHotStuffView.nextNodeViewProof, EnumeratedNetwork.transitionEvent, AbstractHotStuffRound.InterruptWakeTransitionOk, AbstractHotStuffView.InterruptWakeTransitionOk, f1, f1s, a_size, a_node, interpretNodeHelper, hCf]
      cases hi : ctx.interrupt () <;> cases h1v : n.first.vproof <;> simp [h1v, h2.1]
    have hPV' := hPV
    rw [hFVc] at hPV'
    rw [hR, hVt, hCi]
    unfold avBase
    dsimp only
    rw [a_node, hPV'.symm]
    simp only [AbstractHotStuffRound.nextNodeViewProof,
      AbstractHotStuffView.nextNodeViewProof,
      AbstractHotStuffView.nextNodeEntryProof, EnumeratedNetwork.transitionEvent,
      AbstractHotStuffRound.InterruptWakeTransitionOk,
      AbstractHotStuffView.InterruptWakeTransitionOk, hCf, f1, f1s, a_size,
      a_node, interpretNodeHelper]
    cases hi : ctx.interrupt () with
    | wake p =>
      cases h1v : n.first.vproof <;> cases h2v : n.second.vproof <;>
        simp [h1v, h2v, h2.1]
    | propose val pay oc =>
      simp only [AbstractHotStuffView.proposalEntry,
        HotStuffViewImplementation.proposalEntry]
      cases h1v : n.first.vproof <;> cases h2v : n.second.vproof <;>
        simp [h1v, h2v, h2.1] <;>
        cases hpe : HotStuffBlock.decodeProposal pay <;> simp [h2v] <;>
        exact ⟨_, _, rfl⟩
    | noop =>
      cases h1v : n.first.vproof <;> cases h2v : n.second.vproof <;>
        simp [h1v, h2v, h2.1]
  | timeout t =>
    have e1 : AbstractProtocol2Sum.lockstep1 (NN := Nonce) args.codec
        (.local_ id C (.timeout t)) = .local_ id C.first (.timeout t) := rfl
    have e2 : AbstractProtocol2Sum.lockstep2 (NN := Nonce) args.codec
        (.local_ id C (.timeout t)) = .local_ id C.second (.timeout t) := rfl
    have hR := round_nnl_nonmsg (applyCodec args.pcall0 args.codec).first
      args.crypto (AbstractProtocol2Sum.codec1 args.codec) _ _ id C.first
      (.timeout t) e1 (by intros; simp) hk hr hc
    simp only [← hr'] at hR
    have hVt := vc_nnl_timeout (applyCodec args.pcall0 args.codec).second
      args.crypto (AbstractProtocol2Sum.codec2 args.codec)
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec
              (.local_ id C (.timeout t)), args.tr.abs.second⟩ n.second)
      ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ id C (.timeout t)),
        args.tr.abs.second⟩ id C.second t e2
    simp only [← hv'] at hVt
    have hFS : AbstractHSViewChangeVote.NodeFirstSendOk (Nonce := Nonce)
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec
              (.local_ id C (.timeout t)), args.tr.abs.second⟩ n.second)
        ⟨AbstractProtocol2Sum.lockstep2 (NN := Nonce) args.codec
          (.local_ id C (.timeout t)), args.tr.abs.second⟩ ↔
        AbstractHotStuffView.NodeFirstSendOk (Nonce := Nonce) asp
          ⟨.local_ id ctx (.timeout t), W⟩ := by
      have hl : (C.second.left () = ctx.left ()) ∧
          C.second.failures () = ctx.failures () := by
        rw [← hC]; exact ⟨rfl, rfl⟩
      have a_d0 : asp.extra.params.duration0 =
          args.st.extra.second.params.duration0 := by rw [← hasp]; rfl
      simp only [AbstractHSViewChangeVote.NodeFirstSendOk,
        AbstractHSViewChangeVote.TimeoutOk, AbstractHSViewChangeVote.stepFailures,
        AbstractHotStuffView.NodeFirstSendOk, AbstractHotStuffView.TimeoutOk,
        AbstractHotStuffView.stepFailures, e2, f2, f2t, a_node, a_time, a_size,
        a_d0, hl, interpretNodeHelper, Option.isNone_map, Option.isSome_map,
        f2x, f2s]
      cases n.second.send <;> simp
    rw [av_nnl_timeout _ _ _ _ _ id ctx t rfl]
    simp only [f1, f2, f2t] at hR hVt
    rw [hvp0, e1] at hR
    have hFVc : r'.vproof = AbstractHotStuffView.nextNodeViewProof
        (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
        ⟨.local_ id ctx (.timeout t), W⟩ := by
      rw [hR]
      simp only [AbstractHotStuffRound.nextNodeViewProof, AbstractHotStuffView.nextNodeViewProof, EnumeratedNetwork.transitionEvent, AbstractHotStuffRound.InterruptWakeTransitionOk, AbstractHotStuffView.InterruptWakeTransitionOk, f1, f1s, a_size, a_node, interpretNodeHelper]
      cases h1v : n.first.vproof <;> simp [h1v]
    have hPV' := hPV
    rw [hFVc] at hPV'
    rw [hR, hVt]
    have hvpc : (if n.second.vproof.get!.2.2.isSome = true then
        some (n.second.vproof.get!.2.2.get!, n.second.vproof.get!.2.1)
        else none) = none := by
      cases hx : n.second.vproof with
      | none => rfl
      | some x =>
        have := (hbare (by rw [hx]; rfl)).2
        rw [hx] at this
        simp only [Option.get!_some] at this
        simp [this]
    rw [hvpc]
    have hpay : ∀ (o : Option (ValueCertificate × ViewValue)),
        (if o.isSome = true then o else none) = o := by
      intro o; cases o <;> rfl
    rw [hpay]
    unfold avBase
    dsimp only
    rw [a_node, hPV'.symm, a_time]
    have hgp : C.second.getPrepareCertificate = ctx.getPrepareCertificate := by
      rw [← hC]; rfl
    by_cases ht : t ≤ args.st.time
    · by_cases hf : AbstractHotStuffView.NodeFirstSendOk (Nonce := Nonce) asp
          ⟨.local_ id ctx (.timeout t), W⟩
      · rw [if_pos ht, if_pos (hFS.2 hf), if_pos ht, if_pos hf]
        simp only [hgp, interpretNodeHelper, AbstractHotStuffView.nextNodeViewProof,
          AbstractHotStuffView.nextNodeEntryProof,
          AbstractHotStuffRound.nextNodeViewProof,
          AbstractHotStuffRound.InterruptWakeTransitionOk,
          AbstractHotStuffView.InterruptWakeTransitionOk,
          EnumeratedNetwork.transitionEvent, a_node, Option.isNone_map,
          Option.isSome_map, f1]
        cases h1v : n.first.vproof <;> cases n.second.vproof <;> simp [h1v]
      · rw [if_pos ht, if_neg (fun h => hf (hFS.1 h)), if_pos ht, if_neg hf]
        simp only [hgp, interpretNodeHelper, AbstractHotStuffView.nextNodeViewProof,
          AbstractHotStuffView.nextNodeEntryProof,
          AbstractHotStuffRound.nextNodeViewProof,
          AbstractHotStuffRound.InterruptWakeTransitionOk,
          AbstractHotStuffView.InterruptWakeTransitionOk,
          EnumeratedNetwork.transitionEvent, a_node, Option.isNone_map,
          Option.isSome_map, f1]
        cases h1v : n.first.vproof <;> cases n.second.vproof <;> simp [h1v]
    · rw [if_neg ht, if_neg ht]
      simp only [hgp, interpretNodeHelper, AbstractHotStuffView.nextNodeViewProof,
        AbstractHotStuffView.nextNodeEntryProof,
        AbstractHotStuffRound.nextNodeViewProof,
        AbstractHotStuffRound.InterruptWakeTransitionOk,
        AbstractHotStuffView.InterruptWakeTransitionOk,
        EnumeratedNetwork.transitionEvent, a_node, Option.isNone_map,
        Option.isSome_map, f1]
      cases h1v : n.first.vproof <;> cases n.second.vproof <;> simp [h1v]
  | message cr src msg ps =>
    rw [av_nnl_message _ _ _ _ _ id ctx cr src msg ps rfl]
    have hgp : C.second.getPrepareCertificate = ctx.getPrepareCertificate := by
      rw [← hC]; rfl
    have hCi : ∃ op : Option ViewProof, C.second.interrupt () =
        match op with
        | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
        | none => .noop := by
      rw [← hC]
      simp only [HotStuffViewImplementation.context,
        HotStuffViewImplementation.viewChangeContext,
        HotStuffViewImplementation.viewChangeInterrupt,
        HotStuffViewImplementation.isMessage, EnumeratedNetwork.transitionEvent,
        ↓reduceIte]
      split
      · exact ⟨some _, rfl⟩
      · split
        · exact ⟨some _, rfl⟩
        · exact ⟨none, rfl⟩
    have hCfE : C.first.interrupt () =
        match q.second.nowEnterView (HotStuffViewImplementation.routedCheck q
            ctx.checkEarlierCertificate) ctx.checkEntry () with
        | some _ =>
          match ctx.interrupt () with
          | .propose val pay ocert =>
            HotStuffRoundAPI.InterruptR.send (val := val) (proof := pay)
              (ocert := ocert)
          | _ => HotStuffRoundAPI.InterruptR.noop
        | none => HotStuffRoundAPI.InterruptR.noop := by rw [← hC]; rfl
    have hEm : AbstractHotStuffRound.QueryValidHelper
        (applyCodec args.pcall0 args.codec).first args.crypto
        (AbstractProtocol2Sum.codec1 args.codec)
        (AbstractProtocol2Sum.state1 args.st) id
        (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
        q.first := by rw [hb] at hE; exact hE
    have hVm : AbstractHSViewChangeVote.QueryValidHelper
        (applyCodec args.pcall0 args.codec).second
        (AbstractProtocol2Sum.codec2 args.codec)
        (AbstractProtocol2Sum.state2 args.st) id
        (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
        q.second := by rw [hb] at hV; exact hV
    obtain ⟨hNEV, hNEVv, hPSq, hPCSq⟩ := stepped_query_facts args.pcall0
      args.crypto args.codec args.st id _ q n hn h2.1 hEm hVm hok
      (by simp [hret])
    have hRE := roundEntry_eq args.pcall0 args.crypto args.codec args.st id
      msg (EnumeratedNetwork.signMessages args.crypto ps src) q n hNEV
      ctx.unseal_
    have hopE : ((HotStuffViewImplementation.context args.codec
        (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) q
          ctx).second.interrupt ()) =
        match HotStuffViewImplementation.roundEntry q ctx.unseal_ with
        | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
        | none =>
          match q.second.nowEnterView (HotStuffViewImplementation.routedCheck q
              ctx.checkEarlierCertificate) ctx.checkEntry () with
          | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
          | none => .noop := rfl
    have hCf0 : (AbstractProtocol2Sum.codec2 args.codec).dec msg = none →
        C.first.interrupt () = .noop := by
      intro hd2
      rw [hCfE, vote_nowEnterView_none _ _ _ _ _ _ _ hNEVv hd2]
    have hCE : C.second.interrupt () = (HotStuffViewImplementation.context
        args.codec (.message msg (EnumeratedNetwork.signMessages args.crypto ps
          src)) q ctx).second.interrupt () := by rw [← hC]; rfl
    rw [hopE] at hCE
    have hprivA : asp.extra.priv = interpretPrivate args.st := by
      rw [a_extra]; rfl
    cases hd : args.codec.dec msg with
    | none =>
      have hCf := hCf0 (by simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2, SumCodec2.decode2, hd])
      have e1 : AbstractProtocol2Sum.lockstep1 (NN := Nonce) args.codec
          (.local_ id C (.message cr src msg ps)) =
            .local_ id C.first .interrupt := by
        simp [AbstractProtocol2Sum.lockstep1, hd]
      have e2 : AbstractProtocol2Sum.lockstep2 (NN := Nonce) args.codec
          (.local_ id C (.message cr src msg ps)) =
            .local_ id C.second .interrupt := by
        simp [AbstractProtocol2Sum.lockstep2, hd]
      have hR := round_nnl_nonmsg (applyCodec args.pcall0 args.codec).first
        args.crypto (AbstractProtocol2Sum.codec1 args.codec) _ _ id C.first
        .interrupt e1 (by intros; simp) hk hr hc
      simp only [← hr', f1] at hR
      have hVt := vc_nnl_interrupt (applyCodec args.pcall0 args.codec).second
        args.crypto (AbstractProtocol2Sum.codec2 args.codec)
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
              args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec
                (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
                n.second)
        ⟨AbstractProtocol2Sum.lockstep2 args.codec
            (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
          id C.second e2
      simp only [← hv', f2] at hVt
      rw [hvp0, e1] at hR
      have hFVc : r'.vproof = AbstractHotStuffView.nextNodeViewProof
          (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ := by
        rw [hR]
        simp only [AbstractHotStuffRound.nextNodeViewProof, AbstractHotStuffView.nextNodeViewProof, EnumeratedNetwork.transitionEvent, AbstractHotStuffRound.InterruptWakeTransitionOk, AbstractHotStuffView.InterruptWakeTransitionOk, f1, f1s, a_size, a_node, interpretNodeHelper, AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof, interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof, hd, hCf]
        cases h1v : n.first.vproof <;> simp [h1v, AbstractHotStuffView.VoteEntersOnStep, EnumeratedNetwork.transitionEvent, interpretPrivateCall_eproof, interpretEntryProof, hd]
      have hPV' := hPV
      rw [hFVc] at hPV'
      have hd2 : (AbstractProtocol2Sum.codec2 args.codec).dec msg = none := by
        simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
          SumCodec2.decode2, hd]
      have hVE := vote_nowEnterView_none _ _ _ _ _ _ _ hNEVv hd2
      have hRE0 : HotStuffViewImplementation.roundEntry q ctx.unseal_ = none := by
        rw [hRE]
        simp [AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof,
          interpretPrivateCall_pproof, interpretViewProof,
          interpretProposalProof, hd]
      rw [hRE0] at hCE
      simp only [hVE] at hCE
      rw [hCE] at hVt
      simp only at hVt
      have hCR : ¬ AbstractHotStuffView.CommitReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_ := by
        simp [AbstractHotStuffView.CommitReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd]
      have hNV : ¬ AbstractHotStuffView.NewViewReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_
          ctx.checkEntry ctx.checkEarlierCertificate := by
        simp [AbstractHotStuffView.NewViewReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd]
      have hnP1 : ¬ AbstractHotStuffView.PrecommitReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_ := by
        simp [AbstractHotStuffView.PrecommitReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd, interpretPrivateCall_precommit,
          interpretPrecommit]
      have hnP2 : ¬ AbstractHotStuffView.PrepareReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_ := by
        simp [AbstractHotStuffView.PrepareReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd, interpretPrivateCall_prepare,
          interpretPrepare]
      have hES : ¬ (AbstractHotStuffView.NodeEarlySendOk asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ ∧
          (AbstractHotStuffView.nextNodeEntryProof
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true) := by
        rintro ⟨⟨-, -, he⟩, -⟩
        obtain ⟨-, h1s, h2s⟩ := hwearly.1 he
        rw [hVt] at h2s
        rw [Option.isNone_iff_eq_none] at h1s
        rw [h1s] at h2s; cases h2s
      rw [if_neg hCR, if_neg (fun h => hnP1 h.2.1), if_neg (fun h => hnP2 h.2.1)]
      simp only [hNV, decide_false, Bool.or_false, hES]
      unfold avBase
      dsimp only
      rw [a_node, hPV'.symm, hR, hVt]
      simp only [interpretNodeHelper, AbstractHotStuffView.nextNodeViewProof,
        AbstractHotStuffView.nextNodeEntryProof,
        AbstractHotStuffRound.nextNodeViewProof,
        AbstractHotStuffRound.InterruptWakeTransitionOk,
        AbstractHotStuffView.InterruptWakeTransitionOk,
        AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof,
        interpretPrivateCall_pproof, interpretProposalProof,
        interpretPrivateCall_eproof, interpretEntryProof,
        interpretViewProof, hd, hCf,
        EnumeratedNetwork.transitionEvent, a_node, Option.isNone_map,
        Option.isSome_map, f1]
      cases h1v : n.first.vproof <;>
        cases h2v : n.second.vproof <;>
          simp [h1v, h2v, AbstractHotStuffView.VoteEntersOnStep,
            EnumeratedNetwork.transitionEvent, interpretPrivateCall_eproof,
            interpretEntryProof, hd]
    | some u =>
    cases u with
    | first m =>
      have hCf := hCf0 (by simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2, SumCodec2.decode2, hd])
      have e1 : AbstractProtocol2Sum.lockstep1 (NN := Nonce) args.codec
          (.local_ id C (.message cr src msg ps)) =
            .local_ id C.first (.message cr src msg ps) := by
        simp [AbstractProtocol2Sum.lockstep1, hd]
      have e2 : AbstractProtocol2Sum.lockstep2 (NN := Nonce) args.codec
          (.local_ id C (.message cr src msg ps)) =
            .local_ id C.second .interrupt := by
        simp [AbstractProtocol2Sum.lockstep2, hd]
      have hdec1 : ((AbstractProtocol2Sum.codec1 args.codec).dec msg).isSome
          = true := by
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
          SumCodec2.decode1, hd]
      have hRm := round_nnl_msg (applyCodec args.pcall0 args.codec).first
        args.crypto (AbstractProtocol2Sum.codec1 args.codec) _ _ id C.first
        cr src msg ps e1 hk hr hc
      simp only [← hr', f1] at hRm
      have hVt := vc_nnl_interrupt (applyCodec args.pcall0 args.codec).second
        args.crypto (AbstractProtocol2Sum.codec2 args.codec)
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
              args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec
                (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
                n.second)
        ⟨AbstractProtocol2Sum.lockstep2 args.codec
            (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
          id C.second e2
      simp only [← hv', f2] at hVt
      have hd2 : (AbstractProtocol2Sum.codec2 args.codec).dec msg = none := by
        simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
          SumCodec2.decode2, hd]
      have hVE := vote_nowEnterView_none _ _ _ _ _ _ _ hNEVv hd2
      simp only [hVE] at hCE
      generalize hREg : HotStuffViewImplementation.roundEntry q ctx.unseal_ = RE
        at hRE hCE
      rw [hCE] at hVt
      have hv'e : v' = (match (generalizing := false) RE with
          | some p => (if n.second.vproof.isNone = true then
              { n.second with start := n.second.time,
                              vproof := some (p, none, none) }
              else n.second)
          | none => n.second) := by
        cases RE <;> exact hVt
      have hvs' : v'.send = n.second.send := by
        rw [hv'e]; cases RE <;> dsimp only <;> (try split) <;> rfl
      have hNV : ¬ AbstractHotStuffView.NewViewReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_
          ctx.checkEntry ctx.checkEarlierCertificate := by
        simp [AbstractHotStuffView.NewViewReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd, interpretPrivateCall_nvrecv,
          interpretEnterNewView]
      have hES : ¬ (AbstractHotStuffView.NodeEarlySendOk asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ ∧
          (AbstractHotStuffView.nextNodeEntryProof
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true) := by
        rintro ⟨⟨-, -, he⟩, -⟩
        obtain ⟨-, h1s, h2s⟩ := hwearly.1 he
        rw [hvs'] at h2s
        rw [Option.isNone_iff_eq_none] at h1s
        rw [h1s] at h2s; cases h2s
      have hqy : AbstractProtocol2Sum.QueryOk
          ((AbstractHotStuffRound.spec (Private := P1) (Message := M1)
            (Nonce := Nonce)).Qyp args.crypto
            (AbstractProtocol2Sum.codec1 args.codec) args.pcall0.first)
          ((AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
            (Nonce := Nonce)).Qyp args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.pcall0.second)
          args.st id (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) q := by
        rw [← hb]; exact ⟨⟨hE, hLQ⟩, hV⟩
      have hCRi := commit_receive_transition_correspondence args.pcall0
        args.crypto args.codec args.cparams args.st id
        (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ id ctx (.message cr src msg ps))) q ctx.unseal_ h1 h2 hqy
      simp only [e_node] at hCRi
      rw [hasp] at hCRi
      have hcs : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st n.first ctx.unseal_).xz.csend = computeCommitSend args.st.nodes :=
        (commit_send_bridge_invar args.st hNI).2.1
      have hpcs : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st n.first ctx.unseal_).xz.pcsend =
          AbstractHotStuffRound.computePrecommitSend
            (AbstractProtocol2Sum.nodes1 args.st.nodes) := rfl
      have hpss : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st n.first ctx.unseal_).xz.psend =
          AbstractHotStuffRound.computePrepareSend
            (AbstractProtocol2Sum.nodes1 args.st.nodes) := rfl
      rw [hcs, hpcs, hpss, f1s, hu1] at hRm
      have f1e : ∀ (c : Cryptosystem Nonce) u, (proxy1 c
          (applyCodec args.pcall0 args.codec).first args.st n.first u).extra =
            args.st.extra.first := fun _ _ => rfl
      simp only [f1e] at hRm
      have hFV : r'.vproof = AbstractHotStuffView.nextNodeViewProof
          (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ := by
        rw [hvp0, e1]
        simp only [AbstractHotStuffRound.nextNodeViewProof,
          EnumeratedNetwork.transitionEvent,
          AbstractHotStuffRound.nextMessageViewProof]
        simp only [AbstractHotStuffView.nextNodeViewProof,
          AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof,
          interpretPrivateCall_pproof, interpretProposalProof,
          interpretViewProof, hd, a_node, interpretNodeHelper, f1, f1e, hu1,
          hdec1, EnumeratedNetwork.transitionEvent, a_extra, interpretExtra,
          AbstractHotStuffView.InterruptWakeTransitionOk, interpretPrivate,
          AbstractHotStuffView.NotStopped, hs1, AbstractHotStuffView.VoteEntersOnStep,
          interpretPrivateCall_eproof, interpretEntryProof, false_and, and_false,
          ite_false]
        cases h1v : n.first.vproof
        · simp only [Option.isNone_none, Option.isSome_none, true_and,
            ↓reduceIte, Bool.false_eq_true, and_true, h1v]
          generalize (applyCodec args.pcall0 args.codec).first.vproof
            ctx.unseal_ args.st.extra.first.priv id msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = VP
          generalize (applyCodec args.pcall0 args.codec).first.pproof
            ctx.unseal_ args.st.extra.first.priv id msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = PP
          clear * -
          cases VP <;> cases PP <;>
            simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
              Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;>
            split_ifs <;> simp_all
        · simp [h1v]
      have hFeproof : v'.vproof.map (·.1) = AbstractHotStuffView.nextNodeEntryProof
          (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ := by
        rw [hv'e]
        simp only [AbstractHotStuffView.nextNodeEntryProof, a_node, hprivA,
          interpretNodeHelper, EnumeratedNetwork.transitionEvent,
          interpretPrivateCall_eproof, interpretEntryProof, hd,
          Option.isSome_map, Option.isNone_map]
        rw [← hRE]
        cases RE <;> cases h2v : n.second.vproof <;> simp [h2v]
      have hF1 : (interpretNodeHelper ⟨r', v'⟩).start =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).start := by
        simp only [avBase, interpretNodeHelper]
        rw [← hFeproof, a_node, hv'e]
        simp only [interpretNodeHelper]
        cases RE <;> cases h2v : n.second.vproof <;> simp [h2v]
      have hF2 : (interpretNodeHelper ⟨r', v'⟩).time =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).time := by
        simp only [avBase, interpretNodeHelper, a_node]
        rw [hv'e]; cases RE <;> dsimp only <;> (try split) <;> rfl
      have hF3 : (interpretNodeHelper ⟨r', v'⟩).eproof =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).eproof := by
        simp only [avBase, interpretNodeHelper]; exact hFeproof
      have hF4 : (interpretNodeHelper ⟨r', v'⟩).vproof =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).vproof := by
        simp only [avBase, interpretNodeHelper]; exact hFV
      have hF5 : (interpretNodeHelper ⟨r', v'⟩).pvote =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).pvote := by
        simp only [avBase]; rw [← hFV]; exact hPV
      have hF11 : (interpretNodeHelper ⟨r', v'⟩).vcsent =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).vcsent := by
        simp only [avBase, interpretNodeHelper, a_node, hvs']
      have hF12 : (interpretNodeHelper ⟨r', v'⟩).payload =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).payload := by
        simp only [avBase, interpretNodeHelper, a_node, hvs']
      have hF13 : (interpretNodeHelper ⟨r', v'⟩).nvrecv =
          (avBase (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).nvrecv := by
        simp only [avBase, interpretNodeHelper, a_node]
        rw [hv'e]; cases RE <;> dsimp only <;> (try split) <;> rfl
      simp only [EnumeratedNetwork.transitionEvent] at hCRi hNV ⊢
      have hsendI : ∀ c, computeCommitSend args.st.nodes = some c →
          args.st.extra.first.send.isSome = true ∧
          c = args.st.extra.first.send.get!.1 := by
        intro c hc'
        obtain ⟨h1s, h2s⟩ := computeCommitSend_send args.st hico.1
          (by rw [hc']; rfl)
        rw [hc'] at h2s
        exact ⟨h1s, Option.some.inj h2s⟩
      have hcv0' : n.first.pccert = none → n.first.cvote = none := by
        intro hp; have := hcf hret; rw [this, hp]; simp
      have hpcv0' : n.first.pcert = none → n.first.pcvote = none := by
        intro hp; have := hpcf hret; rw [this, hp]; simp
      by_cases hCR : AbstractHotStuffView.CommitReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
          ctx.unseal_
      · rw [if_pos hCR]
        have hCRr := hCRi.1 hCR
        rw [if_pos hCRr] at hRm
        simp only [interpretPrivateCall_commit, interpretCommit, hd,
          a_extra, interpretExtra, interpretPrivate]
        obtain ⟨-, hcs1, hph1, hph2, -, -⟩ := hCRr
        generalize (applyCodec args.pcall0 args.codec).first.phase
          (HotStuffRoundAPI.checkViewProof ctx.unseal_) args.st.extra.first.priv
          id msg (EnumeratedNetwork.signMessages args.crypto ps src) = ph
            at hRm hph1 hph2 ⊢
        cases ph with
        | noop => exact hph1.elim
        | commit cert val =>
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcs1
        obtain ⟨hsS, hcv⟩ := hsendI c hc
        rw [hc] at hph2
        simp only [Option.get!_some] at hph2
        subst hph2
        simp only [hc, hsS, ↓reduceIte, Option.isSome_some, Option.get!_some,
          ne_eq, not_true_eq_false, and_false] at hRm ⊢
        apply av_node_ext
        · exact hF1
        · exact hF2
        · exact hF3
        · exact hF4
        · exact hF5
        all_goals try (exact hF11)
        all_goals try (exact hF12)
        all_goals try (exact hF13)
        all_goals (rw [hRm]; simp [interpretNodeHelper, avBase, a_node])
      · rw [if_neg hCR]
        have hCRr' : ¬ AbstractHotStuffRound.CommitReceiveTransitionOk
            (AbstractProtocol2Sum.codec1 args.codec) ctx.unseal_
            (applyCodec args.pcall0 args.codec).first
            (computeCommitSend args.st.nodes) args.st.nodes.length
            args.st.extra.first.priv n.first id
            (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) :=
          fun h => hCR (hCRi.2 h)
        rw [if_neg hCRr'] at hRm
        have hPCi := precommit_receive_iff args.pcall0 args.codec args.st hNI n id
          msg (EnumeratedNetwork.signMessages args.crypto ps src) ctx.unseal_
        have hPPi := prepare_receive_iff args.pcall0 args.codec args.st hNI n id
          msg (EnumeratedNetwork.signMessages args.crypto ps src) ctx.unseal_
        rw [hasp] at hPCi hPPi
        by_cases hA1 : AbstractHotStuffRound.PhaseReceiveOk
            (AbstractProtocol2Sum.codec1 args.codec)
            (applyCodec args.pcall0 args.codec).first.pcphase ctx.unseal_
            (AbstractHotStuffRound.computePrecommitSend
              (AbstractProtocol2Sum.nodes1 args.st.nodes))
            args.st.extra.first.priv n.first.pccert.isSome id
            (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) ∧
            args.st.extra.first.send.isSome = true ∧ r'.vproof.isSome = true
        · rw [if_pos hA1] at hRm
          have hvS : (AbstractHotStuffView.nextNodeViewProof
              (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
              ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true := by
            rw [← hFV]; exact hA1.2.2
          rw [if_pos ⟨hvS, hPCi.2 ⟨hA1.1, hA1.2.1⟩, hNV⟩]
          obtain ⟨-, hPCSe⟩ := hPCSq ctx.unseal_ hA1.1
          have hpn : n.first.pccert = none := by
            have := hA1.1
            simp only [AbstractHotStuffRound.PhaseReceiveOk] at this
            simpa using this.2.2.1
          simp only [AbstractHotStuffRound.PhaseReceiveOk] at hA1
          generalize hph : (applyCodec args.pcall0 args.codec).first.pcphase
            (HotStuffRoundAPI.checkViewProof ctx.unseal_)
            args.st.extra.first.priv id msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = ph at hA1 hRm
          cases ph with
          | noop => simp [AbstractHotStuffRound.PhaseReceiveOk] at hA1
          | commit cert val =>
          have hval : val = args.st.extra.first.send.get!.1 := by
            have := hA1.1
            simp only [AbstractHotStuffRound.PhaseReceiveOk, hPCSe,
              Option.get!_some] at this
            exact this.2.2.2
          subst hval
          have hrcv : (interpretPrivateCall args.pcall0 args.codec).precommit
              (HotStuffRoundAPI.checkViewProof ctx.unseal_) asp.extra.priv id msg
              (EnumeratedNetwork.signMessages args.crypto ps src) =
              some (cert, args.st.extra.first.send.get!.1) := by
            rw [hprivA]
            simp only [interpretPrivateCall_precommit, interpretPrecommit,
              interpretPrivate, hd, hph, hPCSe, ↓reduceIte]
          rw [hrcv]
          simp only [AbstractHotStuffRound.phaseCert, hph] at hRm
          simp only [AbstractHotStuffView.setCertificateView, Option.get!_some,
            a_node, a_extra, interpretExtra, interpretNodeHelper, hpn,
            Option.map_none, Option.isSome_some, ↓reduceIte,
            Option.isNone_none, hA1.2.1, true_and]
          by_cases hck : (applyCodec args.pcall0 args.codec).first.pccertx
              args.st.extra.first.priv
              { cert with view := args.st.extra.first.params.view } =
              some args.st.extra.first.send.get!.1
          · simp only [hck, ↓reduceIte] at hRm
            have h0 : (interpretPrivateCall args.pcall0 args.codec).pccertx
                (interpretPrivate args.st)
                { cert with view := args.st.extra.first.params.view } =
                some args.st.extra.first.send.get!.1 := hck
            have hcond := And.intro (show (interpretPrivateCall args.pcall0
                args.codec).pccertx (if AbstractHotStuffView.NextCheckCertificateValid
                  (interpretPrivateCall args.pcall0 args.codec)
                  (interpretPrivate args.st) W.priv then W.priv
                  else interpretPrivate args.st)
                { cert with view := args.st.extra.first.params.view } =
                some args.st.extra.first.send.get!.1 by
              split
              · next hm => rw [← hm.2.1 _ (by rw [h0]; rfl)]; exact h0
              · exact h0) h0
            rw [if_pos hcond]
            have hcv0 := hcv0' hpn
            apply av_node_ext
            · exact hF1
            · exact hF2
            · exact hF3
            · exact hF4
            · exact hF5
            · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
            · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
            · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
            · rw [hRm]
              simp [interpretNodeHelper, avBase, a_node, hcv0, hs1,
                AbstractHotStuffView.NotStopped]
              cases n.second.send <;> cases ctx.left () <;> simp
            · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
            · exact hF11
            · exact hF12
            · exact hF13
          · simp only [hck, ↓reduceIte] at hRm
            have hnc : ¬ ((interpretPrivateCall args.pcall0 args.codec).pccertx
                (interpretPrivate args.st)
                { cert with view := args.st.extra.first.params.view } =
                some args.st.extra.first.send.get!.1) := hck
            simp only [hnc, and_false, false_and, ↓reduceIte]
            apply av_node_ext
            · exact hF1
            · exact hF2
            · exact hF3
            · exact hF4
            · exact hF5
            all_goals try (exact hF11)
            all_goals try (exact hF12)
            all_goals try (exact hF13)
            all_goals (rw [hRm]; simp [interpretNodeHelper, avBase, a_node, hpn])
        · rw [if_neg hA1] at hRm
          have hnot1 : ¬ ((AbstractHotStuffView.nextNodeViewProof
              (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
              ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true ∧
              AbstractHotStuffView.PrecommitReceiveTransitionOk args.codec
                (interpretPrivateCall args.pcall0 args.codec) asp id
                (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                ctx.unseal_ ∧
              ¬ AbstractHotStuffView.NewViewReceiveTransitionOk args.codec
                (interpretPrivateCall args.pcall0 args.codec) asp id
                (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                ctx.unseal_ ctx.checkEntry ctx.checkEarlierCertificate) := by
            rintro ⟨h1', h2', -⟩
            obtain ⟨a1, a2⟩ := hPCi.1 h2'
            exact hA1 ⟨a1, a2, by rw [hFV]; exact h1'⟩
          rw [if_neg hnot1]
          by_cases hA2 : AbstractHotStuffRound.PhaseReceiveOk
              (AbstractProtocol2Sum.codec1 args.codec)
              (applyCodec args.pcall0 args.codec).first.pphase ctx.unseal_
              (AbstractHotStuffRound.computePrepareSend
                (AbstractProtocol2Sum.nodes1 args.st.nodes))
              args.st.extra.first.priv n.first.pcert.isSome id
              (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) ∧
              args.st.extra.first.send.isSome = true ∧ r'.vproof.isSome = true
          · rw [if_pos hA2] at hRm
            have hvS : (AbstractHotStuffView.nextNodeViewProof
                (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
                ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true := by
              rw [← hFV]; exact hA2.2.2
            rw [if_pos ⟨hvS, hPPi.2 ⟨hA2.1, hA2.2.1⟩, hNV⟩]
            obtain ⟨-, hPSe⟩ := hPSq ctx.unseal_ hA2.1
            have hpn2 : n.first.pcert = none := by
              have := hA2.1
              simp only [AbstractHotStuffRound.PhaseReceiveOk] at this
              simpa using this.2.2.1
            simp only [AbstractHotStuffRound.PhaseReceiveOk] at hA2
            generalize hph : (applyCodec args.pcall0 args.codec).first.pphase
              (HotStuffRoundAPI.checkViewProof ctx.unseal_)
              args.st.extra.first.priv id msg
              (EnumeratedNetwork.signMessages args.crypto ps src) = ph at hA2 hRm
            cases ph with
            | noop => simp [AbstractHotStuffRound.PhaseReceiveOk] at hA2
            | commit cert val =>
            have hval : val = args.st.extra.first.send.get!.1 := by
              have := hA2.1
              simp only [AbstractHotStuffRound.PhaseReceiveOk, hPSe,
                Option.get!_some] at this
              exact this.2.2.2
            subst hval
            have hrcv : (interpretPrivateCall args.pcall0 args.codec).prepare
                (HotStuffRoundAPI.checkViewProof ctx.unseal_) asp.extra.priv id
                msg (EnumeratedNetwork.signMessages args.crypto ps src) =
                some (cert, args.st.extra.first.send.get!.1) := by
              rw [hprivA]
              simp only [interpretPrivateCall_prepare, interpretPrepare,
                interpretPrivate, hd, hph, hPSe, ↓reduceIte]
            rw [hrcv]
            simp only [AbstractHotStuffRound.phaseCert, hph] at hRm
            simp only [AbstractHotStuffView.setCertificateView, Option.get!_some,
              a_node, a_extra, interpretExtra, interpretNodeHelper, hpn2,
              Option.map_none, Option.isSome_some, ↓reduceIte,
              Option.isNone_none, hA2.2.1, true_and]
            by_cases hck : (applyCodec args.pcall0 args.codec).first.certx
                args.st.extra.first.priv
                { cert with view := args.st.extra.first.params.view } =
                some args.st.extra.first.send.get!.1
            · simp only [hck, ↓reduceIte] at hRm
              have h0 : (interpretPrivateCall args.pcall0 args.codec).pcertx
                  (interpretPrivate args.st)
                  { cert with view := args.st.extra.first.params.view } =
                  some args.st.extra.first.send.get!.1 := hck
              have hcond := And.intro (show (interpretPrivateCall args.pcall0
                  args.codec).pcertx (if AbstractHotStuffView.NextCheckCertificateValid
                    (interpretPrivateCall args.pcall0 args.codec)
                    (interpretPrivate args.st) W.priv then W.priv
                    else interpretPrivate args.st)
                  { cert with view := args.st.extra.first.params.view } =
                  some args.st.extra.first.send.get!.1 by
                split
                · next hm => rw [← hm.1 _ (by rw [h0]; rfl)]; exact h0
                · exact h0) h0
              rw [if_pos hcond]
              have hpcv0 := hpcv0' hpn2
              apply av_node_ext
              · exact hF1
              · exact hF2
              · exact hF3
              · exact hF4
              · exact hF5
              · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
              · rw [hRm]
                simp [interpretNodeHelper, avBase, a_node, hpcv0, hs1,
                  AbstractHotStuffView.NotStopped]
                cases n.second.send <;> cases ctx.left () <;> simp
              · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
              · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
              · rw [hRm]; simp [interpretNodeHelper, avBase, a_node]
              · exact hF11
              · exact hF12
              · exact hF13
            · simp only [hck, ↓reduceIte] at hRm
              have hnc : ¬ ((interpretPrivateCall args.pcall0 args.codec).pcertx
                  (interpretPrivate args.st)
                  { cert with view := args.st.extra.first.params.view } =
                  some args.st.extra.first.send.get!.1) := hck
              simp only [hnc, and_false, false_and, ↓reduceIte]
              apply av_node_ext
              · exact hF1
              · exact hF2
              · exact hF3
              · exact hF4
              · exact hF5
              all_goals try (exact hF11)
              all_goals try (exact hF12)
              all_goals try (exact hF13)
              all_goals (rw [hRm]; simp [interpretNodeHelper, avBase, a_node, hpn2])
          · rw [if_neg hA2] at hRm
            have hnot2 : ¬ ((AbstractHotStuffView.nextNodeViewProof
                (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
                ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true ∧
                AbstractHotStuffView.PrepareReceiveTransitionOk args.codec
                  (interpretPrivateCall args.pcall0 args.codec) asp id
                  (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                  ctx.unseal_ ∧
                ¬ AbstractHotStuffView.NewViewReceiveTransitionOk args.codec
                  (interpretPrivateCall args.pcall0 args.codec) asp id
                  (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                  ctx.unseal_ ctx.checkEntry ctx.checkEarlierCertificate) := by
              rintro ⟨h1', h2', -⟩
              obtain ⟨a1, a2⟩ := hPPi.1 h2'
              exact hA2 ⟨a1, a2, by rw [hFV]; exact h1'⟩
            rw [if_neg hnot2]
            simp only [hNV, decide_false, Bool.or_false, hES]
            apply av_node_ext
            · exact hF1
            · exact hF2
            · exact hF3
            · exact hF4
            · exact hF5
            all_goals try (exact hF11)
            all_goals try (exact hF12)
            all_goals try (exact hF13)
            all_goals (rw [hRm]; simp [interpretNodeHelper, avBase, a_node])
    | second m =>
      have e1 : AbstractProtocol2Sum.lockstep1 (NN := Nonce) args.codec
          (.local_ id C (.message cr src msg ps)) =
            .local_ id C.first .interrupt := by
        simp [AbstractProtocol2Sum.lockstep1, hd]
      have e2 : AbstractProtocol2Sum.lockstep2 (NN := Nonce) args.codec
          (.local_ id C (.message cr src msg ps)) =
            .local_ id C.second (.message cr src msg ps) := by
        simp [AbstractProtocol2Sum.lockstep2, hd]
      have hR := round_nnl_nonmsg (applyCodec args.pcall0 args.codec).first
        args.crypto (AbstractProtocol2Sum.codec1 args.codec) _ _ id C.first
        .interrupt e1 (by intros; simp) hk hr hc
      simp only [← hr', f1] at hR
      rw [hvp0, e1] at hR
      have hpcc : r'.pccert = n.first.pccert := by rw [hR]
      have hpc : r'.pcert = n.first.pcert := by rw [hR]
      have hCR : ¬ AbstractHotStuffView.CommitReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_ := by
        simp [AbstractHotStuffView.CommitReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd, interpretPrivateCall_commit,
          interpretCommit]
      have hnP1 : ¬ AbstractHotStuffView.PrecommitReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_ := by
        simp [AbstractHotStuffView.PrecommitReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd, interpretPrivateCall_precommit,
          interpretPrecommit]
      have hnP2 : ¬ AbstractHotStuffView.PrepareReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.unseal_ := by
        simp [AbstractHotStuffView.PrepareReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, hd, interpretPrivateCall_prepare,
          interpretPrepare]
      obtain ⟨hVtime, hVvp, hVstart, hVsend1, hVsend2, hVrecv, hVep⟩ :=
        vc_nnl_message_facts (applyCodec args.pcall0 args.codec).second
        args.crypto (AbstractProtocol2Sum.codec2 args.codec)
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
              args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec
                (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
                n.second)
        ⟨AbstractProtocol2Sum.lockstep2 args.codec
            (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
        id C.second cr src msg ps e2 hCi
        (by rw [f2]; exact fun h => (hbare h).2)
      simp only [← hv', f2] at hVtime hVvp hVstart hVsend1 hVsend2 hVrecv hVep
      have hesent : asp.xz.esent = (proxy2 args.crypto
          (applyCodec args.pcall0 args.codec).second args.st
          ⟨AbstractProtocol2Sum.lockstep2 args.codec
            (.local_ id C (.message cr src msg ps)), args.tr.abs.second⟩
          n.second).xz.esent := by
        rw [← hasp]
        simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
          proxy2, summarize2, AbstractHotStuffView.ExistsSent,
          ExistsViewChangeSent, ProofBuilder.semiInterpretStateExtra,
          nodesSent_semi_interpret]
        exact decide_eq_decide.mpr Iff.rfl
      rw [if_neg hCR, if_neg (fun h => hnP1 h.2.1),
        if_neg (fun h => hnP2 h.2.1)]
      have hcv2' : C.second.checkViewProof = ctx.checkEntry := by
        rw [← hC]; rfl
      have hEP' : AbstractHotStuffView.nextNodeEntryProof
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ =
          v'.vproof.map (·.1) := by
        simp only [AbstractHotStuffView.nextNodeEntryProof, a_node, hprivA,
          interpretNodeHelper, EnumeratedNetwork.transitionEvent,
          AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof,
          interpretPrivateCall_pproof, interpretViewProof,
          interpretProposalProof, interpretPrivateCall_eproof,
          interpretEntryProof, hd, Option.isSome_map, Option.isNone_map]
        cases h2v : n.second.vproof with
        | some x => simp [hVvp (by rw [h2v]; rfl), h2v]
        | none =>
          rw [hVep (by rw [h2v]; rfl), hcv2']
          have hdec2 : ((AbstractProtocol2Sum.codec2 args.codec).dec
              msg).isSome = true := by
            simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
              SumCodec2.decode2, hd]
          simp only [proxy2, e2, EnumeratedNetwork.transitionEvent, hdec2,
            interpretPrivate, Option.isNone_none, Option.bind_none, ite_self,
            if_true, true_and, and_true]
          rcases hvt : (applyCodec args.pcall0 args.codec).second.vote msg
              (EnumeratedNetwork.signMessages args.crypto ps src) with _ | vt
          · simp only [AbstractHSViewChangeVote.AcceptEntry, hvt, h2v, hdec2,
              Option.isNone_none, true_and, and_true]
            rcases hen : (applyCodec args.pcall0 args.codec).second.entry msg
                with _ | p
            · simp
            · simp [Runtime.Future.force]
          · simp only [AbstractHSViewChangeVote.AcceptEntry, hvt,
              Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte]
            by_cases hsrc : vt.src < args.st.nodes.length
            · have hsn : (if vt.src < args.st.nodes.length ∧
                    args.st.nodes[vt.src]!.isSome = true then
                  some args.st.nodes[vt.src]!.get!.second else none) =
                  (if args.st.nodes[vt.src]!.isSome = true then
                  some args.st.nodes[vt.src]!.get!.second else none) := by
                simp [hsrc]
              simp only [Option.isSome_some, Option.get!_some, hsrc, h2.1, h2.2,
                true_and, interpretPrivate, e_node, ↓reduceIte, hsn]
              simp only [messageEnterOk_true_iff _ n.second _ vt ctx.checkEntry,
                h2v, Option.isNone_none, forall_const]
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                Option.map_none]
              generalize hG : AbstractHSViewChangeVote.MessageEnterOk _ _ _ vt
                (fun _ => Runtime.Future.const true) = G
              by_cases hme : G
              · have hme' := hme
                rw [← hG] at hme'
                by_cases hce : ctx.checkEntry vt.proof () = true
                · simp [hme, hce]; simpa using hme'
                · simp [hme, hce]
              · simp only [hme, ↓reduceIte]
                simp
                intro hx
                exact absurd (by rw [← hG]; simpa using hx) hme
            · simp [hsrc]
      have hQV : (q.second.nowEnterView (HotStuffViewImplementation.routedCheck q
            ctx.checkEarlierCertificate) ctx.checkEntry ()).isSome = true ↔
          (n.second.vproof.isNone = true ∧ (v'.vproof.map (·.1)).isSome = true) := by
        rw [(hNEVv (HotStuffViewImplementation.routedCheck q
          ctx.checkEarlierCertificate) ctx.checkEntry).1]
        cases h2v : n.second.vproof with
        | some x => simp [AbstractHSViewChangeVote.proxy, h2v]
        | none =>
          rw [hVep (by rw [h2v]; rfl), hcv2', ite_vote_entry_isSome,
            proxy2_eq_proxy]
          simp only [AbstractHSViewChangeVote.AcceptVote, e2,
            EnumeratedNetwork.transitionEvent]
          have hnn : (AbstractHSViewChangeVote.proxy
              (applyCodec args.pcall0 args.codec).second
              (AbstractProtocol2Sum.state2 args.st)
              (Event.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
              n.second).node.vproof.isNone = true := by
            show n.second.vproof.isNone = true
            rw [h2v]; rfl
          constructor
          · rintro ⟨-, h | h⟩
            · exact ⟨rfl, Or.inl (acceptVote_iff_guard.mp h)⟩
            · exact ⟨rfl, Or.inr h⟩
          · rintro ⟨-, h | h⟩
            · exact ⟨hnn, Or.inl (acceptVote_iff_guard.mpr h)⟩
            · exact ⟨hnn, Or.inr h⟩
      have hVE : AbstractHotStuffView.VoteEntersOnStep
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩ ↔
          (asp.node.eproof.isNone = true ∧ (AbstractHotStuffView.nextNodeEntryProof
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true) := by
        simp only [AbstractHotStuffView.VoteEntersOnStep,
          AbstractHotStuffView.nextNodeEntryProof, EnumeratedNetwork.transitionEvent,
          AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof,
          interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof,
          hd, Option.bind_none, ite_self]
        cases he : asp.node.eproof with
        | some x => simp
        | none =>
          simp only [Option.isNone_none, true_and, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
          cases hpe : (interpretPrivateCall args.pcall0 args.codec).eproof
              asp.extra.priv id msg (EnumeratedNetwork.signMessages args.crypto ps src)
            <;> simp [hpe]
      have hQVE : (q.second.nowEnterView (HotStuffViewImplementation.routedCheck q
            ctx.checkEarlierCertificate) ctx.checkEntry ()).isSome = true ↔ AbstractHotStuffView.VoteEntersOnStep
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩ := by
        rw [hQV, hVE, hEP']
        simp [a_node, interpretNodeHelper, Option.isNone_map]
      have hFVc : r'.vproof = AbstractHotStuffView.nextNodeViewProof
          (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩ := by
        rw [hR]
        by_cases hQ : (q.second.nowEnterView (HotStuffViewImplementation.routedCheck q
            ctx.checkEarlierCertificate) ctx.checkEntry ()).isSome = true
        · have hVE1 := hQVE.mp hQ
          obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp hQ
          have hCf := hCfE
          rw [hp0] at hCf
          simp only [AbstractHotStuffRound.nextNodeViewProof, AbstractHotStuffView.nextNodeViewProof, EnumeratedNetwork.transitionEvent, AbstractHotStuffRound.InterruptWakeTransitionOk, AbstractHotStuffView.InterruptWakeTransitionOk, f1, f1s, a_size, a_node, interpretNodeHelper, AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof, interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof, hd, hCf]
          cases hi : ctx.interrupt () <;> cases h1v : n.first.vproof <;>
            simp [h1v, hi, hVE1]
        · have hVE0 := fun h => hQ (hQVE.mpr h)
          have hCf : C.first.interrupt () = .noop := by
            rw [hCfE]
            rw [Option.not_isSome_iff_eq_none.mp hQ]
          simp only [AbstractHotStuffRound.nextNodeViewProof, AbstractHotStuffView.nextNodeViewProof, EnumeratedNetwork.transitionEvent, AbstractHotStuffRound.InterruptWakeTransitionOk, AbstractHotStuffView.InterruptWakeTransitionOk, f1, f1s, a_size, a_node, interpretNodeHelper, AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof, interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof, hd, hCf]
          cases h1v : n.first.vproof <;> simp [h1v] <;>
            (intro _ hv; exact absurd hv hVE0)
      have hPV' := hPV
      rw [hFVc] at hPV'
      have hEarly : (AbstractHotStuffView.NodeEarlySendOk asp
          ⟨.local_ id ctx (.message cr src msg ps), W⟩ ∧
          (AbstractHotStuffView.nextNodeEntryProof
            (interpretPrivateCall args.pcall0 args.codec) args.crypto asp
            ⟨.local_ id ctx (.message cr src msg ps), W⟩).isSome = true) ↔
          (n.second.send.isNone = true ∧ v'.send.isSome = true) := by
        simp only [AbstractHotStuffView.NodeEarlySendOk]
        constructor
        · rintro ⟨⟨-, -, he⟩, -⟩; exact (hwearly.1 he).2
        · intro hnew
          obtain ⟨-, hes, hvs⟩ := hVsend1 hnew
          refine ⟨⟨?_, ?_, hwearly.2 ⟨⟨cr, src, msg, ps, rfl⟩, hnew⟩⟩, ?_⟩
          · rw [a_node]; simp only [interpretNodeHelper]
            cases hx : n.second.send
            · simp
            · rw [hx] at hnew; simp at hnew
          · rw [hesent]; exact hes
          · rw [hEP']; simpa using hvs
      apply av_node_ext
      · simp only [avBase, a_node, interpretNodeHelper, hEP', hVstart,
          Option.isNone_map, Option.isSome_map]
      · simp only [avBase, a_node, interpretNodeHelper, hVtime]
      · simp only [avBase, interpretNodeHelper, hEP']
      · simp only [interpretNodeHelper, avBase]; exact hFVc
      · simp only [avBase]; exact hPV'
      all_goals try (rw [hR]; simp [interpretNodeHelper, avBase, a_node]; done)
      · simp only [a_node, interpretNodeHelper]
        by_cases hnew : n.second.send.isNone = true ∧ v'.send.isSome = true
        · rw [decide_eq_true (hEarly.2 hnew)]; simp [hnew.2]
        · rw [decide_eq_false (mt hEarly.1 hnew), hVsend2 hnew]; simp
      · simp only [a_node, interpretNodeHelper]
        by_cases hnew : n.second.send.isNone = true ∧ v'.send.isSome = true
        · rw [decide_eq_true (hEarly.2 hnew), (hVsend1 hnew).1, hgp]; simp
        · rw [decide_eq_false (mt hEarly.1 hnew), hVsend2 hnew]; simp
      ·
        have hcheq := viewChange_check_equivalences args h3 (by rw [hq]; rfl)
        rw [hb, hq] at hcheq
        simp only at hcheq
        obtain ⟨hvnc, -, -, htr2⟩ := hcheq
        have ht2' := ht2
        rw [hq] at ht2'
        rw [ht2'] at htr2
        simp only [e2] at htr2
        obtain ⟨hc2, -, -⟩ := htr2
        have hmsent : asp.xz.msent =
            decide (MajorityViewChangeSent args.st.nodes) := by
          rw [← hasp]
          simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            AbstractHotStuffView.MajoritySent, MajorityViewChangeSent,
            ProofBuilder.semiInterpretStateExtra, nodesSent_semi_interpret,
            seqHonest_semiInterpretNodes]
          exact decide_eq_decide.mpr Iff.rfl
        have hcv2 : C.second.checkViewProof = ctx.checkEntry := by
          rw [← hC]; rfl
        simp only [a_node, interpretNodeHelper, hVrecv]
        congr 1
        apply decide_eq_decide.mpr
        rw [messageReceiveOk_congr _ _ _ _ _ _ _ _ _ _ _ _ (fun p => (hc2 p).symm)
          hvnc]
        simp only [proxy2, summarize2, e2, EnumeratedNetwork.transitionEvent,
          hcv2, AbstractHotStuffView.NewViewReceiveTransitionOk, hd,
          interpretPrivateCall_nvrecv, interpretEnterNewView, a_node,
          interpretNodeHelper, hmsent, AbstractHotStuffView.CheckEntryProof,
          interpretPrivateCall_eproof, interpretEntryProof, a_extra,
          interpretExtra, interpretPrivate, h2.1, h2.2]
        simp only [EnumeratedNetwork.transitionEvent] at hCR
        simp only [hCR, not_false_eq_true, and_true, Option.isSome_some,
          true_and]
        generalize checkPrepareCertificate args.st.extra.second.params.view
          args.st.extra.first.priv (roundAnyCertx (applyCodec args.pcall0
          args.codec).first) ctx.checkEarlierCertificate = CC
        rw [e_node]
        simp only [AbstractHSViewChangeVote.MessageReceiveOk,
          AbstractHSViewChangeVote.MessageOk,
          AbstractHSViewChangeVote.MessageEnterOk]
        rcases Option.eq_none_or_eq_some ((applyCodec args.pcall0
          args.codec).second.vote msg
          (EnumeratedNetwork.signMessages args.crypto ps src)) with hvt | ⟨vt, hvt⟩
        · simp [hvt]
        · simp only [hvt, Option.isSome_some, Option.get!_some, true_and,
            Option.map_some, ↓reduceIte]
          by_cases hsrc : vt.src < args.st.nodes.length
          · have hdec2s : ((AbstractProtocol2Sum.codec2 args.codec).dec
                msg).isSome = true := by
              simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
                SumCodec2.decode2, hd]
            cases hns : args.st.nodes[vt.src]! with
            | none =>
              simp [hsrc, hns, hdec2s]
              clear * -
              split_ifs <;>
                (try simp only [Option.isSome_none, Option.isSome_some,
                  Option.get!_some, Bool.false_eq_true, false_and, and_false,
                  iff_false, true_and] at *) <;> tauto
            | some ns =>
              simp [hsrc, hns, hdec2s]
              clear * -
              split_ifs <;>
                (try simp only [Option.isSome_none, Option.isSome_some,
                  Option.get!_some, Bool.false_eq_true, false_and, and_false,
                  iff_false, true_and] at *) <;> tauto
          · simp [hsrc]

theorem reachable_node_next_local_new_view_receive {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args

    (interpretNode args.codec st' id st'.nodes[id]!.get!).nvrecv =
      (AbstractHotStuffView.nextNode ((interpretPrivateCall args.pcall0)
          args.codec)
        args.crypto args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).nvrecv := by
  intro ast atr st'
  rw [reachable_node_next_local args id h1 h2 h3 h4 hctx]

theorem reachable_node_next_local_viewChange_sent {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let lhs := interpretNode args.codec st' id st'.nodes[id]!.get!
    let rhs :=
      AbstractHotStuffView.nextNode ((interpretPrivateCall args.pcall0)
          args.codec)
        args.crypto args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)
    lhs.vcsent = rhs.vcsent ∧ lhs.payload = rhs.payload := by
  intro ast atr st' lhs rhs
  have h := reachable_node_next_local args id h1 h2 h3 h4 hctx
  simp only at h
  simp only [lhs, rhs, st', ast, atr]
  rw [h]
  exact ⟨rfl, rfl⟩

theorem reachable_node_next_local_prepare_certificate
    {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args
    let lhs := interpretNode args.codec st' id st'.nodes[id]!.get!
    let rhs :=
      AbstractHotStuffView.nextNode ((interpretPrivateCall args.pcall0)
          args.codec)
      args.crypto args.codec ast
      atr id (interpretNode args.codec args.st id args.st.nodes[id]!.get!)
    lhs.pcert = rhs.pcert ∧
    lhs.pcommit = rhs.pcommit := by
  intro ast atr st' lhs rhs
  have h := reachable_node_next_local args id h1 h2 h3 h4 hctx
  simp only at h
  simp only [lhs, rhs, st', ast, atr]
  rw [h]
  exact ⟨rfl, rfl⟩

theorem invar_next_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    next args =
      { args.st with extra := nextExtra args (nextNodes args), nodes :=
                      nextNodes args } := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb
  subst hb
  simp [next]

theorem invar_next_transfer {P1 P2 Message Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st st' : State P1 P2)
    (hn : st'.nodes = st.nodes)
    (hs : st'.extra.first.send = st.extra.first.send)
    (hp1 : st'.extra.first.params = st.extra.first.params)
    (hp2 : st'.extra.second.params = st.extra.second.params)
    (hd : st'.extra.second.deadline = st.extra.second.deadline)
    (ht : st.time ≤ st'.time) (hdl : st'.delay = st.delay)
    (hed : st'.extra.first.deadline = st.extra.first.deadline)
    (htk : st'.time = st.time ∨ (st'.time = st.time + 1 ∧ TickOk st))
    (hl1 : st'.extra.first.ctxok = true) (hl2 : st'.extra.first.broken = false)
    (h : Invar crypto codec st) : Invar crypto codec st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, hEEI⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hl1, hl2⟩,
    by simp only [EngagedEnteredInv, hn] at hEEI ⊢; exact hEEI⟩
  · rw [hs, hp1, hn]; exact h1
  · rw [hp1, hp2]; exact h2
  · rw [hd, hdl]; intro hx; have := h3 hx; unfold Time at *; omega
  · rw [hd, hn]; exact h4
  · intro i hi
    rw [hn] at hi
    have := h5 i hi
    simp only [hn, hs] at this ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := this
    unfold Time at *
    exact ⟨by omega, a2, a3, a4, a5, a6, a7, a8⟩
  · rw [hn]; exact h6
  · obtain ⟨hnodes, hd1, hd2⟩ := h7
    refine ⟨?_, ?_, ?_⟩
    · intro id hid
      rw [hn] at hid ⊢
      have := hnodes id hid
      simp only [InterpretContextOkNodeAt, hs] at this ⊢
      exact this
    · rw [hs, hed]; exact hd1
    · rw [hed]
      intro hd
      have := hd2 hd
      rcases htk with ht | ⟨ht, htick⟩
      · rw [ht]; exact this
      · rw [ht]
        have := htick.1 hd
        unfold Time at *
        omega

theorem invar_next_global {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g)
    (h1 : Invar args.crypto args.codec args.st) :
    Invar args.crypto args.codec (next args) := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb
  subst hb
  cases g <;> simp only [next] <;> split_ifs
  all_goals first
    | exact h1
    | exact invar_next_transfer crypto codec st _ rfl rfl rfl rfl rfl (by simp)
        rfl rfl (Or.inl rfl) (by rw [h1.2.2.2.2.2.2.2.1.1]; rfl)
        (by rw [h1.2.2.2.2.2.2.2.1.2]; rfl) h1
    | (rename_i hnt
       exact invar_next_transfer crypto codec st _ rfl rfl rfl rfl rfl (by simp)
         rfl rfl (Or.inr ⟨rfl, by simpa using hnt⟩)
         (by rw [h1.2.2.2.2.2.2.2.1.1]; rfl) (by rw [h1.2.2.2.2.2.2.2.1.2]; rfl) h1)

theorem messageViewProof_false {Private : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (unseal_ : PreprepareAPI.UnsealQ) (s : Bool) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) (p : ViewProof)
    (h : AbstractHotStuffView.messageViewProof pcall unseal_ s priv id msg sigs =
      some p) :
    AbstractHotStuffView.messageViewProof pcall unseal_ false priv id msg sigs =
      some p ∧ (unseal_ p ()).isSome = true := by
  unfold AbstractHotStuffView.messageViewProof at h ⊢
  rcases hv : pcall.vproof unseal_ priv id msg sigs with _ | q <;>
    rcases hp : pcall.pproof unseal_ priv id msg sigs with _ | r <;>
    simp only [hv, hp] at h ⊢ <;> (try split_ifs at h ⊢) <;> simp_all

theorem entry_of_viewProof_next {Private Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (hdec : (∀ pay, (ctx.unseal_ pay ()).isSome = true →
        (HotStuffBlock.decodeProposal pay).isSome = true) ∧
      (∀ val pay oc, ctx.interrupt () = .propose val pay oc →
        (HotStuffBlock.decodeProposal pay).isSome = true))
    (hinv : st.node.vproof.isSome = true → st.node.eproof.isSome = true)
    (hv' : (AbstractHotStuffView.nextNodeViewProof pcall crypto st tr).isSome =
      true) :
    (AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr).isSome =
      true := by
  unfold AbstractHotStuffView.nextNodeEntryProof
  by_cases he : st.node.eproof.isSome = true
  · simp [he]
  have hvn : st.node.vproof.isSome = false := by
    cases h : st.node.vproof.isSome
    · rfl
    · exact absurd (hinv h) he
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffView.nextNodeViewProof at hv'
  simp only [hvn, Bool.false_eq_true, ↓reduceIte] at hv'
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only at hv' ⊢
  cases l with
  | timeout t => simp [hvn] at hv'
  | interrupt =>
    split_ifs at hv' with hw hw2
    · simp at hw
    · simp only [AbstractHotStuffView.InterruptWakeTransitionOk] at hw2
      cases hi : ctx.interrupt () with
      | propose val pay oc =>
        simp only [hi, AbstractHotStuffView.proposalEntry, Option.isSome_map]
        exact hdec.2 val pay oc hi
      | wake p => simp [hi]
      | noop => simp [hi] at hw2
    · simp [hvn] at hv'
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent] at hv' ⊢
    have hvn' : st.node.vproof.isNone = true := by
      cases h : st.node.vproof <;> simp_all
    split_ifs at hv' with hw hw2
    · simp at hw
    ·
      simp only [AbstractHotStuffView.InterruptWakeTransitionOk,
        AbstractHotStuffView.VoteEntersOnStep,
        EnumeratedNetwork.transitionEvent] at hw2
      obtain ⟨-, -, ⟨-, p, hp, hc⟩, -⟩ := hw2
      split
      · simp
      · simp [hp, Runtime.Future.force, hc]
    · try simp only at hv'
      cases hm : AbstractHotStuffView.messageViewProof pcall ctx.unseal_
          (decide ¬ AbstractHotStuffView.NotStopped st.node ctx) st.extra.priv
          dest msg (EnumeratedNetwork.signMessages crypto ps src) with
      | none =>
        exfalso; revert hv'; split <;> simp_all
      | some p =>
        obtain ⟨hf, hu⟩ := messageViewProof_false _ _ _ _ _ _ _ p hm
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hdec.1 p hu)
        simp [hvn', hf, AbstractHotStuffView.proposalEntry, hx]

def EngagedEnteredKept {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  Invar args.crypto args.codec args.st → QueryValidity args →
    ContextStepArgs args → EngagedEnteredInv (next args)

theorem entry_of_precv_next {Private Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (p : ViewProof)
    (hb : tr.base = .local_ dest ctx (.message cr src msg ps))
    (hdec : ∀ pay, (ctx.unseal_ pay ()).isSome = true →
        (HotStuffBlock.decodeProposal pay).isSome = true)
    (hvn : st.node.vproof = none)
    (hpp : pcall.pproof ctx.unseal_ st.extra.priv dest msg
      (EnumeratedNetwork.signMessages crypto ps src) = some p)
    (hu : (ctx.unseal_ p ()).isSome = true) :
    (AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr).isSome =
      true := by
  unfold AbstractHotStuffView.nextNodeEntryProof
  by_cases he : st.node.eproof.isSome = true
  · simp [he]
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hm : ∃ q, AbstractHotStuffView.messageViewProof pcall ctx.unseal_ false
      st.extra.priv dest msg (EnumeratedNetwork.signMessages crypto ps src) =
      some q ∧ (ctx.unseal_ q ()).isSome = true := by
    unfold AbstractHotStuffView.messageViewProof
    cases hv : pcall.vproof ctx.unseal_ st.extra.priv dest msg
        (EnumeratedNetwork.signMessages crypto ps src) with
    | none => exact ⟨p, by simp [hpp, hu], hu⟩
    | some q =>
      by_cases hq : (ctx.unseal_ q ()).isSome = true
      · exact ⟨q, by simp [hq], hq⟩
      · exact ⟨p, by simp [hq, hpp, hu], hu⟩
  obtain ⟨q, hq, hqu⟩ := hm
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hdec q hqu)
  simp [EnumeratedNetwork.transitionEvent, hvn, hq,
    AbstractHotStuffView.proposalEntry, hx]

def RoundEngagedNew {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  match args.tr.base with
  | .local_ dest ctx _ =>
    Invar args.crypto args.codec args.st → QueryValidity args →
    ContextStepArgs args →
    dest < args.st.nodes.length → args.st.nodes[dest]!.isSome = true →
    args.st.nodes[dest]!.get!.first.precv = none →
    args.st.nodes[dest]!.get!.first.pcert = none →
    args.st.nodes[dest]!.get!.first.pccert = none →
    args.st.nodes[dest]!.get!.first.ccert = none →
    args.st.nodes[dest]!.get!.first.vproof = none →
    ((stepNode args dest ctx).first.precv.isSome = true ∨
      (stepNode args dest ctx).first.pcert.isSome = true ∨
      (stepNode args dest ctx).first.pccert.isSome = true ∨
      (stepNode args dest ctx).first.ccert.isSome = true) →
    (stepNode args dest ctx).first.vproof.isSome = true ∨
    ∃ cr src msg ps p,
      args.tr.base = .local_ dest ctx (.message cr src msg ps) ∧
      (interpretPrivateCall args.pcall0 args.codec).pproof ctx.unseal_
        (interpretPrivate args.st) dest msg
        (EnumeratedNetwork.signMessages args.crypto ps src) = some p ∧
      (ctx.unseal_ p ()).isSome = true
  | .global _ => True

theorem roundEngagedNew_holds {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : RoundEngagedNew args := by
  unfold RoundEngagedNew
  split
  next dest ctx l hb =>
    intro h5 h4 hctx hlt hsome h0 h1 h2 h3 hv0 hn
    have hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true :=
      ⟨hlt, hsome⟩
    obtain ⟨-, hr, -, hk, -, -⟩ := eb_step_is_rule_local args dest ctx l hb hv h4 h5
    obtain ⟨-, -, hc⟩ := round_ruleCtxOk_local args dest ctx l hb hv h4 h5 hctx
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h4
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx)
      l
    have htr1 : (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
        .local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
            ctx).first l1 := by
      simp only [transition1, base1, hb, hq, e1]
    have key := HotStuffRoundRestriction.abstract_nextNodeLocal_engagedNew
      (applyCodec args.pcall0 args.codec).first args.crypto
      (AbstractProtocol2Sum.codec1 args.codec) _ _ dest _ l1 htr1 hk hr hc
      h0 h1 h2 h3 hv0 hn
    rcases key with h | h
    · exact Or.inl h
    · right
      unfold AbstractHotStuffRound.PrecvAdopted at h
      rw [htr1] at h
      obtain ⟨hpp, hu, -⟩ := h
      cases l with
      | interrupt =>
        simp only [AbstractProtocol2Sum.lockstep1,
          EnumeratedNetwork.Transition.local_.injEq, true_and] at e1
        subst e1
        exact absurd hpp id
      | timeout t =>
        simp only [AbstractProtocol2Sum.lockstep1,
          EnumeratedNetwork.Transition.local_.injEq, true_and] at e1
        subst e1
        exact absurd hpp id
      | message cr src msg ps =>
        refine ⟨cr, src, msg, ps, _, hb, ?_, hu⟩
        cases hd : args.codec.dec msg with
        | none =>
          simp only [AbstractProtocol2Sum.lockstep1, hd,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at e1
          subst e1
          exact absurd hpp id
        | some u =>
          cases u with
          | second m =>
            simp only [AbstractProtocol2Sum.lockstep1, hd,
              EnumeratedNetwork.Transition.local_.injEq, true_and] at e1
            subst e1
            exact absurd hpp id
          | first m =>
            simp only [AbstractProtocol2Sum.lockstep1, hd,
              EnumeratedNetwork.Transition.local_.injEq, true_and] at e1
            subst e1
            simp only [interpretPrivateCall_pproof, interpretProposalProof, hd]
            exact hpp
  next => trivial

set_option maxHeartbeats 1600000 in
theorem engagedEnteredInv_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h1 : Invar args.crypto args.codec args.st) (h3 : QueryValidity args)
    (hctx : ContextStepArgs args) (hRE : RoundEngagedNew args) :
    EngagedEnteredInv (next args) := by
  have h1c := h1
  obtain ⟨-, -, -, -, -, -, -, -, hEEI⟩ := h1c
  have hlen := nextNodes_length args
  have hdec : (∀ pay, (ctx.unseal_ pay ()).isSome = true →
        (HotStuffBlock.decodeProposal pay).isSome = true) ∧
      (∀ val pay oc, ctx.interrupt () = .propose val pay oc →
        (HotStuffBlock.decodeProposal pay).isSome = true) := by
    have hc := hctx
    simp only [ContextStepArgs, AbstractHotStuffView.ContextStep, hb] at hc
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length = args.st.nodes.length := by
      simp [ProofBuilder.semiInterpretNodes]
    have hhon : ∃ node : AbstractHotStuffView.Node, HonestNode
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st).nodes dest node := by
      refine ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩
      · simpa [ProofBuilder.semiInterpretStateExtra, hl] using hv.1
      · simp only [ProofBuilder.semiInterpretStateExtra,
          semiInterpretNodes_getElem!, Option.isSome_map]
        exact hv.2
    exact (hc hhon).2.2
  intro id hid hsome hD
  simp only [next_nodes] at hid hsome hD ⊢
  rw [hlen] at hid
  by_cases hidd : id = dest
  swap
  · have hother : (nextNodes args)[id]! = args.st.nodes[id]! := by
      rw [nextNodes_getElem!, hb]
      simp [hidd]
    rw [hother] at hsome hD ⊢
    exact hEEI id hid hsome hD
  subst hidd
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  have hdest : (nextNodes args)[id]! = some (stepNode args id ctx) := by
    rw [nextNodes_getElem!, hb]
    simp only [hv.1, hv.2, and_self, ↓reduceIte]
  rw [hdest] at hD ⊢
  simp only [Option.get!_some] at hD ⊢
  have hpre := hEEI id hv.1 hv.2
  rw [e_node] at hpre
  have hnode := reachable_node_next_local args id h1 hv h3
    (by rw [hb]; trivial) hctx
  simp only at hnode
  rw [abstract_nextNode_dest args id ctx l hb hv.1] at hnode
  have hx : interpretNode args.codec args.st id args.st.nodes[id]!.get! =
      interpretNodeHelper n := by rw [e_node]; rfl
  have hz : interpretNode args.codec (next args) id
      (next args).nodes[id]!.get! =
      interpretNodeHelper (stepNode args id ctx) := by
    simp only [next_nodes, hdest, Option.get!_some]; rfl
  rw [hx, hz] at hnode
  have hfE : ∀ (s : AbstractHotStuffView.StateProxy (Private P1 P2))
      (t : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2))),
      t.base = .local_ id ctx l →
      (AbstractHotStuffView.nextNodeLocal (interpretPrivateCall args.pcall0
        args.codec) args.crypto args.codec s t).eproof =
      AbstractHotStuffView.nextNodeEntryProof (interpretPrivateCall
        args.pcall0 args.codec) args.crypto s t := by
    intro s t ht
    unfold AbstractHotStuffView.nextNodeLocal
    simp only [ht]
    repeat' split
    all_goals first | rfl | simp
  have hfV : ∀ (s : AbstractHotStuffView.StateProxy (Private P1 P2))
      (t : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2))),
      t.base = .local_ id ctx l →
      (AbstractHotStuffView.nextNodeLocal (interpretPrivateCall args.pcall0
        args.codec) args.crypto args.codec s t).vproof =
      AbstractHotStuffView.nextNodeViewProof (interpretPrivateCall
        args.pcall0 args.codec) args.crypto s t := by
    intro s t ht
    unfold AbstractHotStuffView.nextNodeLocal
    simp only [ht]
    repeat' split
    all_goals first | rfl | simp
  have he := congrArg (·.eproof) hnode
  have hvv := congrArg (·.vproof) hnode
  try simp only at he hvv
  rw [hfE _ _ hb] at he
  rw [hfV _ _ hb] at hvv
  simp only [interpretNodeHelper] at he hvv
  have hm : ((stepNode args id ctx).second.vproof.map (·.1)).isSome = true :=
    by
    rw [he]
    by_cases hA : n.first.precv.isSome = true ∨ n.first.pcert.isSome = true ∨
        n.first.pccert.isSome = true ∨ n.first.ccert.isSome = true ∨
        n.first.vproof.isSome = true
    · have h2v := hpre hA
      unfold AbstractHotStuffView.nextNodeEntryProof
      simp [AbstractHotStuffView.proxy, interpretNodeHelper, h2v]
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hA
    obtain ⟨a1, a2, a3, a4, a5⟩ := hA
    by_cases hs : (stepNode args id ctx).first.vproof.isSome = true
    · apply entry_of_viewProof_next _ _ _ _ id ctx l hb hdec
      · intro h
        simp [AbstractHotStuffView.proxy, interpretNodeHelper, a5] at h
      · rw [← hvv]; exact hs
    have hRE' := hRE
    simp only [RoundEngagedNew, hb] at hRE'
    rw [e_node] at hRE'
    have hD4 : (stepNode args id ctx).first.precv.isSome = true ∨
        (stepNode args id ctx).first.pcert.isSome = true ∨
        (stepNode args id ctx).first.pccert.isSome = true ∨
        (stepNode args id ctx).first.ccert.isSome = true := by
      rcases hD with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h hs
    rcases hRE' h1 h3 hctx hv.1 hv.2 a1 a2 a3 a4 a5 hD4 with h | h
    · exact absurd h hs
    obtain ⟨cr, src, msg, ps, p, hbm, hpp, hu⟩ := h
    exact entry_of_precv_next _ _ _ _ id ctx cr src msg ps p (hb.trans hbm) hdec.1
      (by simp [AbstractHotStuffView.proxy, interpretNodeHelper, a5]) hpp hu
  simpa using hm

theorem invar_next_local_present {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h1 : Invar args.crypto args.codec args.st) (h3 : QueryValidity args)
    (hctx : ContextStepArgs args)
    (hico' : InterpretContextOk (next args))
    (hRE : RoundEngagedNew args) :
    Invar args.crypto args.codec (next args) := by
  have hEEn := engagedEnteredInv_next_local args dest ctx l hb hv h1 h3 hctx hRE
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have e_node : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h3
  have hmono := viewChange_sent_monotonic_aux args
  simp only [next_nodes] at hmono
  obtain ⟨hhon, -, hmaj⟩ := hmono
  have hlen := nextNodes_length args
  have hsome := nextNodes_isSome args
  have hother : ∀ i, i ≠ dest → (nextNodes args)[i]! = args.st.nodes[i]! := by
    intro i hi
    rw [nextNodes_getElem!, hb]
    simp [hi]
  have hdest : (nextNodes args)[dest]! = some (stepNode args dest ctx) := by
    rw [nextNodes_getElem!, hb]
    simp only [hv, and_self, ↓reduceIte]
  obtain ⟨-, hr, -, hk, heq, hlead⟩ :=
    eb_step_is_rule_local args dest ctx l hb hv h3 h1
  obtain ⟨hstep, hok, hc⟩ := round_ruleCtxOk_local args dest ctx l hb hv h3 h1
    hctx
  obtain ⟨ht1, ht2⟩ := transitions_node_next_local args dest ctx l hb q hq
  have h1' := h1
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, -, -⟩ := h1'
  obtain ⟨n1, n2, n3, n4, n5, ⟨n6a, n6b, n6c⟩, n7, n8⟩ :=
    nodeInvar_some args.st hI5 dest n hn
  generalize hC : HotStuffViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx
      = C at ht1 ht2
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest C l
  obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
  have hint : ∃ op : Option ViewProof, C.second.interrupt () =
      match op with
      | some p => HSViewChangeVoteAPI.InterruptR.wake p none none
      | none => .noop := by
    rw [← hC]
    simp only [HotStuffViewImplementation.context,
      HotStuffViewImplementation.viewChangeContext,
      HotStuffViewImplementation.viewChangeInterrupt,
      HotStuffViewImplementation.isMessage, EnumeratedNetwork.transitionEvent]
    cases l with
    | interrupt =>
      simp only
      split
      · exact ⟨some _, rfl⟩
      · split
        · exact ⟨some _, rfl⟩
        · exact ⟨none, rfl⟩
      · exact ⟨none, rfl⟩
    | timeout t => exact ⟨none, rfl⟩
    | message cr src msg ps =>
      simp only [↓reduceIte]
      split
      · exact ⟨some _, rfl⟩
      · split
        · exact ⟨some _, rfl⟩
        · exact ⟨none, rfl⟩
  simp only [e_node, ht1] at hr hk hc hok hstep heq
  have hS : stepNode args dest ctx =
      { first := AbstractHotStuffRound.nextNodeLocal
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
          ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
            args.tr.abs.first⟩,
        second := AbstractHSViewChangeVote.nextNodeLocal
          (applyCodec args.pcall0 args.codec).second args.crypto
          (AbstractProtocol2Sum.codec2 args.codec)
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
              args.tr.abs.second⟩ n.second)
          ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
            args.tr.abs.second⟩ } := by
    simp only [stepNode, e_node, ht1, ht2]
  rw [hS] at hdest
  have hVI := vc_step_invar (applyCodec args.pcall0 args.codec).second
    args.crypto (AbstractProtocol2Sum.codec2 args.codec)
    (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
      args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
        args.tr.abs.second⟩ n.second)
    ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
      args.tr.abs.second⟩ dest C.second l2 e2 hint n1 n2 n3 n4 n5
  have hRI := round_step_invar (applyCodec args.pcall0 args.codec).first
    args.crypto (AbstractProtocol2Sum.codec1 args.codec)
    (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
      n.first ctx.unseal_)
    ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
      args.tr.abs.first⟩ dest C.first l1 e1 hk hr hc n8
  have hFl := eb_nextNodeRule_cvote (applyCodec args.pcall0 args.codec).first
    args.crypto (AbstractProtocol2Sum.codec1 args.codec)
    (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
      n.first ctx.unseal_)
    ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
      args.tr.abs.first⟩ hr n6a n6b n6c hok hstep
  rw [← heq] at hFl
  simp only at hVI hRI
  obtain ⟨ER, hER⟩ : ∃ ER, (nextExtra args (nextNodes args)).second.entryreach = ER :=
    ⟨_, rfl⟩
  have hX : nextExtra args (nextNodes args) =
      { first := AbstractHotStuffRound.nextExtra
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
          (summarize1 (nextNodes args) ctx.unseal_)
          ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
            args.tr.abs.first⟩,
        second := { AbstractHSViewChangeVote.nextExtra
          (applyCodec args.pcall0 args.codec).second args.crypto
          (AbstractProtocol2Sum.codec2 args.codec)
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
            args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
              args.tr.abs.second⟩ n.second)
          (summarize2 (nextNodes args))
          ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
            args.tr.abs.second⟩ with
          entryreach := ER } } := by
    rw [← hER]
    unfold nextExtra
    rw [hb]
    simp only [hv, and_self, ↓reduceIte, e_node, ht1, ht2]
  have hstep0 := hstep
  simp only [e1] at hstep0
  have hro' : AbstractHotStuffRound.RetireOk
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        n.first ctx.unseal_).node
      ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
        args.tr.abs.first⟩ := by
    have := hstep0.2.2
    unfold AbstractHotStuffRound.RetireOk
    rw [e1]
    exact this
  have hstep' := And.intro hstep0.1 (And.intro hstep0.2.1 hro')
  obtain ⟨xp, xs, xl, xc, xb⟩ := round_nextExtra_facts
    (applyCodec args.pcall0 args.codec).first args.crypto
    (AbstractProtocol2Sum.codec1 args.codec)
    (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
      n.first ctx.unseal_)
    (summarize1 (nextNodes args) ctx.unseal_)
    ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
      args.tr.abs.first⟩ dest C.first l1 e1 hk hr hstep' hok
  obtain ⟨yp, yd, ym⟩ := invar_next_vc_nextExtra
    (applyCodec args.pcall0 args.codec).second args.crypto
    (AbstractProtocol2Sum.codec2 args.codec)
    (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
      args.st ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
        args.tr.abs.second⟩ n.second)
    (summarize2 (nextNodes args))
    ⟨AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest C l),
      args.tr.abs.second⟩ hI3
    (by
      simp only [proxy2, summarize2, decide_eq_true_eq]
      exact hmaj)
  have hico := hico'
  rw [invar_next_next_local args dest ctx l hb, hX] at hico
  rw [invar_next_next_local args dest ctx l hb, hX]
  have hsend' : args.st.extra.first.send.isSome = true →
      (AbstractHotStuffRound.nextExtra
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            n.first ctx.unseal_)
          (summarize1 (nextNodes args) ctx.unseal_)
          ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest C l),
            args.tr.abs.first⟩).send.isSome = true := by
    intro h; rw [xs h]; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hico, ⟨xc, xb⟩, by
    first
    | exact hEEn
    | simpa only [invar_next_next_local args dest ctx l hb, hX] using hEEn⟩
  ·
    intro h
    simp only [xp, hlen]
    rcases xl h with hs | hlo
    · rw [xs hs] at h
      obtain ⟨a, b⟩ := hI1 h
      refine ⟨a, ?_⟩
      rw [hsome]; exact b
    · simp only [proxy1, decide_eq_true_eq] at hlo
      refine ⟨hlo.1, ?_⟩
      rw [hsome]; exact hlo.2.1
  · simp only [xp, yp]; exact hI2
  · intro h
    exact yd h
  · intro h
    apply ym
    simp only [summarize2, decide_eq_false_iff_not]
    exact h
  ·
    intro i hi
    rw [hlen] at hi
    by_cases hid : i = dest
    · subst hid
      rw [hdest]
      simp only [Option.get!_some]
      obtain ⟨v1, v2, v3, v4, v5⟩ := hVI
      obtain ⟨r1, r2, r3⟩ := hRI
      refine ⟨v1, v2, v3, v4, v5, hFl, ?_, r3⟩
      intro hp
      apply hsend'
      rcases hp with hp | hp
      · rcases r1 with e | e
        · rw [e] at hp; exact n7 (Or.inl hp)
        · exact e
      · rcases r2 with e | e
        · rw [e] at hp; exact n7 (Or.inr hp)
        · exact e
    · have hio := hother i hid
      have := hI5 i ⟨hi.1, by rw [← hsome]; exact hi.2⟩
      rw [hio]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := this
      exact ⟨a1, a2, a3, a4, a5, a6, fun hp => hsend' (a7 hp), a8⟩
  · rw [hhon]; exact hI6

end HotStuffViewRestriction
