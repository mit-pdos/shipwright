import Framework.Link.Spec
import Lib4.EphemeralVote.Steps
import Framework.Linkaux.OkFrom

open Runtime (NodeID Event Signature Signer)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace EphemeralRemoveNetwork

theorem preimage_unanimous {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (h3 : SignedEnvelopesInvar crypto codec st)
    (huna : AbstractEphemeralVote.UnanimousSend
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).nodes (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretStateExtra codec cparams
          (interpretExtra crypto) (interpretNode crypto) st).nodes))
    (hsend : (AbstractEphemeralVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st).nodes).isSome = true)
    (hdig : EphemeralVoteImplementation.DigOk crypto.hash codec
      st.nodes[id]!.get!) :
    (EphemeralVoteImplementation.preimage crypto.hash codec st.nodes[id]!.get!
      (EphemeralVoteImplementation.voteData crypto.hash codec
        (AbstractEphemeralVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
            (interpretNode crypto) st).nodes).get!)).isSome = true := by
  have hs := unanimousSend_at crypto codec cparams st id h1 h2 h3 huna
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hsend
  rw [hv0, Option.get!_some, preimage_send _ _ _ v0 hdig (by rw [hs, hv0])]
  rfl

theorem tkEMeasureEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (atask : AbstractEphemeralVote.Task)
    (s : EphemeralNetwork.State) (send : Option ViewValue)
    (hpart : Partition.T) (n : Nat) (hsend : AbstractEphemeralVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) s).nodes = send)
    (hstab : StableOk crypto codec s) (hs : send.isSome = true)
    (hp : AbstractEphemeralVote.seqHonest s.nodes = hpart)
    (hn : s.nodes.length = n) (hd : atask.dest < n)
    (hds : s.nodes[atask.dest]!.isSome = true) :
    measure_ crypto codec cparams atask s =
      (let data := EphemeralVoteImplementation.voteData crypto.hash codec send.get!
      let node := s.nodes[atask.dest]!.get!
      let voters := if h : data ∈ node.voters then node.voters.get data h else []
      let hvpart := Partition.and_ hpart (voterPartition n voters)
      let hsize := Partition.count hpart
      let hvsize := Partition.count hvpart
      let left := if hvsize ≤ hsize then hsize - hvsize else 0
      let src := SeqUtil.find (Partition.compl_ hvpart hpart)
      let evt :=
        firstPendingVoteBetween crypto codec s.sched.pendingm s.nodes atask.dest src
      if evt.isSome then (left + left, .messageF evt.get!)
      else
        let evt1 := firstPendingRetryBetween codec s.sched.pendingm
            s.nodes src atask.dest
        if evt1.isSome then (left + left + 1, .messageF evt1.get!) else
                             (0, .tickF)) := by
  subst hsend hp hn
  simp only [measure_]
  rw [ite_eq_left_iff.mpr (fun hc => absurd ⟨hstab, hs, hd, hds⟩ hc)]

theorem tkERecvVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h6 : evt ∉ pendingVotesBetween codec (EnumeratedNetwork.nextState crypto
        addr ((EphemeralVoteImplementation.program).handle codec) st
        tr).sched.pendingm id src)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true) (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
      (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let node' := st'.nodes[id]!.get!
    let data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get!
    let hpart := AbstractEphemeralVote.seqHonest st.nodes
    let voters' := if h : data ∈ node'.voters then node'.voters.get data h else []
    (Partition.compl_
                                                                                 (Partition.and_ hpart (voterPartition st'.nodes.length voters')) hpart)[src]!
      = false := by
  have :=
    receive_pending_vote crypto (addr := addr) codec cparams st tr evt id src h1 hret h2 h3 hpv
    h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rcases tr with g | ⟨d, ctx, l⟩
  · exact this.elim
  · cases l with
    | message created lsrc msg presigs =>
      obtain ⟨rfl, rfl, -, h⟩ := this
      simpa using h
    | _ => exact this.elim

theorem tkERecvVoteAlt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (hf : SimpleNetwork.Fair (.messageF evt) st tr)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true) (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
      (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    let node' := st'.nodes[id]!.get!
    let data := EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get!
    let hpart := AbstractEphemeralVote.seqHonest st.nodes
    let voters' := if h : data ∈ node'.voters then node'.voters.get data h else []
    (Partition.compl_
                                                                                 (Partition.and_ hpart (voterPartition st'.nodes.length voters')) hpart)[src]!
      = false := by
  have h5' := h5
  simp only [pendingVotesBetween, Finset.mem_filter] at h5'
  obtain ⟨hpm, hes, hed, -⟩ := h5'
  have hf' := hf hpm
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hf'.elim
  · cases l with
    | message created lsrc msg presigs =>
      obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
      have := receive_pending_vote_alternate crypto (addr := addr) codec cparams st
        (.local_ d ctx (.message created lsrc msg presigs)) evt id src h1 hret
          h2 h3 hpv h4 h5
        ⟨by rw [hd, hed], by rw [hs, hes], hm, hc, hp⟩ h7 h8 h9 h10
          h11 h12 h13 h14
      have e1 : d = id := by rw [hd, hed]
      have e2 : lsrc = src := by rw [hs, hes]
      subst e1 e2
      simpa using this.2
    | _ => exact hf'.elim

theorem tkERecvRetryAlt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar crypto codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (hf : SimpleNetwork.Fair (.messageF evt) st tr)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true) (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
      (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes) :
    let st' := EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes id src).isSome =
      true := by
  have h5' := h5
  simp only [pendingRetriesBetween, Finset.mem_filter] at h5'
  obtain ⟨hpm, hes, hed, -⟩ := h5'
  have hf' := hf hpm
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hf'.elim
  · cases l with
    | message created lsrc msg presigs =>
      obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
      exact receive_pending_retry_alternate crypto (addr := addr) codec cparams st
        (.local_ d ctx (.message created lsrc msg presigs)) evt id src h1 hret
          h2 h3 hpv h4 h5
        ⟨by rw [hs, hes], by rw [hd, hed], hm, hc, hp⟩ h7 h8 h9 h10 h11 h12 h13
    | _ => exact hf'.elim

theorem tkMeasurePos {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (atask : AbstractEphemeralVote.Task)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (h : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hdest : atask.dest < st.nodes.length)
    (hdests : st.nodes[atask.dest]!.isSome = true)
    (hctx : CtxOk crypto codec st) (hstab0 : StableOk crypto codec st)
    (hsend : (AbstractEphemeralVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams
        (interpretExtra crypto) (interpretNode crypto)
        st).nodes).isSome = true) (huna : AbstractEphemeralVote.UnanimousSend
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st).nodes (AbstractEphemeralVote.computeSend
        (ProofBuilder.interpretStateExtra codec cparams
          (interpretExtra crypto) (interpretNode crypto) st).nodes))
    (hrecv : (ProofBuilder.interpretStateExtra codec cparams
      (interpretExtra crypto) (interpretNode crypto)
      st).nodes[atask.dest]!.get!.recv.isNone = true) :
    0 < (measure_ crypto codec cparams atask st).1 := by
  set ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
    (interpretNode crypto) st
    with hast
  have hspi : SendProofInvar st.nodes := hctx.1
  have hlive :
      AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm :=
      hstab0.1
  have hpv : PendingVotesInvar crypto codec st := hstab0.2.2
  have hM :=
      tkEMeasureEq crypto codec cparams atask st _ _ _ rfl hstab0 hsend rfl
      rfl hdest hdests
  rw [hM]
  simp only
  set send := AbstractEphemeralVote.computeSend ast.nodes with hsend_def
  set data := EphemeralVoteImplementation.voteData crypto.hash codec send.get! with hdata
  set hpart := AbstractEphemeralVote.seqHonest st.nodes with hhpart
  set n := st.nodes.length with hn
  set node := st.nodes[atask.dest]!.get! with hnode
  set voters :=
      (if h : data ∈ node.voters then node.voters.get data h else []) with
    hvoters
  set hvpart := Partition.and_ hpart (voterPartition n voters) with hhvpart
  set hsize := Partition.count hpart with hhsize
  set hvsize := Partition.count hvpart with hhvsize
  set src := SeqUtil.find (Partition.compl_ hvpart hpart) with hsrc
  set evt := firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes
      atask.dest src with hevt
  set evt1 := firstPendingRetryBetween codec st.sched.pendingm st.nodes src
      atask.dest with hevt1
  set left := (if hvsize ≤ hsize then hsize - hvsize else 0) with hleft
  have hnodes : NodesInvar crypto addr codec st := hinv.1
  have hpmi : PendingMessagesInvar codec st := hinv.2.2.1
  have hhl : hpart.length = n := by simp [hpart, n, EnumeratedNetwork.honestNodes]
  have hvl : (voterPartition n voters).length = n := by simp [voterPartition]
  have hsub := (Partition.and_sub hpart (voterPartition n voters) (by omega)).1
  have hle : hvsize ≤ hsize := Partition.less_eq _ _ hsub
  have hur : left = 0 → ast.nodes[atask.dest]!.get!.recv.isSome = true :=
    (unanimous_received crypto (addr := addr) codec cparams st atask.dest data ⟨hdest, hdests⟩
      (hnodes _ ⟨hdest, hdests⟩) hinv.2.2.2 (hctx.2.2.2 _ ⟨hdest, hdests⟩)
      (preimage_unanimous crypto codec cparams st atask.dest hdest hdests
        hstab0.2.1 huna hsend
        (hnodes _ ⟨hdest, hdests⟩).2.2.2.2.2.2.2.2.1)).2.2
  have hleft0 : left ≠ 0 := by
    intro h0; have := hur h0
    rw [Option.isNone_iff_eq_none.mp hrecv] at this; exact absurd this (by simp)
  have hlt : hvsize < hsize := by
    simp only [left, hle, ↓reduceIte] at hleft0; omega
  obtain ⟨hsrcl0, hsrcn⟩ : src < (Partition.compl_ hvpart hpart).length ∧
      (Partition.compl_ hvpart hpart)[src]! = true :=
    witness_partition_helper hpart (voterPartition n voters) (by omega) hlt
  have hsrch : hpart[src]! = true :=
    decompose_partition_helper src hpart (voterPartition n voters) (by omega)
      ⟨hsrcl0, hsrcn⟩
  have hsrcl : src < st.nodes.length := by
    have : (Partition.compl_ hvpart hpart).length = n := by
      rw [(Partition.compl_spec hvpart hpart).1 hsub, hhl]
    omega
  have hsrcs : st.nodes[src]!.isSome = true := by
    rw [hhpart, stepsSeqHonestAt _ _ hsrcl] at hsrch; exact hsrch
  have hdsend : st.nodes[atask.dest]!.get!.send = send :=
    unanimousSend_at crypto codec cparams st atask.dest hdest hdests hstab0.2.1 huna
  have hssend : st.nodes[src]!.get!.send = send :=
    unanimousSend_at crypto codec cparams st src hsrcl hsrcs hstab0.2.1 huna
  have hdsend' : st.nodes[atask.dest]!.get!.send.isSome =
      true := by rw [hdsend]; exact hsend
  have hssend' : st.nodes[src]!.get!.send.isSome =
      true := by rw [hssend]; exact hsend
  have hdvp := hspi atask.dest ⟨hdest, hdests⟩ hdsend'
  have hsvp := hspi src ⟨hsrcl, hsrcs⟩ hssend'
  have hdataS : EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get! =
      data := by rw [hssend]
  have hnv : src ∉ node.votes := by
    intro hv
    obtain ⟨hl1, hl2, -, hl4⟩ :=
      voter_received_in_partition crypto (addr := addr) codec cparams st node atask.dest
      src hv (hnodes _ ⟨hdest, hdests⟩) hsrcl hsrcs hssend hstab0.2.1
    have hl2' : hvpart[src]! = true := by rw [hl4, hdataS] at hl2; exact hl2
    have h4 : (Partition.compl_ hvpart hpart)[src]! =
        (!(hpart[src]! && (voterPartition n voters)[src]!) && hpart[src]!) :=
      (stepsNhvpartAt hpart (voterPartition n voters) (by omega)
          src (by omega)).2
    have h3 : hvpart[src]! = (hpart[src]! && (voterPartition n voters)[src]!) :=
      (stepsAndAt hpart (voterPartition n voters) (by omega) src (by omega)).2
    rw [hsrcn, ← h3, hl2'] at h4
    simp at h4
  have hnone : evt.isSome = true ∨ evt1.isSome = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hc
    have h1 := no_firstPendingVoteBetween crypto codec st atask.dest src h hpmi hpv
      (show evt.isNone = true by rw [hc.1]) ⟨hsrcl, hsrcs, hssend'⟩ hsvp
        ⟨hdest, hdests⟩
    have h2 := no_firstPendingRetryBetween crypto codec st src atask.dest h hpmi hpv
      (show evt1.isNone = true by rw [hc.2]) ⟨hdest, hdests⟩
    have hnc : st.nodes[atask.dest]!.get!.cert.isSome = false :=
      stepsCertNoneOfRecv crypto codec cparams st atask.dest hdest hdests hrecv
    rcases hlive src atask.dest
        ⟨hsrcl, hsrcs, hdest, hdests, hssend', hsvp⟩ with h3 | h3 | h3 | h3
    · omega
    · omega
    · exact hnv h3
    · rw [hnc] at h3; exact Bool.false_ne_true h3
  have hlpos : 0 < left := Nat.pos_of_ne_zero hleft0
  by_cases he : evt.isSome = true
  · simp only [he, ↓reduceIte]; omega
  · have he1 := hnone.resolve_left he
    simp only [he, he1, ↓reduceIte, Bool.false_eq_true]; omega

theorem tkReachableTask {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (atask : AbstractEphemeralVote.Task)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.Nat_ (interpretExtra crypto)
      (interpretNode crypto) (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        EphemeralVoteImplementation.program
      (AbstractEphemeralVote.Fair (validator crypto codec) crypto codec)
      (AbstractEphemeralVote.ContextStep crypto.hash) atask st tr := by
  simp only [ProofBuilder.ReducedConditionsTaskAt]
  intro ⟨hinv, hcsA⟩
  have hsc := sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st tr hcsA
  set ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
    (interpretNode crypto) st
    with hast
  by_cases hF : AbstractEphemeralVote.Fair ((validator crypto) codec) crypto
      codec atask ast
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hF
  right
  simp only [AbstractEphemeralVote.Fair, AbstractEphemeralVote.FairHelper,
      not_imp] at hF
  obtain ⟨⟨⟨dn, hdn, hrecv', -⟩, hsend, huna, hdl', hps, hnret⟩, -⟩ := hF
  obtain ⟨hdl, hdis, hdneq⟩ := honestNode_iff_get!.1 hdn
  have hrecv : ast.nodes[atask.dest]!.get!.recv.isNone = true := hdneq ▸ hrecv'
  have hlen' := next_length (addr := addr) crypto codec st tr
  have hhon := (next_honest (addr := addr) crypto codec st tr).2
  have hdest : atask.dest < st.nodes.length := by
    simpa [ast, ProofBuilder.interpretStateExtra, stepsInterpLen] using hdl
  have hdests : st.nodes[atask.dest]!.isSome = true := by
    have := (interp_nodesAt crypto codec cparams st atask.dest).1
    simp only [ast, ProofBuilder.interpretStateExtra] at hdis
    rwa [this] at hdis
  have hdests' := next_is_some (addr := addr) crypto codec st tr atask.dest
  rw [hdests] at hdests'
  have hctx : CtxOk crypto codec st := by
    by_contra hc
    simp [ast, ProofBuilder.interpretStateExtra, interpretExtra,
        interpretDeadline, hc] at hdl'
  have hspi : SendProofInvar st.nodes := hctx.1
  have hstab0 : StableOk crypto codec st := by
    simpa [ast, ProofBuilder.interpretStateExtra, interpretExtra] using hps
  have hlive :
      AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm :=
      hstab0.1
  have hpv : PendingVotesInvar crypto codec st := hstab0.2.2
  have hnr : ∀ i ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
      i = atask.dest → ctx.retire () = false := by
    intro i ctx l htr _ hi
    subst htr hi
    simp only [NetworkAbstraction.filterTransition, reduceCtorEq, and_false,
        ↓reduceIte] at hnret
    simpa using hnret
  have hcs := computeSend_monotonic crypto (addr := addr) codec cparams st tr hsc h hinv
    (stable_signed_votes crypto (addr := addr) codec cparams st tr hsc h hinv hctx.2.1 hstab0.2.1)
      hsend
  by_cases hstab' : StableOk crypto codec
      (EnumeratedNetwork.nextState crypto
          addr (EphemeralVoteImplementation.program.handle codec) st tr)
  swap
  ·
    left
    have hM0 : measure_ crypto codec cparams atask
        (EnumeratedNetwork.nextState crypto
            addr (EphemeralVoteImplementation.program.handle codec) st tr) =
        (0, .tickF) := by
      simp only [measure_]
      rw [ite_eq_right (fun hc => hstab' hc.1)]
    rw [hM0]
    exact tkMeasurePos crypto (addr := addr) codec cparams atask st h hinv hdest hdests hctx
      hstab0 hsend huna (by simpa [ast] using hrecv)
  have hM :=
      tkEMeasureEq crypto codec cparams atask st _ _ _ rfl hstab0 hsend rfl
      rfl hdest hdests
  have hM' := tkEMeasureEq crypto codec cparams atask
    (EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.program.handle codec)
        st tr)
    _ _ _ hcs.symm hstab' hsend hhon hlen' hdest hdests'
  rw [hM, hM']
  simp only
  set st' :=
    EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.program.handle codec)
    st tr
    with hst'
  set send := AbstractEphemeralVote.computeSend ast.nodes with hsend_def
  set data := EphemeralVoteImplementation.voteData crypto.hash codec send.get! with hdata
  set hpart := AbstractEphemeralVote.seqHonest st.nodes with hhpart
  set n := st.nodes.length with hn
  set node := st.nodes[atask.dest]!.get! with hnode
  set node' := st'.nodes[atask.dest]!.get! with hnode'
  set voters :=
      (if h : data ∈ node.voters then node.voters.get data h else []) with
    hvoters
  set voters' :=
      (if h : data ∈ node'.voters then node'.voters.get data h else []) with
    hvoters'
  set hvpart := Partition.and_ hpart (voterPartition n voters) with hhvpart
  set hvpart' := Partition.and_ hpart (voterPartition n voters') with hhvpart'
  set hsize := Partition.count hpart with hhsize
  set hvsize := Partition.count hvpart with hhvsize
  set hvsize' := Partition.count hvpart' with hhvsize'
  set src := SeqUtil.find (Partition.compl_ hvpart hpart) with hsrc
  set src' := SeqUtil.find (Partition.compl_ hvpart' hpart) with hsrc'
  set evt := firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes
      atask.dest src with hevt
  set evt1 := firstPendingRetryBetween codec st.sched.pendingm st.nodes src
      atask.dest with hevt1
  set evt' :=
    firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes atask.dest src'
    with hevt'
  set evt1' :=
    firstPendingRetryBetween codec st'.sched.pendingm st'.nodes src' atask.dest
    with hevt1'
  set left := (if hvsize ≤ hsize then hsize - hvsize else 0) with hleft
  set left' := (if hvsize' ≤ hsize then hsize - hvsize' else 0) with hleft'
  have hnodes : NodesInvar crypto addr codec st := hinv.1
  have hretd : ¬ (CRetiring st tr ∧
      (match (generalizing := false)
          tr with | .local_ d _ _ => d = atask.dest | .global _ => False)) := by
    rintro ⟨hc, hm⟩
    cases tr with
    | global g => exact hm
    | local_ d ctx l =>
      simp only at hm
      obtain ⟨hr, ht⟩ := hc
      have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ d ctx l :
          EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) :=
        ⟨by rw [hm]; exact hdest, by
             rw [hm]; exact hdests, by cases l <;> simp_all⟩
      have := hnr d ctx l rfl hok hm
      rw [hr] at this; exact absurd this (by simp)
  have hpmi : PendingMessagesInvar codec st := hinv.2.2.1
  have hhl : hpart.length = n := by simp [hpart, n, EnumeratedNetwork.honestNodes]
  have hvl : (voterPartition n voters).length = n := by simp [voterPartition]
  have hvl' : (voterPartition n voters').length = n := by simp [voterPartition]
  have hsub := (Partition.and_sub hpart (voterPartition n voters) (by omega)).1
  have hsub' :=
      (Partition.and_sub hpart (voterPartition n voters') (by omega)).1
  have hle : hvsize ≤ hsize := Partition.less_eq _ _ hsub
  have hle' : hvsize' ≤ hsize := Partition.less_eq _ _ hsub'
  have hur : left = 0 → ast.nodes[atask.dest]!.get!.recv.isSome = true :=
    (unanimous_received crypto (addr := addr) codec cparams st atask.dest data ⟨hdest, hdests⟩
      (hnodes _ ⟨hdest, hdests⟩) hinv.2.2.2 (hctx.2.2.2 _ ⟨hdest, hdests⟩)
      (preimage_unanimous crypto codec cparams st atask.dest hdest hdests
        hstab0.2.1 huna hsend
        (hnodes _ ⟨hdest, hdests⟩).2.2.2.2.2.2.2.2.1)).2.2
  have hleft0 : left ≠ 0 := by
    intro h0; have := hur h0
    rw [Option.isNone_iff_eq_none.mp hrecv] at this; exact absurd this (by simp)
  have hlt : hvsize < hsize := by
    simp only [left, hle, ↓reduceIte] at hleft0; omega
  obtain ⟨hsrcl0, hsrcn⟩ : src < (Partition.compl_ hvpart hpart).length ∧
      (Partition.compl_ hvpart hpart)[src]! = true :=
    witness_partition_helper hpart (voterPartition n voters) (by omega) hlt
  have hsrch : hpart[src]! = true :=
    decompose_partition_helper src hpart (voterPartition n voters) (by omega)
      ⟨hsrcl0, hsrcn⟩
  have hsrcl : src < st.nodes.length := by
    have : (Partition.compl_ hvpart hpart).length = n := by
      rw [(Partition.compl_spec hvpart hpart).1 hsub, hhl]
    omega
  have hsrcs : st.nodes[src]!.isSome = true := by
    rw [hhpart, stepsSeqHonestAt _ _ hsrcl] at hsrch; exact hsrch
  have hdsend : st.nodes[atask.dest]!.get!.send = send :=
    unanimousSend_at crypto codec cparams st atask.dest hdest hdests hstab0.2.1 huna
  have hssend : st.nodes[src]!.get!.send = send :=
    unanimousSend_at crypto codec cparams st src hsrcl hsrcs hstab0.2.1 huna
  have hdsend' : st.nodes[atask.dest]!.get!.send.isSome =
      true := by rw [hdsend]; exact hsend
  have hssend' : st.nodes[src]!.get!.send.isSome =
      true := by rw [hssend]; exact hsend
  have hdvp := hspi atask.dest ⟨hdest, hdests⟩ hdsend'
  have hsvp := hspi src ⟨hsrcl, hsrcs⟩ hssend'
  have hdataS : EphemeralVoteImplementation.voteData crypto.hash codec st.nodes[src]!.get!.send.get! =
      data := by rw [hssend]
  have hnv : src ∉ node.votes := by
    intro hv
    obtain ⟨hl1, hl2, -, hl4⟩ :=
      voter_received_in_partition crypto (addr := addr) codec cparams st node atask.dest
      src hv (hnodes _ ⟨hdest, hdests⟩) hsrcl hsrcs hssend hstab0.2.1
    have hl2' : hvpart[src]! = true := by rw [hl4, hdataS] at hl2; exact hl2
    have h4 : (Partition.compl_ hvpart hpart)[src]! =
        (!(hpart[src]! && (voterPartition n voters)[src]!) && hpart[src]!) :=
      (stepsNhvpartAt hpart (voterPartition n voters) (by omega)
          src (by omega)).2
    have h3 : hvpart[src]! = (hpart[src]! && (voterPartition n voters)[src]!) :=
      (stepsAndAt hpart (voterPartition n voters) (by omega) src (by omega)).2
    rw [hsrcn, ← h3, hl2'] at h4
    simp at h4
  have hgrow : Partition.sub_ hvpart hvpart' = true := by
    have := voterPartition_growth (addr := addr) crypto codec cparams st tr atask.dest data
        hdest hdests (by
      intro hm
      cases tr with
      | global g => exact hm
      | local_ d ctx l =>
        obtain ⟨hd, hr⟩ := hm
        simp only [NetworkAbstraction.filterTransition, reduceCtorEq, and_false,
          ↓reduceIte] at hnret
        exact hnret hd hr)
    simp only at this
    rw [hlen'] at this
    exact this
  have hge : hvsize ≤ hvsize' := Partition.less_eq _ _ hgrow
  have hnc : st.nodes[atask.dest]!.get!.cert.isSome = false :=
    stepsCertNoneOfRecv crypto codec cparams st atask.dest hdest hdests hrecv
  have hnone : evt.isSome = true ∨ evt1.isSome = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hc
    have h1 := no_firstPendingVoteBetween crypto codec st atask.dest src h hpmi hpv
      (show evt.isNone = true by rw [hc.1]) ⟨hsrcl, hsrcs, hssend'⟩ hsvp
        ⟨hdest, hdests⟩
    have h2 := no_firstPendingRetryBetween crypto codec st src atask.dest h hpmi hpv
      (show evt1.isNone = true by rw [hc.2]) ⟨hdest, hdests⟩
    rcases hlive src atask.dest
        ⟨hsrcl, hsrcs, hdest, hdests, hssend', hsvp⟩ with h3 | h3 | h3 | h3
    · omega
    · omega
    · exact hnv h3
    · rw [hnc] at h3; exact Bool.false_ne_true h3
  have hrets : ¬ (CRetiring st tr ∧
      (match (generalizing := false)
          tr with | .local_ d _ _ => d = src | .global _ => False)) := by
    rintro ⟨hc, hm⟩
    apply retiring_unstable crypto (addr := addr) codec cparams st tr hinv hc _ hstab'
    cases tr with
    | global g => exact hm
    | local_ d ctx l =>
      simp only at hm ⊢
      rw [hm]; exact ⟨hsrcl, hsrcs, hssend'⟩
  have hlleft : left = hsize - hvsize := by simp [left, hle]
  have hlleft' : left' = hsize - hvsize' := by simp [left', hle']
  show (_ : Nat) < _ ∨ _
  by_cases hll : hvsize' = hvsize
  swap
  ·
    left
    have : hvsize < hvsize' := lt_of_le_of_ne hge (Ne.symm hll)
    by_cases he : evt.isSome = true
    · simp only [he, ↓reduceIte]; split_ifs <;> simp only <;> omega
    · have he1 := hnone.resolve_left he
      simp only [he, he1, ↓reduceIte, Bool.false_eq_true]; split_ifs <;>
          simp only <;> omega
  have hveq : hvpart' = hvpart := by
    by_contra hne
    have := Partition.less _ _ hgrow (Ne.symm hne)
    omega
  have hsrceq : src' = src := by
    show SeqUtil.find (Partition.compl_ hvpart' hpart) =
        SeqUtil.find (Partition.compl_ hvpart hpart)
    rw [hveq]
  have hleq : left' = left := by rw [hlleft, hlleft', hll]
  rw [hleq]
  have hevt'eq :
      evt' = firstPendingVoteBetween crypto codec st'.sched.pendingm st'.nodes
      atask.dest src := by rw [hevt', hsrceq]
  have hevt1'eq :
      evt1' = firstPendingRetryBetween codec st'.sched.pendingm st'.nodes src
      atask.dest := by rw [hevt1', hsrceq]
  have hmiss :
      (Partition.compl_ (Partition.and_ hpart (voterPartition n voters'))
      hpart)[src]! = true := by
    show (Partition.compl_ hvpart' hpart)[src]! = true
    rw [hveq]; exact hsrcn
  have hrecv' :
      ∀ e, e ∈ pendingVotesBetween codec st.sched.pendingm atask.dest src →
      e ∈ pendingVotesBetween codec st'.sched.pendingm atask.dest src := by
    intro e he
    by_contra hin
    have :=
      tkERecvVote crypto (addr := addr) codec cparams st tr e atask.dest src h hretd hnodes
      hpmi hpv hspi he hin hdest hdests hdvp hsrcl hsrcs hssend' hnv hnc
    simp only at this
    rw [hdataS, hlen'] at this
    rw [this] at hmiss
    exact absurd hmiss (by simp)
  by_cases he : evt.isSome = true
  ·
    have hmem :
        evt.get! ∈ pendingVotesBetween codec st.sched.pendingm atask.dest src :=
      stepsFirstPendingVoteMem crypto codec _ _ _ _ _ (Option.some_get! _ he).symm
    have hstab : evt = evt' := by
      rw [hevt'eq]
      exact firstPendingVoteBetween_stable crypto (addr := addr) codec st tr
        atask.dest src hpmi hpv h hrets ⟨he, hrecv' _ hmem⟩
    right
    rw [← hstab]
    simp only [he, ↓reduceIte, and_self, and_true]
    intro hf
    have := tkERecvVoteAlt crypto (addr := addr) codec cparams st tr evt.get! atask.dest src h
      hretd hnodes hpmi
      hpv hspi hmem hf hdest hdests hdvp hsrcl hsrcs hssend' hnv hnc
    simp only at this
    rw [hdataS, hlen'] at this
    rw [this] at hmiss
    exact absurd hmiss (by simp)
  have he1 : evt1.isSome = true := by
    rcases hnone with h1 | h1
    · exact absurd h1 he
    · exact h1
  by_cases he' : evt'.isSome = true
  · left
    simp only [he, he', he1, ↓reduceIte, Bool.false_eq_true]
    omega
  have hmem1 : evt1.get! ∈ pendingRetriesBetween codec st.sched.pendingm
      src atask.dest :=
    stepsFirstPendingRetryMem codec _ _ _ _ _ (Option.some_get! _ he1).symm
  by_cases hin :
      evt1.get! ∈ pendingRetriesBetween codec st'.sched.pendingm src atask.dest
  · have hstab : evt1 = evt1' := by
      rw [hevt1'eq]
      exact firstPendingRetryBetween_stable crypto (addr := addr) codec st tr src atask.dest
        hpmi hpv h hdest hdests ⟨he1, hin⟩
    right
    rw [← hstab]
    simp only [he, he', he1, ↓reduceIte, Bool.false_eq_true, and_self, and_true]
    intro hf
    have :=
      tkERecvRetryAlt crypto (addr := addr) codec cparams st tr evt1.get! atask.dest src h
      hrets hnodes hpmi
      hpv hspi hmem1 hf hdest hdests hdvp hsrcl hsrcs hssend' hnv
    simp only at this
    rw [← hevt'eq] at this
    exact he' this
  · exfalso
    have :=
      receive_pending_retry crypto (addr := addr) codec cparams st tr evt1.get! atask.dest
      src h hrets hnodes
      hpmi hpv hspi hmem1 hin hdest hdests hdvp hsrcl hsrcs hssend' hnv
    simp only at this
    rw [← hevt'eq] at this
    exact he' this

theorem reachable_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (atask : AbstractEphemeralVote.Task)
    (st : EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.Nat_ (interpretExtra crypto)
      (interpretNode crypto) (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        EphemeralVoteImplementation.program
      (AbstractEphemeralVote.Fair (validator crypto codec) crypto codec)
      (AbstractEphemeralVote.ContextStep crypto.hash) atask st tr :=
  tkReachableTask crypto (addr := addr) codec cparams atask st tr h

theorem voterIDs_bound (size : NodeID) (voters : List (NodeID × Signature))
    (h : EphemeralVoteImplementation.checkCertificateVoterIDs size
        voters = true) : (EphemeralVoteImplementation.voterIDs voters).card ≤
      Partition.count (voterPartition size voters) := by
  rw [voterPartitionCount]
  apply Finset.card_le_card
  intro x hx
  have hx' := hx
  simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hx'
  obtain ⟨i, hi, rfl⟩ := hx'
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨(checkCertificateVoterIDsIff size voters).1 h i hi, hx⟩

theorem decodeVoteAnywaySome {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : (decodeVoteAnyway crypto codec msg sigs).isSome = true) :
    ∃ src dg d proof, codec.dec msg = some (.vote src dg proof) ∧
      sigs.length = 1 ∧ codec.dec dg = some (.rawDigest d) ∧
      decodeVoteAnyway crypto codec msg sigs =
        some { src := src, raw := voteRaw crypto codec dg d,
               val := rawValue codec (voteRaw crypto codec dg d),
               proof := proof } := by
  unfold decodeVoteAnyway at h ⊢
  cases hm : codec.dec msg with
  | none => simp [hm] at h
  | some m =>
    cases m with
    | rawVote => simp [hm] at h
    | retry => simp [hm] at h
    | rawDigest => simp [hm] at h
    | vote src data proof =>
      by_cases hs : sigs.length = 1
      · cases hv : codec.dec data with
        | none => simp [hm, hs, hv] at h
        | some m' =>
          cases m' with
          | vote => simp [hm, hs, hv] at h
          | retry => simp [hm, hs, hv] at h
          | rawVote => simp [hm, hs, hv] at h
          | rawDigest d =>
            by_cases hsig :
                EnumeratedNetwork.ValidSig crypto src data (sigs[0]'(by omega))
            · exact ⟨src, data, d, proof, rfl, hs, hv, by simp [hs, hv, hsig]⟩
            · simp [hm, hs, hv, hsig] at h
      · simp [hm, hs] at h

theorem newCertificateValid_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    AbstractEphemeralVote.NewCertificateValid codec (validator crypto codec)
      ast.extra.params.view ast.extra.priv := by
  intro ast id msg sigs hdec
  simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra,
    interpretPrivate,
    validator, voteNewCertificate, privateCheckCertificate] at hdec ⊢
  obtain ⟨src, dg, d, proof, hm, hs, hv, hd⟩ :=
      decodeVoteAnywaySome crypto codec msg sigs hdec
  simp only [hd, Option.get!_some, ne_eq, not_true_eq_false, ↓reduceIte]
  intro hlen
  set raw := voteRaw crypto codec dg d with hraw
  simp only [voteNewCertificateHelper] at hlen ⊢
  by_cases c1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      sigs.length = 1
  swap
  · rw [ite_eq_right c1] at hlen; simp at hlen
  rw [ite_eq_left c1] at hlen ⊢
  obtain ⟨c3, -⟩ := ite_ne_right_iff.1 (List.ne_nil_of_length_pos hlen)
  rw [ite_eq_left c3]
  obtain ⟨hsrcv, hsrc, hver, hsm, hpre⟩ := c3
  obtain ⟨v, hpv⟩ := Option.isSome_iff_exists.1 hpre
  have hrv : raw = codec.enc (.rawVote v) :=
    (digestOf_inj' crypto codec h1 (preimage_voteData _ _ _ _ _
      (h2.1 id ⟨c1.1, c1.2.1⟩).2.2.2.2.2.2.2.2.1 hpv)).symm
  have hdr : codec.dec raw = some (.rawVote v) := by
    rw [hrv]; exact stepsInv codec h1 _
  have hval : rawValue codec raw = v := by simp [rawValue, hdr]
  rw [hval]
  obtain ⟨_, _, _, _, _, _, _, hcoll, _⟩ := h2.1 id ⟨c1.1, c1.2.1⟩
  by_cases c2 : EphemeralVoteImplementation.digestOf crypto.hash codec raw ∈
      st.nodes[id]!.get!.voters
  · obtain ⟨hsub, hcnt, hvinv⟩ := hcoll _ c2
    simp only [c2, ↓reduceDIte] at hsm ⊢
    rw [Dafny.Map.get_eq_get! _ _ c2] at hsm ⊢
    refine ndDVerifyAppend codec _ _ _ raw _ src _ v hcnt ?_ ?_
        hsrc hver hsm hdr
    · intro hm'
      exact hsrcv ((Dafny.Map.mem_keys _ _).1 (hsub hm'))
    · intro i hi
      exact ⟨(hvinv i hi).1, (hvinv i hi).2⟩
  · simp only [c2, ↓reduceDIte] at hsm ⊢
    refine ndDVerifyAppend codec _ _ _ raw [] src _ v ?_ (by simp [
      EphemeralVoteImplementation.voterIDs]) (by simp) hsrc hver hsm hdr
    rw [voterPartitionCount]
    simp [EphemeralVoteImplementation.voterIDs]

theorem qyInterpAt {Nonce : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State)
    (id : Nat) (node : SNode) (hid : id < st.nodes.length)
    (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    id < ast.nodes.length ∧
      ast.nodes[id]! = some (interpretNodeHelper crypto codec st id node) := by
  intro ast
  refine
      ⟨by simp [ast, ProofBuilder.interpretStateExtra, stepsInterpLen, hid], ?_⟩
  simp only [ast, ProofBuilder.interpretStateExtra,
    stepsInterpAt crypto codec cparams st id hid, hn, Option.map_some]

theorem qyEnterViewOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node)
    (hsize : node.params.size = st.nodes.length) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    AbstractEphemeralVote.NowEnterViewOk (validator crypto codec) codec
      ast.nodes ast.extra.priv
      id evt (EphemeralVoteImplementation.checkEnterView codec node input) := by
  intro ast input unseal_
  obtain ⟨hl, ha⟩ := qyInterpAt crypto codec cparams st id node hid hn
  simp only [ast] at *
  simp only [AbstractEphemeralVote.nowEnterViewOkAt_old, ha, hl,
    Option.isSome_some, Option.get!_some, true_and, interpretNodeHelper]
  simp only [ProofBuilder.interpretStateExtra, interpretExtra, interpretPrivate,
      stepsInterpLen]
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  cases hv : node.vproof with
  | some vp => simp [EphemeralVoteImplementation.checkEnterView, hv]
  | none =>
    cases evt with
    | message msg sigs =>
      simp only [EphemeralVoteImplementation.checkEnterView, hv,
        Option.isNone_none, ↓reduceIte, input]
      cases hm : codec.dec msg with
      | none =>
        simp [EphemeralVoteImplementation.processNewVoteHelper2, hm,
          AbstractEphemeralVote.AcceptVoteHelper]
      | some m =>
        cases m with
        | rawVote => simp
                      [EphemeralVoteImplementation.processNewVoteHelper2, hm,
            AbstractEphemeralVote.AcceptVoteHelper, validator, decodeVoteAnyway]
        | retry => simp [EphemeralVoteImplementation.processNewVoteHelper2, hm,
            AbstractEphemeralVote.AcceptVoteHelper, validator, decodeVoteAnyway]
        | rawDigest => simp [EphemeralVoteImplementation.processNewVoteHelper2,
            hm, AbstractEphemeralVote.AcceptVoteHelper, validator,
            decodeVoteAnyway]
        | vote src data proof =>
          simp only [EphemeralVoteImplementation.processNewVoteHelper2, hm,
            AbstractEphemeralVote.AcceptVoteHelper, validator,
              decodeVoteAnyway, PrivateAccept,
            PrivateAcceptHelper, EphemeralVoteImplementation.processNewVote,
            EphemeralVoteImplementation.processNewVoteHelper, hpn,
              hv, hid, hsize]
          have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
          by_cases c1 : src ∈ node.votes
          · simp [c1]
          by_cases c2 : src ≥ st.nodes.length
          · simp [c1, c2]
          by_cases c3 : sigs.length = 1
          swap; · simp [c1, c2, c3]
          by_cases c5 : node.cert.isSome = true
          · simp [c1, c2, c3, c5]
          have c5' : node.cert = none := by simpa using c5
          cases proof with
          | none => simp [c1, c2, c3]
          | some pf =>
            cases hd : codec.dec data with
            | none => simp [c1, c2, c3, c5']
            | some m' =>
              cases m' with
              | vote => simp [c1, c2, c3, c5']
              | retry => simp [c1, c2, c3, c5']
              | rawVote => simp [c1, c2, c3, c5']
              | rawDigest val =>
                by_cases cv :
                    EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
                    st.sched.signed src data sigs[0]! () = true
                · have hvs : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
                    simp only [EnumeratedNetwork.verify, decide_eq_true_eq]
                        at cv; exact cv.1
                  have h0 : sigs[0]! = sigs[0]'(by omega) :=
                      getElem!_pos sigs 0 (by omega)
                  rw [h0] at cv hvs
                  have c2' : src < st.nodes.length := Nat.lt_of_not_le c2
                  have hsn' : (st.nodes[id]?.getD default).isSome = true := by
                    rw [List.getElem?_eq_getElem hid, Option.getD_some,
                      ← getElem!_pos st.nodes id hid, hn]; rfl
                  cases hu : unseal_ pf () with
                  | none =>
                    simp [c1, c2, c3, c5', cv, hu,
                          EphemeralBroadcastAPI.checkViewProof,
                      EphemeralVoteAPI.checkViewProof,
                        RuntimeLibrary.futureOptionBool]
                  | some v =>
                    simp [c1, c2, c3, c5', cv, hu, hvs, hsn', c2',
                      EphemeralBroadcastAPI.checkViewProof,
                      EphemeralVoteAPI.checkViewProof,
                        RuntimeLibrary.futureOptionBool]
                · have h0 : sigs[0]! = sigs[0]'(by omega) :=
                      getElem!_pos sigs 0 (by omega)
                  rw [h0] at cv
                  simp [c1, c2, c3, c5', cv]
    | _ => simp [EphemeralVoteImplementation.checkEnterView, hv,
        EphemeralVoteImplementation.processNewVoteHelper2]

theorem qyValid {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (h1 : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    (¬ (id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true ∧
          ast.nodes[id]!.get!.retired = true) →
      AbstractEphemeralVote.NowSendableMessageOk (validator crypto codec)
        codec ast.nodes ast.extra.priv id evt
          (EphemeralVoteImplementation.checkSendableMessage codec node input)) →
    AbstractEphemeralVote.CheckCertificateSecure ast.extra
      (EphemeralVoteImplementation.checkCertificate codec node input)
      (AbstractEphemeralVote.computeSend ast.nodes) →
    AbstractEphemeralVote.CheckCertificateCorrect
      (privateCheckCertificate crypto codec) ast →
    AbstractEphemeralVote.QueryValid ((validator crypto) codec) codec crypto.hash ast id evt
      (EphemeralVoteImplementation.interfaceHelper codec node input) := by
  intro ast input hS hSec hCorr
  have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [hpn] at hni
  have hdg := hni.2.2.2.2.2.2.2.2.1
  obtain ⟨hview, hsize, -⟩ := hni
  obtain ⟨hl, ha⟩ := qyInterpAt crypto codec cparams st id node hid hn
  have hev :=
      qyEnterViewOk crypto codec cparams st id node evt sign hid hn hsize
  refine ⟨⟨fun h2 => hS
    (fun ⟨a, b, c⟩ => h2 ⟨_, honestNode_iff_get!.2 ⟨a, b, rfl⟩, c⟩),
    hev, ?_, ?_, ?_, hSec, hCorr, ?_, privateAccept_equivalence crypto codec,
    newCertificateValid_ok crypto (addr := addr) codec cparams st h1 hinv,
    privateCheckCertificate_decodes crypto codec _⟩,
    EphemeralVoteImplementation.sendDigestOf_ok (stepsInv codec h1) hdg⟩
  · intro hc; exact absurd ⟨_, honestNode_iff_get!.2 ⟨hl, by rw [ha]; rfl, rfl⟩⟩
        hc
  · intro n hn'
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn'
    simp only [ast] at ha ⊢
    rw [ha]
    simp only [Option.get!_some, interpretNodeHelper,
      EphemeralVoteImplementation.interfaceHelper,
        EphemeralVoteImplementation.getCertificate,
      EphemeralVoteImplementation.getViewProof]
    refine ⟨?_, ?_⟩
    · cases hc : node.cert with
      | none => rfl
      | some c => simp [hview]
    · have key : ∀ x : Option (ViewProof × ViewValue × Option ValueCertificate),
          (match x with | some v => some v.1 | none => none) =
            if x.isSome = true then some x.get!.1 else none := by
        intro x; cases x <;> rfl
      exact key _
  · simp only [EphemeralVoteImplementation.interfaceHelper,
        EphemeralVoteImplementation.getCertificate,
      EphemeralVoteImplementation.hasCertificate]
    cases node.cert <;> rfl
  · intro cert
    simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra,
      interpretPrivate,
      validator, privateCheckCertificate,
      EphemeralVoteImplementation.interfaceHelper,
        EphemeralVoteImplementation.checkCertificate,
      EphemeralVoteImplementation.checkCertificateHelper, hview, hsize, input]
    split_ifs <;> rfl

theorem qyProcessSome (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : SNode) (verify : Verifier) (hash : Runtime.Hasher) (evt : Event)
    (pfcheck : EphemeralVoteAPI.CheckViewProofQ)
    (h : (EphemeralVoteImplementation.processNewVote codec node verify hash evt
        pfcheck).isSome = true) :
    ∃ msg sigs src data proof val, evt = .message msg sigs ∧
      codec.dec msg = some (.vote src data proof) ∧ src ∉ node.votes ∧
      src < node.params.size ∧ sigs.length = 1 ∧
        ¬ (node.vproof = none ∧ proof = none) ∧
      codec.dec data = some (.rawDigest val) ∧
        verify src data sigs[0]! () = true ∧
      (node.vproof = none → pfcheck proof.get! () = true) ∧
      EphemeralVoteImplementation.processNewVote codec node verify hash evt
          pfcheck =
        some ((EphemeralVoteImplementation.preimage hash codec node data).getD
              none,
            (if hd : data ∈ node.voters then node.voters.get data hd else []) ++
            [(src, sigs[0]!)], Quorum.supermajority node.params.size ((if hd :
              data ∈ node.voters then node.voters.get data hd else []) ++
              [(src, sigs[0]!)]).length && node.cert.isNone &&
              node.vproof.isSome &&
              (EphemeralVoteImplementation.preimage hash codec node
                data).isSome, proof,
            if node.vproof.isSome then node.vproof.get!.1 else proof.get!) := by
  simp only [EphemeralVoteImplementation.processNewVote,
    EphemeralVoteImplementation.processNewVoteHelper] at h ⊢
  cases evt with
  | message msg sigs =>
    cases hm : codec.dec msg with
    | none => simp [hm] at h
    | some m =>
      cases m with
      | rawVote => simp [hm] at h
      | retry => simp [hm] at h
      | rawDigest => simp [hm] at h
      | vote src data proof =>
        simp only [hm] at h ⊢
        by_cases c1 : src ∈ node.votes
        · simp [c1] at h
        by_cases c2 : src ≥ node.params.size
        · simp [c1, c2] at h
        by_cases c3 : sigs.length = 1
        swap; · simp [c1, c2, c3] at h
        by_cases c4 : node.vproof = none ∧ proof = none
        · simp [c1, c2, c3, c4.1, c4.2] at h
        have c4' : (node.vproof.isNone && proof.isNone) = false := by
          cases hv : node.vproof <;> cases hp : proof <;> simp_all
        by_cases c5 : node.cert.isSome = true
        · simp [c1, c2, c3, c4', c5] at h
        have c5' : node.cert.isSome = false := by simpa using c5
        cases hd : codec.dec data with
        | none => simp [c1, c2, c3, c4', c5', hd] at h
        | some m' =>
          cases m' with
          | vote => simp [c1, c2, c3, c4', c5', hd] at h
          | retry => simp [c1, c2, c3, c4', c5', hd] at h
          | rawVote => simp [c1, c2, c3, c4', c5', hd] at h
          | rawDigest val =>
            simp only [c1, c2, c3, c4', c5', hd, ↓reduceIte, ne_eq,
              not_true_eq_false, Bool.false_eq_true] at h ⊢
            by_cases hok : (verify src data sigs[0]! () &&
                (if node.vproof.isSome = true then RuntimeLibrary.futureTrue
                  else pfcheck proof.get!) ()) = true
            · simp only [hok, ↓reduceIte] at h ⊢
              refine ⟨msg, sigs, src, data, proof, val, rfl, hm, c1,
                Nat.lt_of_not_le c2, c3, c4, hd, ?_, ?_, rfl⟩
              · simp only [Bool.and_eq_true] at hok; exact hok.1
              · intro hv; simp only [Bool.and_eq_true, hv, Option.isSome_none]
                    at hok
                simpa using hok.2
            · simp only [hok, Bool.false_eq_true, ↓reduceIte,
                  Option.isSome_none] at h
  | _ => simp at h

theorem qyDecodeEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (msg : Runtime.Message) (sigs : List Signature) (src : NodeID)
    (data : Runtime.Message) (proof : Option ViewProof) (val : Runtime.Message)
    (hm : codec.dec msg = some (.vote src data proof)) (hs : sigs.length = 1)
    (hd : codec.dec data = some (.rawDigest val))
    (hv : EnumeratedNetwork.ValidSig crypto src data sigs[0]!) :
    decodeVoteAnyway crypto codec msg sigs =
      some { src := src, raw := voteRaw crypto codec data val,
             val := rawValue codec (voteRaw crypto codec data val),
             proof := proof } := by
  rw [getElem!_pos sigs 0 (by omega)] at hv
  simp [decodeVoteAnyway, hm, hs, hd, hv]

theorem qyVlistFacts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (id : Nat) (node : SNode) (data : Runtime.Message) (src : NodeID)
    (sig : Signature) (raw : Runtime.Message)
    (hdig : EphemeralVoteImplementation.digestOf crypto.hash codec raw = data)
    (hni : NodeInvar crypto addr codec st id node) (hsrc : src ∉ node.votes)
    (hsl : src < st.nodes.length)
    (hver : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      src data sig () = true) :
    let vlist := if h : data ∈ node.voters then node.voters.get data h else []
    Partition.count (voterPartition st.nodes.length (vlist ++ [(src, sig)])) =
                                                                             vlist.length + 1 ∧
    AllVotersVerified crypto codec st
      { votedata := raw, voters := vlist ++ [(src, sig)] } ∧
    (vlist ≠ [] → node.votes.size ≠ 0) := by
  intro vlist
  obtain ⟨-, -, -, -, -, -, -, hcoll, -⟩ := hni
  have key :
      Partition.count (voterPartition st.nodes.length vlist) = vlist.length ∧
      EphemeralVoteImplementation.voterIDs vlist ⊆ node.votes.keys ∧
      NodeVotersInvar crypto st data vlist := by
    by_cases hd : data ∈ node.voters
    · have := hcoll data hd
      simp only [vlist, hd, dite_true, Dafny.Map.get_eq_get! _ _ hd]
      exact ⟨this.2.1, this.1, this.2.2⟩
    · simp only [vlist, hd, dite_false]
      refine ⟨?_, ?_, fun i hi => absurd hi (by simp)⟩
      · rw [voterPartitionCount]; simp [EphemeralVoteImplementation.voterIDs]
      · intro x hx; simp [EphemeralVoteImplementation.voterIDs] at hx
  obtain ⟨hcnt, hsub, hvinv⟩ := key
  have hsrcv : src ∉ EphemeralVoteImplementation.voterIDs vlist := fun hm =>
    hsrc ((Dafny.Map.mem_keys _ _).1 (hsub hm))
  refine ⟨?_, ?_, ?_⟩
  · rw [increment_voterPartition _ vlist src sig hsrcv hsl, hcnt]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < vlist.length
    · have := (hvinv i hil).1
      simp only [hdig] at this ⊢
      rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil]
      rw [getElem!_pos vlist i hil] at this
      exact this
    · simp only [hdig]
      rw [getElem!_pos _ i (by simp; omega),
          List.getElem_append_right (by omega)]
      simpa [show i - vlist.length = 0 by omega] using hver
  · intro hne
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hmem : x.1 ∈ EphemeralVoteImplementation.voterIDs vlist := by
      simp only [EphemeralVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
      exact ⟨0, by rw [hx]; simp, by rw [hx]; simp⟩
    have := hsub hmem
    rw [Dafny.Map.size_eq_card_keys]
    exact Finset.card_ne_zero.2 ⟨_, this⟩

theorem qySeqHonest {T : Type} (l : List (Option T)) :
    AbstractEphemeralVote.seqHonest l = EnumeratedNetwork.honestNodes l := rfl

theorem qySendableOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (h1 : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hctx : CtxOk crypto codec st) (hnret : ¬ RetiredOf crypto codec st id node)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    AbstractEphemeralVote.NowSendableMessageOk (validator crypto codec)
      codec ast.nodes ast.extra.priv id evt
        (EphemeralVoteImplementation.checkSendableMessage codec
          node input) := by
  intro ast input pfcheck
  have hsp : SendProofInvar st.nodes := hctx.1
  have hsv : SignedVotesInvar st := hctx.2.1
  have hso : sendOf crypto codec st id node = node.send := by
    cases hs : node.send with
    | some v => simp [sendOf, hs]
    | none =>
      unfold sendOf
      rw [ite_eq_right (by rw [hs]; simp)]
      cases hc : chooseVote crypto codec (signedBy st id) id with
      | none => rfl
      | some w => exact absurd ⟨by simp [hs], by simp [hc]⟩ hnret
  have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [hpn] at hni
  have hni' := hni
  obtain ⟨hview, hsize, -, hvp0, -⟩ := hni'
  obtain ⟨hl, ha⟩ := qyInterpAt crypto codec cparams st id node hid hn
  have hlen : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, stepsInterpLen]
  have hpriv :
      ast.extra.priv = { nodes := st.nodes, signed := st.sched.signed } := rfl
  simp only [AbstractEphemeralVote.nowSendableMessageOkAt_old]
  rw [ha]
  simp only [hlen, hpriv, Option.isSome_some, Option.get!_some, true_and,
    interpretNodeHelper, hso]
  set send := AbstractEphemeralVote.computeSend ast.nodes with hsend
  have fwd : (EphemeralVoteImplementation.checkSendableMessage codec node input
      pfcheck).isSome =
      true → ∃ msg sigs src data proof val pv, evt = .message msg sigs ∧
        codec.dec msg = some (.vote src data proof) ∧ src ∉ node.votes ∧
        src < st.nodes.length ∧ sigs.length = 1 ∧
          ¬ (node.vproof = none ∧ proof = none) ∧
        codec.dec data = some (.rawDigest val) ∧
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed src
          data sigs[0]! () = true ∧
        (node.vproof = none → pfcheck proof.get! () = true) ∧
        Quorum.supermajority st.nodes.length
          ((if hd :
              data ∈ node.voters then node.voters.get data hd else []).length +
              1) = true ∧
        node.cert = none ∧ node.vproof.isSome = true ∧
        EphemeralVoteImplementation.preimage crypto.hash codec node data =
          some pv ∧
        EphemeralVoteImplementation.checkSendableMessage codec node
          input pfcheck =
          some (pv, if node.vproof.isSome then node.vproof.get!.1 else proof.get!,
            { view := node.params.view, votedata := codec.enc (.rawVote pv),
              voters := (if hd :
                data ∈ node.voters then node.voters.get data hd else []) ++
                [(src, sigs[0]!)] }) := by
    intro hc
    have hc' := hc
    simp only [EphemeralVoteImplementation.checkSendableMessage] at hc'
    have hres : (EphemeralVoteImplementation.processNewVote codec node
        input.sys.verify input.sys.hash input.evt pfcheck).isSome = true := by
      by_contra hno
      simp [hno] at hc'
    obtain ⟨msg, sigs, src, data, proof, val, hevt, hm, c1, c2, c3, c4, hd,
        hv, hpf, heq⟩ :=
      qyProcessSome codec node input.sys.verify input.sys.hash input.evt
        pfcheck hres
    simp only [input] at hevt
    subst hevt
    simp only [EphemeralVoteImplementation.checkSendableMessage, heq] at hc ⊢
    simp only [input] at hc ⊢
    rw [hsize] at c2
    by_cases hq : (Quorum.supermajority node.params.size
        ((if hd : data ∈ node.voters then node.voters.get data hd else []) ++
          [(src, sigs[0]!)]).length && node.cert.isNone &&
          node.vproof.isSome &&
          (EphemeralVoteImplementation.preimage crypto.hash codec node
            data).isSome) = true
    · have hq' := hq
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hq'
      obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.1 hq'.2
      have hq0 := hq'
      rw [hsize, List.length_append, List.length_singleton] at hq'
      refine ⟨msg, sigs, src, data, proof, val, pv, rfl, hm, c1, c2, c3, c4, hd,
        hv, hpf, hq'.1.1.1, hq'.1.1.2, hq'.1.2, hpv, ?_⟩
      rw [ite_eq_left (by simp_all)]
      simp [hpv]
    · simp [] at hc
      exact absurd (by simp_all) hq
  have cert_of : ∀ (src : NodeID) (data : Runtime.Message) (sig : Signature)
      (pv : ViewValue), src ∉ node.votes → src < st.nodes.length →
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        src data sig () = true →
      Quorum.supermajority st.nodes.length
        ((if hd :
            data ∈ node.voters then node.voters.get data hd else []).length +
            1) = true →
      EphemeralVoteImplementation.preimage crypto.hash codec node data =
        some pv →
      send.isSome = true ∧ pv = send.get! := by
    intro src data sig pv c1 c2 hv hsm hpv
    have hvd := (EphemeralVoteImplementation.voteData_eq_digestOf
        (stepsInv codec h1) _).symm.trans
        (preimage_voteData _ _ _ _ _ hni.2.2.2.2.2.2.2.2.1 hpv)
    obtain ⟨hcnt, hall, -⟩ :=
        qyVlistFacts crypto (addr := addr) codec st id node data src sig
          (codec.enc (.rawVote pv)) hvd hni c1 c2 hv
    have := certificate_matches_global_send crypto (addr := addr) codec cparams st
      { votedata := codec.enc (.rawVote pv),
        voters :=
          (if hd : data ∈ node.voters then node.voters.get data hd else []) ++
          [(src, sig)] } h1 hinv hsv (by rw [hcnt]; exact hsm) hall
    simp only [stepsInv codec h1, Option.get!_some] at this
    exact ⟨this.2.2.1, this.2.2.2⟩
  refine ⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc => ?_⟩
  · obtain ⟨msg, sigs, src, data, proof, val, pv, hevt, hm, c1, c2, c3, c4, hd,
      hv, hpf, hsm, hcert, hvs, hpv, heq⟩ := fwd hc
    subst hevt
    obtain ⟨hss, hval⟩ := cert_of src data sigs[0]! pv c1 c2 hv hsm hpv
    have hvs' : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
      simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv; exact hv.1
    have hdec :=
        qyDecodeEq crypto codec msg sigs src data proof val hm c3 hd hvs'
    obtain ⟨hr, hrv, hdig⟩ := voteRaw_of_voteData crypto codec h1
      (preimage_voteData _ _ _ _ _ hni.2.2.2.2.2.2.2.2.1 hpv) hd
    refine ⟨hid, ?_⟩
    simp only [AbstractEphemeralVote.AcceptCertificateHelper,
      AbstractEphemeralVote.AcceptVoteHelper,
      validator, PrivateAccept, PrivateAcceptHelper, voteNewCertificate,
        voteNewCertificateHelper,
      hdec, hm, Option.isSome_some, Option.get!_some, hpn, hsn, hid,
        hcert, hvs, hss, hdig, hrv]
    have hres : (EphemeralVoteImplementation.processNewVote codec node
        (EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
        crypto.hash (.message msg sigs) pfcheck).isSome = true := by
      by_contra hno
      simp [EphemeralVoteImplementation.checkSendableMessage, input, hno] at hc
    have hvn : node.vproof.isNone = false := by simpa using hvs
    have hv' := hv
    rw [getElem!_pos sigs 0 (by omega)] at hv'
    simp [hres, hvn, c1, c2, c3, hv', hsm, hval, qySeqHonest, hpv]
  · obtain ⟨-, hc⟩ := hc
    cases evt with
    | message msg sigs =>
      simp only [AbstractEphemeralVote.AcceptCertificateHelper,
        AbstractEphemeralVote.AcceptVoteHelper, validator, PrivateAccept,
          PrivateAcceptHelper,
        voteNewCertificate] at hc
      obtain ⟨hss, ⟨hdm, ⟨_, _, hacc⟩, hdecs, hsrc, hpfc⟩, hvs, hrecv,
          hnew, hval⟩ := hc
      rw [hpn] at hacc
      obtain ⟨msg', sigs', src, data, proof, val, hevt, hm, c1, c2, c3, c4, hd,
          hv, hpf, heq⟩ := qyProcessSome codec node _ _ _ pfcheck hacc
      cases hevt
      have hvs' : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
        simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv; exact hv.1
      have hdec :=
          qyDecodeEq crypto codec msg sigs src data proof val hm c3 hd hvs'
      simp only [hdec, Option.get!_some] at hnew
      simp only [voteNewCertificateHelper, hpn, hid, hsn, c3, and_self,
        ↓reduceIte] at hnew
      obtain ⟨hc2, -⟩ := ite_ne_right_iff.1 (List.ne_nil_of_length_pos hnew)
      obtain ⟨_, _, _, hsm, hpre⟩ := hc2
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hpre
      have hraw : voteRaw crypto codec data val = codec.enc (.rawVote v') :=
        (digestOf_inj' crypto codec h1 (preimage_voteData _ _ _ _ _
          hni.2.2.2.2.2.2.2.2.1 hv')).symm
      have hdig := digestOf_voteRaw crypto codec h1 hraw
      simp only [hdig] at hsm hpre
      have hcert : node.cert = none := by
        cases hcn : node.cert with
        | none => rfl
        | some c => simp [hcn] at hrecv
      simp only [EphemeralVoteImplementation.checkSendableMessage, input,
        heq, hsize, hcert, List.length_append, List.length_singleton, hsm, hpre]
      simp [hvs]
    | _ => exact hc.elim
  · obtain ⟨msg, sigs, src, data, proof, val, pv, hevt, hm, c1, c2, c3, c4, hd,
      hv, hpf, hsm, hcert, -, hpv, heq⟩ := fwd hc
    subst hevt
    obtain ⟨-, hval⟩ := cert_of src data sigs[0]! pv c1 c2 hv hsm hpv
    have hvs' : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
      simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv; exact hv.1
    have hdec :=
        qyDecodeEq crypto codec msg sigs src data proof val hm c3 hd hvs'
    rw [heq]
    simp only [Option.get!_some, validator, hdec]
    exact ⟨hval, trivial⟩

theorem qyNextNode {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State)
    (tr : EphemeralNetwork.Transition Nonce) (id : Nat)
    (hcs : SendCtxStep crypto.hash st tr)
    (h1 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec) st tr
    Invar crypto addr codec cparams st' ∧ id < st'.nodes.length ∧
      st'.nodes[id]! = some st'.nodes[id]!.get! ∧
      EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hs : st'.nodes[id]!.isSome = st.nodes[id]!.isSome :=
      next_is_some crypto (addr := addr) codec st tr id
  refine ⟨reachable_invar crypto (addr := addr) codec cparams st tr h1 h3 hcs,
    by rw [hlen]; exact h4.1, ?_,
    (next_honest crypto (addr := addr) codec st tr).1⟩
  rw [h4.2] at hs
  cases hc : st'.nodes[id]! with
  | none => rw [hc] at hs; simp at hs
  | some n => rfl

theorem qyCountIntersect (a b : List Bool) (h : a.length = b.length)
    (hc : Partition.count a + Partition.count b > a.length) :
    ∃ i, i < a.length ∧ a[i]! = true ∧ b[i]! = true := by
  induction a generalizing b with
  | nil => simp [Partition.count_nil] at hc; have := Partition.count_spec b;
                                              simp at h; omega
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [Partition.count_cons, List.length_cons] at hc
      by_cases hxy : x = true ∧ y = true
      · exact ⟨0, by simp, by simp [hxy.1], by simp [hxy.2]⟩
      · obtain ⟨i, hi, ha, hb⟩ := ih b h (by
          have := Partition.count_spec a; have := Partition.count_spec b
          cases x <;> cases y <;> simp_all <;> omega)
        exact ⟨i + 1, by simp; omega, by simpa using ha, by simpa using hb⟩

theorem qyHonestVoter (nodes : List (Option SNode))
    (voters : List (NodeID × Signature)) (hh : Quorum.supermajority nodes.length
      (Partition.count (AbstractEphemeralVote.seqHonest nodes)) = true)
    (hv : Quorum.supermajority nodes.length
      (EphemeralVoteImplementation.voterIDs voters).card = true)
    (hids : EphemeralVoteImplementation.checkCertificateVoterIDs nodes.length
        voters = true) :
    ∃ j, j < voters.length ∧ voters[j]!.1 < nodes.length ∧
      nodes[voters[j]!.1]!.isSome = true := by
  have hb := voterIDs_bound nodes.length voters hids
  have hl : (AbstractEphemeralVote.seqHonest nodes).length =
      (voterPartition nodes.length voters).length := by
    simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes, voterPartition]
  simp only [Quorum.supermajority, decide_eq_true_eq] at hh hv
  obtain ⟨i, hi, ha, hb'⟩ := qyCountIntersect _ _ hl (by
    have : (AbstractEphemeralVote.seqHonest nodes).length = nodes.length := by
      simp [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes]
    omega)
  have hil : i < nodes.length := by
    simpa [AbstractEphemeralVote.seqHonest, EnumeratedNetwork.honestNodes] using hi
  rw [stepsVoterPartitionAt _ _ _ hil] at hb'
  rw [stepsSeqHonestAt _ _ hil] at ha
  simp only [decide_eq_true_eq, EphemeralVoteImplementation.voterIDs,
      Dafny.Set.mem_ofFn] at hb'
  obtain ⟨j, hj, hji⟩ := hb'
  exact ⟨j, hj, by rw [hji]; exact hil, by rw [hji]; exact ha⟩

theorem qyVerifyCertificateSome
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (verify : Verifier) (hash : Runtime.Hasher) (n : Nat)
    (cert : EphemeralVoteImplementation.Certificate)
    (h : (EphemeralVoteImplementation.verifyCertificate codec verify hash n cert
        ()).isSome = true) : Quorum.supermajority n
      (EphemeralVoteImplementation.voterIDs cert.voters).card = true ∧
    EphemeralVoteImplementation.checkCertificateVoterIDs n cert.voters = true ∧
    (∀ i, i < cert.voters.length → verify cert.voters[i]!.1
      (EphemeralVoteImplementation.digestOf hash codec cert.votedata)
      cert.voters[i]!.2 () = true) := by
  simp only [EphemeralVoteImplementation.verifyCertificate] at h
  by_cases c1 : Quorum.supermajority n
      (EphemeralVoteImplementation.voterIDs cert.voters).card = true
  swap; · simp [c1, RuntimeLibrary.futureNone] at h
  by_cases c2 :
      EphemeralVoteImplementation.checkCertificateVoterIDs n cert.voters = true
  swap; · simp [c1, c2, RuntimeLibrary.futureNone] at h
  refine ⟨c1, c2, fun i hi => ?_⟩
  simp only [c1, c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  revert h
  cases hd : codec.dec cert.votedata with
  | none => simp [RuntimeLibrary.futureNone]
  | some m =>
    cases m with
    | rawVote val =>
      intro h
      simp only at h
      split_ifs at h with hall
      · rw [ndDFutureAllTrueIff] at hall
        have hi' : i <
            (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec verify hash
            cert).length := by
          simpa [EphemeralVoteImplementation.asyncVerifyCertificateSigs]
              using hi
        have := hall i hi'
        have he : (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec
            verify hash cert)[i] =
            verify cert.voters[i].1
            (EphemeralVoteImplementation.digestOf hash codec cert.votedata)
            cert.voters[i].2 := by
          simp [EphemeralVoteImplementation.asyncVerifyCertificateSigs]
        rw [he] at this
        rw [getElem!_pos _ i hi]
        exact this
      · simp [RuntimeLibrary.futureNone] at h
    | _ => simp [RuntimeLibrary.futureNone]

theorem qyInterfaceKeyed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (sign : Signer LazySignature) (evt : Event)
    (hdir : node.params.dir.dir = (crypto.directory addr))
    (hsz : node.params.size = honest.length) :
    EphemeralVoteImplementation.interface codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verifyKey crypto honest signed, hash := crypto.hash },
          evt := evt } =
      EphemeralVoteImplementation.interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed, hash := crypto.hash },
          evt := evt } := by
  simp only [EphemeralVoteImplementation.interface, ProgramQuery.Input.atNodes,
    ProgramQuery.Cryptography.atNodes]
  rw [EnumeratedNetwork.verifier_verifyKey crypto _ _ _ hdir.symm hsz]
  exact interfaceHelper_nodeVerify crypto codec node _ _ sign evt hsz.le

theorem reachable_query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : NodeID) (evt : Event)
    (h1 : ParamsFull cparams) (h2 : Codec.Invertible codec)
    (h3 : ProofBuilder.Params.DirectoryAt EphemeralVoteAPI.Parameters.dir
      (crypto.directory addr) cparams) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      (refinement crypto addr).refst
      (refinement crypto addr).refn EphemeralVoteImplementation.program
      (AbstractEphemeralVote.QueryValid (validator crypto codec) codec crypto.hash)
        EphemeralVoteImplementation.interface st id evt := by
  intro hinit
  obtain ⟨⟨hsched, hnodes⟩, hid, hsn⟩ := hinit
  have hinv := ((reachable_state crypto (addr := addr) codec cparams st h2 h1 h3).2
        ⟨hsched, hnodes⟩).1.1
  have hn0 := invInitNodeAt cparams st.nodes hnodes
  have hn : st.nodes[id]! = some st.nodes[id]!.get! := by
    cases hc : st.nodes[id]! with
    | none => rw [hc] at hsn; simp at hsn
    | some n => rfl
  have hget : st.nodes[id]!.get hsn = st.nodes[id]!.get! := by
    rw [Option.get_eq_get!]
  have hsignedE : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsched.2.1
  have hinitAt : ∀ i : Nat, st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send = none ∧ st.nodes[i]!.get!.cert = none := by
    intro i hi
    rw [(hn0 i).2.2 hi]
    exact ⟨rfl, rfl⟩
  have hsp : SendProofInvar st.nodes := by
    intro i ⟨_, hi⟩ hs
    rw [(hinitAt i hi).1] at hs; simp at hs
  have hch : ∀ i, chooseVote crypto codec (signedBy st i) i = none := by
    intro i; simp [chooseVote, signedBy, hsignedE]
  have hctx : CtxOk crypto codec st := ⟨hsp, fun e1 e2 ⟨h, _⟩ => by rw [hsignedE] at h; simp at h,
    fun i _ hr => by have := hr.2; rw [hch] at this; simp at this,
    fun i ⟨_, hi⟩ data hd hid hsm hpre => by
      rw [(hn0 i).2.2 hi] at hd
      exact absurd hd (Dafny.Map.not_mem_empty _)⟩
  have hnr : ¬ RetiredOf crypto codec st id st.nodes[id]!.get! := fun hr => by
    have := hr.2; rw [hch] at this; simp at this
  simp only [hget, EnumeratedNetwork.procedures]
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [qyInterfaceKeyed crypto (addr := addr) codec _ _ _ _ _ hni.2.2.2.2.2.2.2.2.2
    (by rw [hni.2.1]; simp [EnumeratedNetwork.honestNodes])]
  apply qyValid crypto (addr := addr) codec cparams st id _ evt _ h2 hinv hid hn
  · intro _
    exact qySendableOk crypto (addr := addr) codec cparams st id _ evt _ h2 hinv
        hctx hnr hid hn
  · intro cert hc
    exfalso
    simp only [EphemeralVoteImplementation.checkCertificate,
      EphemeralVoteImplementation.checkCertificateHelper] at hc
    split_ifs at hc
    · simp [RuntimeLibrary.futureNone] at hc
    obtain ⟨hsm, hids, hall⟩ := qyVerifyCertificateSome codec _ _ _ _ hc
    have hsize := (hinv.1 id ⟨hid, hsn⟩).2.1
    simp only at hsm hids hall
    rw [hsize] at hsm hids
    obtain ⟨j, hj, hjl, hjs⟩ :=
        qyHonestVoter st.nodes cert.voters hinv.2.2.2 hsm hids
    have := hall j hj
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at this
    have hmem := this.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hjl, by
      rw [← qySeqHonest, stepsSeqHonestAt _ _ hjl]; exact hjs⟩
    rw [hsignedE] at hmem
    simp at hmem
  · rw [AbstractEphemeralVote.checkCertificateCorrect_iff]
    intro i ⟨hil, his, hrec⟩
    exfalso
    have hil' : i < st.nodes.length := by
      simpa [ProofBuilder.interpretStateExtra, stepsInterpLen] using hil
    have hsi : st.nodes[i]!.isSome = true := by
      have := (interp_nodesAt crypto codec cparams st i).1
      simp only [ProofBuilder.interpretStateExtra] at his
      rwa [this] at his
    have hni : st.nodes[i]! = some st.nodes[i]!.get! := by
      cases hc : st.nodes[i]! with
      | none => rw [hc] at hsi; simp at hsi
      | some n => rfl
    obtain ⟨-, ha⟩ := qyInterpAt crypto codec cparams st i _ hil' hni
    simp only [ProofBuilder.interpretStateExtra] at hrec ha
    rw [ha] at hrec
    simp only [Option.get!_some, interpretNodeHelper, (hinitAt i hsi).2,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrec

theorem voterPartition_i_ds_bound (size : NodeID)
    (voters : List (NodeID × Signature)) :
    Partition.count (voterPartition size voters) ≤
      (EphemeralVoteImplementation.voterIDs voters).card := by
  rw [voterPartitionCount]
  apply Finset.card_le_card
  intro x hx
  exact (Finset.mem_filter.1 hx).2

theorem reachable_query_next_sendable_message {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h5 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st
      let input : NodeRuntime.QueryInput LazySignature :=
          { sys := { sign := EnumeratedNetwork.sign,
                     verify := EnumeratedNetwork.verify crypto honest st.sched.signed, hash := crypto.hash },
            evt := evt }
      let qy := EphemeralVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input

      AbstractEphemeralVote.QueryValid ((validator crypto) codec)
          codec crypto.hash ast id evt qy)
    (h6 : CtxOk crypto codec
        (EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec) st
        tr))
    (h7 :
      let st' :=
        EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec) st
        tr
      id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
        ¬ RetiredOf crypto codec st' id st'.nodes[id]!.get!) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'
    let input' : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := EnumeratedNetwork.sign,
                   verify := EnumeratedNetwork.verify crypto honest st'.sched.signed, hash := crypto.hash },
          evt := evt }
    let qy' := EphemeralVoteImplementation.interfaceHelper codec
        st'.nodes[id]!.get! input'

    AbstractEphemeralVote.NowSendableMessageOk (validator crypto codec)
      codec ast'.nodes ast'.extra.priv id evt qy'.nowSendableMessage := by
  intro honest st' ast' input' qy'
  obtain ⟨hinv', hl', hn', hh⟩ :=
      qyNextNode crypto (addr := addr) codec cparams st tr id hcs h2 h3 h4
  replace hh : EnumeratedNetwork.honestNodes st'.nodes = honest := hh
  replace hinv' : Invar crypto addr codec cparams st' := hinv'
  replace hl' : id < st'.nodes.length := hl'
  replace hn' : st'.nodes[id]! = some st'.nodes[id]!.get! := hn'
  have := qySendableOk crypto (addr := addr) codec cparams st' id st'.nodes[id]!.get! evt
    EnumeratedNetwork.sign h2 hinv' h6 h7.2.2 hl' hn'
  rw [hh] at this
  simpa [qy', input', EphemeralVoteImplementation.interfaceHelper] using this

theorem reachable_query_next_enter_view {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce)
    (hcs : SendCtxStep crypto.hash st tr)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h5 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st
      let input : NodeRuntime.QueryInput LazySignature :=
          { sys := { sign := EnumeratedNetwork.sign,
                     verify := EnumeratedNetwork.verify crypto honest st.sched.signed, hash := crypto.hash },
            evt := evt }
      let qy := EphemeralVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input

      AbstractEphemeralVote.QueryValid ((validator crypto) codec) codec crypto.hash
          ast id evt qy) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'
    let input' : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := EnumeratedNetwork.sign,
                   verify := EnumeratedNetwork.verify crypto honest st'.sched.signed, hash := crypto.hash },
          evt := evt }
    let qy' := EphemeralVoteImplementation.interfaceHelper codec
        st'.nodes[id]!.get! input'

    AbstractEphemeralVote.NowEnterViewOk (validator crypto codec)
      codec ast'.nodes ast'.extra.priv id evt qy'.nowEnterView := by
  intro honest st' ast' input' qy'
  obtain ⟨hinv', hl', hn', hh⟩ :=
      qyNextNode crypto (addr := addr) codec cparams st tr id hcs h2 h3 h4
  replace hh : EnumeratedNetwork.honestNodes st'.nodes = honest := hh
  replace hinv' : Invar crypto addr codec cparams st' := hinv'
  replace hl' : id < st'.nodes.length := hl'
  replace hn' : st'.nodes[id]! = some st'.nodes[id]!.get! := hn'
  have hsn : st'.nodes[id]!.isSome = true := by rw [hn']; rfl
  have hsize := (hinv'.1 id ⟨hl', hsn⟩).2.1
  have := qyEnterViewOk crypto codec cparams st' id st'.nodes[id]!.get! evt
    EnumeratedNetwork.sign hl' hn' hsize
  rw [hh] at this
  simpa [qy', input', EphemeralVoteImplementation.interfaceHelper] using this

theorem qcHandleNewCert
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer EphemeralVoteAPI.Context
        LazySignature) (h0 : node.cert = none) (h :
        (EphemeralVoteImplementation.handleHelper codec node rt).1.cert.isSome =
        true) :
    ∃ emsg esigs src data proof val pv, rt.evt = .message emsg esigs ∧
      codec.dec emsg = some (.vote src data proof) ∧ src ∉ node.votes ∧
      src < node.params.size ∧ esigs.length = 1 ∧
        codec.dec data = some (.rawDigest val) ∧
      EphemeralVoteImplementation.preimage rt.sys.hash codec node data =
        some pv ∧
      rt.sys.verify src data esigs[0]! () = true ∧
      Quorum.supermajority node.params.size
        ((if hd : data ∈ node.voters then node.voters.get data hd else []) ++
          [(src, esigs[0]!)]).length = true ∧
      (EphemeralVoteImplementation.handleHelper codec node rt).1.cert =
        some ({ votedata := codec.enc (.rawVote pv),
                voters := (if hd :
                  data ∈ node.voters then node.voters.get data hd else []) ++
                  [(src, esigs[0]!)] }, pv) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases hr : ctx.retire ()
  case true =>
    simp [EphemeralVoteImplementation.handleHelper, hr,
        EphemeralVoteImplementation.init] at h
  rw [stepsHandleActive codec node _ hr] at h ⊢
  cases evt with
  | interrupt =>
    exfalso
    rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [EphemeralVoteImplementation.handleActive, hc,
                                               apply_ite Prod.fst,
        apply_ite EphemeralVoteImplementation.Node.cert, ite_self, h0,
          Option.isSome_none,
        Bool.false_eq_true] at h
  | timeout => simp [EphemeralVoteImplementation.handleActive, h0] at h
  | message emsg esigs =>
    cases hd : codec.dec emsg with
    | none => simp [EphemeralVoteImplementation.handleActive, hd, h0] at h
    | some m =>
      cases m with
      | rawVote => simp [EphemeralVoteImplementation.handleActive, hd, h0] at h
      | rawDigest => simp [EphemeralVoteImplementation.handleActive, hd, h0] at h
      | retry =>
        exfalso; revert h; simp
            only [EphemeralVoteImplementation.handleActive, hd]
        split <;> simp [h0]
      | vote src data proof =>
        by_cases c1 : src ∈ node.votes
        · simp [EphemeralVoteImplementation.handleActive, hd, c1, h0] at h
        by_cases c2 : src ≥ node.params.size
        · simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, h0] at h
        by_cases c3 : esigs.length ≠ 1
        · simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3, h0]
              at h
        by_cases c4 : (node.vproof.isNone && proof.isNone) = true
        · rw [active_early codec node _ rfl hd c1 c2 c3 c4] at h
          by_cases hk : (ctx.hold () && EphemeralVoteImplementation.earlyKeep
              codec node src data esigs[0]! sys.verify) = true
          · rw [ite_eq_left hk] at h; simp [h0] at h
          · rw [ite_eq_right hk] at h; simp [h0] at h
        cases hv : codec.dec data with
        | none =>
           simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3,
            c4, hv, h0] at h
        | some m' =>
          cases m' with
          | vote =>
             simp [EphemeralVoteImplementation.handleActive, hd, c1, c2, c3,
              c4, hv, h0] at h
          | retry => simp [EphemeralVoteImplementation.handleActive, hd, c1,
                      c2, c3, c4, hv, h0] at h
          | rawVote => simp [EphemeralVoteImplementation.handleActive, hd, c1,
                      c2, c3, c4, hv, h0] at h
          | rawDigest val =>
            have c2' : src < node.params.size := by unfold NodeID at *; omega
            have c3' : esigs.length = 1 := by simpa using c3
            generalize hO : (EphemeralVoteImplementation.handleActive codec node
              ⟨sys, env, ctx, .message emsg esigs⟩).1 = O at h ⊢
            simp only [EphemeralVoteImplementation.handleActive, hd, c1,
              c2, c3, c4, hv,
              Bool.false_eq_true, ↓reduceIte, apply_ite Prod.fst] at hO
            split_ifs at hO <;> subst hO
            all_goals first
              | (simp [h0] at h; done)
              | (refine ⟨emsg, esigs, src, data, proof, val,
                  (EphemeralVoteImplementation.preimage sys.hash codec node
                    data).get!, rfl, hd, c1, c2', c3', hv, ?_, ?_, ?_, ?_⟩ <;>
                  simp_all [Option.some_get!])

theorem qcVerifyOfAll (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (verify : Verifier) (hash : Runtime.Hasher) (n : Nat)
    (cert : EphemeralVoteImplementation.Certificate)
    (val : ViewValue) (hsm : Quorum.supermajority n
        (EphemeralVoteImplementation.voterIDs cert.voters).card = true)
    (hids : EphemeralVoteImplementation.checkCertificateVoterIDs n
        cert.voters = true) (hall : ∀ i, i < cert.voters.length →
      verify cert.voters[i]!.1
      (EphemeralVoteImplementation.digestOf hash codec cert.votedata) cert.voters[i]!.2 () = true)
    (hd : codec.dec cert.votedata = some (.rawVote val)) :
    EphemeralVoteImplementation.verifyCertificate codec verify hash n cert () =
      some val := by
  have hft : RuntimeLibrary.futureAllTrue
      (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec verify hash cert)
        () = true := by
    rw [ndDFutureAllTrueIff]
    intro i hi
    have hi' : i < cert.voters.length := by
      simpa [EphemeralVoteImplementation.asyncVerifyCertificateSigs] using hi
    have he : (EphemeralVoteImplementation.asyncVerifyCertificateSigs codec
        verify hash cert)[i] =
        verify cert.voters[i].1
            (EphemeralVoteImplementation.digestOf hash codec cert.votedata)
            cert.voters[i].2 := by
      simp [EphemeralVoteImplementation.asyncVerifyCertificateSigs]
    rw [he]
    have := hall i hi'
    rwa [getElem!_pos _ i hi'] at this
  simp only [EphemeralVoteImplementation.verifyCertificate, hsm,
    hids, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hd, hft, RuntimeLibrary.futureSome]

theorem qcVerifyVal (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (verify : Verifier) (hash : Runtime.Hasher) (n : Nat)
    (cert : EphemeralVoteImplementation.Certificate) (val : ViewValue)
    (h : EphemeralVoteImplementation.verifyCertificate codec verify hash n cert
        () = some val) : codec.dec cert.votedata = some (.rawVote val) := by
  simp only [EphemeralVoteImplementation.verifyCertificate] at h
  revert h
  split_ifs
  · simp [RuntimeLibrary.futureNone]
  · simp [RuntimeLibrary.futureNone]
  · cases hd : codec.dec cert.votedata with
    | none => simp [RuntimeLibrary.futureNone]
    | some m =>
      cases m with
      | rawVote v => simp [RuntimeLibrary.futureSome]
      | _ => simp [RuntimeLibrary.futureNone]
  · cases hd : codec.dec cert.votedata with
    | none => simp [RuntimeLibrary.futureNone]
    | some m => cases m <;> simp [RuntimeLibrary.futureNone]

theorem qcVerifyMono (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (verify verify' : Verifier) (hash : Runtime.Hasher) (n : Nat)
    (cert : EphemeralVoteImplementation.Certificate) (val : ViewValue)
    (h : EphemeralVoteImplementation.verifyCertificate codec verify hash n
        cert () = some val)
    (hm : ∀ a b c, verify a b c () = true → verify' a b c () = true) :
    EphemeralVoteImplementation.verifyCertificate codec verify' hash n cert () =
      some val := by
  obtain ⟨hsm, hids, hall⟩ :=
      qyVerifyCertificateSome codec verify hash n cert (by rw [h]; rfl)
  exact qcVerifyOfAll codec verify' hash n cert val hsm hids
    (fun i hi => hm _ _ _ (hall i hi)) (qcVerifyVal codec verify hash n cert val h)

theorem qcVlistIds {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (id : Nat) (node : SNode) (data : Runtime.Message) (src : NodeID)
    (sig : Signature)
    (hni : NodeInvar crypto addr codec st id node) (hsl : src < st.nodes.length) :
    ∀ i, i < ((if h : data ∈ node.voters then node.voters.get data h else []) ++
        [(src, sig)]).length →
      ((if h : data ∈ node.voters then node.voters.get data h else []) ++
        [(src, sig)])[i]!.1 < st.nodes.length := by
  obtain ⟨-, -, -, -, -, -, -, hcoll, -⟩ := hni
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil :
      i < (if h : data ∈ node.voters then node.voters.get data h else []).length
  · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil]
    by_cases hd : data ∈ node.voters
    · simp only [hd, dite_true] at hil ⊢
      have := ((hcoll data hd).2.2 i
          (by rw [← Dafny.Map.get_eq_get! _ _ hd]; exact hil)).2
      rw [getElem!_pos _ i (by rw [← Dafny.Map.get_eq_get! _ _ hd]; exact hil)]
          at this
      simp only [Dafny.Map.get_eq_get! _ _ hd]
      exact this
    · simp [hd] at hil
  · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_right (by omega)]
    simpa
      [show i -
        (if h : data ∈ node.voters then node.voters.get data h else []).length =
        0
      by omega] using hsl

theorem qcNextCert {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce) (i : Nat)
    (h' : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      tr).nodes[i]!.get!.cert.isSome = true)
    (h : st.nodes[i]!.get!.cert.isSome = true) : (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st
      tr).nodes[i]!.get!.cert = st.nodes[i]!.get!.cert := by
  rcases nextNode_at crypto (addr := addr) codec st tr i with heq | ⟨ctx, l, -, -, -, -, heq⟩
  · rw [heq]
  · rw [heq] at h' ⊢
    simp only [Option.get!_some] at h' ⊢
    cases hr : (stepRt crypto st tr i ctx).ctx.retire ()
    · exact handle_cert _ _ _ hr h
    · rw [handle_retire _ _ _ hr]
          at h'; simp [EphemeralVoteImplementation.init] at h'

theorem reachable_query_next_checkCertificateCorrect {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h5 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st
      let input : NodeRuntime.QueryInput LazySignature :=
          { sys := { sign := EnumeratedNetwork.sign,
                     verify := EnumeratedNetwork.verify crypto honest st.sched.signed, hash := crypto.hash },
            evt := evt }
      let qy := EphemeralVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input

      AbstractEphemeralVote.QueryValid ((validator crypto) codec) codec crypto.hash
          ast id evt qy) :
    let _honest := EnumeratedNetwork.honestNodes st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
        (interpretNode crypto) st'

    let certx := privateCheckCertificate crypto codec

    AbstractEphemeralVote.CheckCertificateCorrect certx ast' := by
  intro honest st' ast' certx
  rw [AbstractEphemeralVote.checkCertificateCorrect_iff]
  intro qid ⟨hql, hqs, hqr⟩
  have hold : AbstractEphemeralVote.CheckCertificateCorrect
      (privateCheckCertificate crypto codec)
      (ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
          (interpretNode crypto) st) :=
    h5.1.2.2.2.2.2.2.1
  rw [AbstractEphemeralVote.checkCertificateCorrect_iff] at hold
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hhon : AbstractEphemeralVote.seqHonest st'.nodes =
      AbstractEphemeralVote.seqHonest st.nodes :=
    (next_honest crypto (addr := addr) codec st tr).2
  have hsig : st.sched.signed ⊆ st'.sched.signed :=
      invBSigned crypto (addr := addr) codec st tr
  have hpar : interpretParams st'.nodes = interpretParams st.nodes :=
    invBInterpretParams crypto (addr := addr) codec st tr
  have hql' : qid < st'.nodes.length := by
    simpa [ast', ProofBuilder.interpretStateExtra, stepsInterpLen] using hql
  have hqs' : st'.nodes[qid]!.isSome = true := by
    have := (interp_nodesAt crypto codec cparams st' qid).1
    simp only [ast', ProofBuilder.interpretStateExtra] at hqs
    rwa [this] at hqs
  have hn' : st'.nodes[qid]! = some st'.nodes[qid]!.get! := by
    cases hc : st'.nodes[qid]! with
    | none => rw [hc] at hqs'; simp at hqs'
    | some n => rfl
  obtain ⟨-, ha'⟩ := qyInterpAt crypto codec cparams st' qid _ hql' hn'
  simp only [ast'] at hqr ⊢
  rw [ha'] at hqr ⊢
  generalize hN : st'.nodes[qid]!.get! = n' at hqr ⊢
  simp only [Option.get!_some, interpretNodeHelper] at hqr ⊢
  have hc' : n'.cert.isSome = true := by
    cases hcc : n'.cert with
    | none => simp [hcc] at hqr
    | some c => rfl
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc'
  simp only [hc, Option.isSome_some, ↓reduceIte, Option.get!_some, certx,
    ProofBuilder.interpretStateExtra, interpretExtra, interpretPrivate,
    privateCheckCertificate, ne_eq, not_true_eq_false]
  rw [hhon, hlen]
  have hqs0 : st.nodes[qid]!.isSome = true := by
    rw [← next_is_some crypto (addr := addr) codec st tr qid]; exact hqs'
  have hql0 : qid < st.nodes.length := by rw [← hlen]; exact hql'
  have hverm :
      ∀ a b c', EnumeratedNetwork.verify crypto (AbstractEphemeralVote.seqHonest st.nodes)
      st.sched.signed a b c' () = true → EnumeratedNetwork.verify crypto
        (AbstractEphemeralVote.seqHonest st.nodes) st'.sched.signed a b c' () =
          true :=
    fun a b c' hv => invBVerifyMono crypto _ _ _ hsig a b c' hv
  by_cases hcold : st.nodes[qid]!.get!.cert.isSome = true
  ·
    have hsame : n'.cert = st.nodes[qid]!.get!.cert := by
      rw [← hN]; exact qcNextCert crypto (addr := addr) codec st tr qid (by
        show st'.nodes[qid]!.get!.cert.isSome = true; rw [hN, hc]; rfl) hcold
    rw [hsame] at hc
    have hn0 : st.nodes[qid]! = some st.nodes[qid]!.get! := by
      cases hc0 : st.nodes[qid]! with
      | none => rw [hc0] at hqs0; simp at hqs0
      | some n => rfl
    obtain ⟨hl0, ha0⟩ := qyInterpAt crypto codec cparams st qid _ hql0 hn0
    have := hold qid ⟨hl0, by rw [ha0]; rfl, by
      rw [ha0]; simp only [Option.get!_some, interpretNodeHelper,
                               hcold, ↓reduceIte, Option.isSome_some]⟩
    rw [ha0] at this
    simp only [Option.get!_some, interpretNodeHelper, hc,
      Option.isSome_some, ↓reduceIte,
      ProofBuilder.interpretStateExtra, interpretExtra, interpretPrivate,
      privateCheckCertificate, ne_eq, not_true_eq_false] at this
    exact qcVerifyMono codec _ _ _ _ _ _ this hverm
  ·
    have hnone : st.nodes[qid]!.get!.cert = none := by simpa using hcold
    rcases nextNode_at crypto (addr := addr) codec st tr
        qid with hst | ⟨ctx, l, htr, -, -, -, hst⟩
    · exfalso
      have : st'.nodes[qid]! = st.nodes[qid]! := hst
      rw [← hN, this, hnone] at hc; simp at hc
    · have hst' : n' = (EphemeralVoteImplementation.handleHelper codec
          st.nodes[qid]!.get! (stepRt crypto st tr qid ctx)).1 := by
        have : st'.nodes[qid]! = _ := hst
        rw [← hN, this]; rfl
      rw [hst'] at hc
      obtain ⟨emsg, esigs, src, data, proof, val, pv, -, -, c1, c2, -, hd,
          hpv, hv, hsm, hcert⟩ :=
        qcHandleNewCert codec _ _ hnone (by rw [hc]; rfl)
      rw [hc] at hcert
      cases hcert
      have hni := h3.1 qid ⟨hql0, hqs0⟩
      have hvd := (EphemeralVoteImplementation.voteData_eq_digestOf
        (stepsInv codec h2) _).symm.trans
        (preimage_voteData _ _ _ _ _ hni.2.2.2.2.2.2.2.2.1 hpv)
      have hsize := hni.2.1
      rw [(stepRt_node crypto (addr := addr) st tr qid ctx hni.2.2.2.2.2.2.2.2.2 hsize).2,
        EnumeratedNetwork.nodeVerify_eq_true_iff] at hv
      replace hv := hv.2
      rw [hsize] at c2 hsm
      obtain ⟨hcnt, hall, -⟩ :=
          qyVlistFacts crypto (addr := addr) codec st qid _ data src esigs[0]!
            (codec.enc (.rawVote pv)) hvd hni c1 c2 hv
      have hids := qcVlistIds crypto (addr := addr) codec st qid _ data src esigs[0]! hni c2
      have hb := voterPartition_i_ds_bound st.nodes.length
        ((if h : data ∈ st.nodes[qid]!.get!.voters then st.nodes[qid]!.get!.voters.get data h
          else []) ++ [(src, esigs[0]!)])
      refine qcVerifyOfAll codec _ _ _ _ pv ?_
        ((checkCertificateVoterIDsIff _ _).2 hids)
        (fun i hi => hverm _ _ _ (hall i hi)) (stepsInv codec h2 _)
      simp only [Quorum.supermajority, decide_eq_true_eq, List.length_append,
        List.length_singleton] at hsm ⊢
      omega

theorem qySecure {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (h1 : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hcx : CtxOk crypto codec st)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    AbstractEphemeralVote.CheckCertificateSecure ast.extra
      (EphemeralVoteImplementation.checkCertificate codec node input)
      (AbstractEphemeralVote.computeSend ast.nodes) := by
  intro ast input cert hc
  have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [hpn] at hni
  obtain ⟨hview, hsize, -⟩ := hni
  simp only [EphemeralVoteImplementation.checkCertificate,
    EphemeralVoteImplementation.checkCertificateHelper] at hc ⊢
  by_cases hv : cert.view ≠ node.params.view
  · simp [hv, RuntimeLibrary.futureNone] at hc
  simp only [hv, ↓reduceIte] at hc ⊢
  rw [not_not] at hv
  refine ⟨by rw [hv, hview]; rfl, ?_⟩
  have hsv : SignedVotesInvar st := hcx.2.1
  obtain ⟨hsm, hids, hall⟩ := qyVerifyCertificateSome codec _ _ _ _ hc
  simp only [input, hsize] at hsm hids hall ⊢
  have hb := voterIDs_bound st.nodes.length cert.voters hids
  have hsm' : Quorum.supermajority st.nodes.length
      (Partition.count (voterPartition st.nodes.length cert.voters)) =
        true := by
    simp only [Quorum.supermajority, decide_eq_true_eq] at hsm ⊢; omega
  have hcm := certificate_matches_global_send crypto (addr := addr) codec cparams st
    { votedata := cert.votedata, voters := cert.voters } h1 hinv hsv hsm' hall
  obtain ⟨hdec, hraw, hss, hval⟩ := hcm
  simp only at hdec hraw hss hval
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hdec
  rw [hm] at hraw hval
  cases m with
  | rawVote val =>
    simp only [Option.get!_some] at hval
    simp only [EphemeralVoteImplementation.verifyCertificate, hsm,
      hids, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm] at hc ⊢
    split_ifs at hc ⊢
    all_goals first
      | (simp only [RuntimeLibrary.futureSome, ast]; rw [hval]; exact Option.some_get! _ hss)
      | simp_all [RuntimeLibrary.futureNone]
  | _ => simp at hraw

theorem reachable_query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec cparams
      (refinement crypto addr).refst (refinement crypto addr).refn
        (refinement crypto addr).reftr
        (refinement crypto addr).Invar EphemeralVoteImplementation.program
        (AbstractEphemeralVote.QueryValid (validator crypto codec) codec crypto.hash)
      EphemeralVoteImplementation.interface (AbstractEphemeralVote.ContextStep crypto.hash)
        st tr id evt :=
      by
  intro ⟨⟨hinv, hcx⟩, hid, hsn, hcs⟩ hq
  have hsc := sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st tr hcs
  have h6 : CtxOk crypto codec (EnumeratedNetwork.nextState crypto
      addr ((EphemeralVoteImplementation.program).handle codec) st tr) :=
    ctxOk_next crypto (addr := addr) codec cparams st tr h2 hinv hcx hcs
  have e : EphemeralVoteImplementation.program.handle codec =
      EphemeralVoteImplementation.handle (Env := Buffer)
        (LazySig := LazySignature) codec := rfl
  simp only [e, refinement] at hq ⊢
  have hpn :
      st.nodes[id]!.get hsn = st.nodes[id]!.get! := by rw [Option.get_eq_get!]
  obtain ⟨hinv', hl', hn', hh⟩ :=
      qyNextNode crypto (addr := addr) codec cparams st tr id hsc h2 hinv ⟨hid, hsn⟩
  set st' := EnumeratedNetwork.nextState crypto addr (EphemeralVoteImplementation.handle codec)
      st tr with hst'
  rw [hn']
  simp only [hpn, EnumeratedNetwork.procedures] at hq ⊢
  have hni := hinv.1 id ⟨hid, hsn⟩
  have hni' := hinv'.1 id ⟨hl', by rw [hn']; rfl⟩
  rw [qyInterfaceKeyed crypto (addr := addr) codec _ _ _ _ _ hni.2.2.2.2.2.2.2.2.2
    (by rw [hni.2.1]; simp [EnumeratedNetwork.honestNodes])] at hq
  rw [qyInterfaceKeyed crypto (addr := addr) codec _ _ _ _ _ hni'.2.2.2.2.2.2.2.2.2
    (by rw [hni'.2.1, ← hh]; simp [EnumeratedNetwork.honestNodes])]
  rw [← hh]
  apply qyValid crypto (addr := addr) codec cparams st' id _ evt _ h2 hinv' hl' hn'
  · intro hnret
    obtain ⟨hl0, ha0⟩ := qyInterpAt crypto codec cparams st' id _ hl' hn'
    have hnr : ¬ RetiredOf crypto codec st' id st'.nodes[id]!.get! := by
      intro hro
      apply hnret
      refine ⟨hl0, by rw [ha0]; rfl, ?_⟩
      rw [ha0]
      simp only [Option.get!_some, interpretNodeHelper]
      exact decide_eq_true hro
    have h7 : id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
        ¬ RetiredOf crypto codec st' id st'.nodes[id]!.get! :=
          ⟨hl', by rw [hn']; rfl, hnr⟩
    have := reachable_query_next_sendable_message crypto (addr := addr) codec cparams st tr hsc
      id evt h1 h2 hinv
      ⟨hid, hsn⟩ hq h6 h7
    simpa [hh, EphemeralVoteImplementation.interfaceHelper] using this
  · exact qySecure crypto (addr := addr) codec cparams st' id _ evt _ h2 hinv' h6 hl' hn'
  · exact reachable_query_next_checkCertificateCorrect crypto (addr := addr) codec cparams st
      tr id evt h1 h2 hinv ⟨hid, hsn⟩ hq

theorem unsealEqv_eq {u u' : PreprepareAPI.UnsealQ}
    (h : AbstractEphemeralVote.UnsealEquivalence u u') : u = u' := by
  funext p; ext x : 2; cases x; exact h p

theorem checkEqv_eq {c c' : EphemeralVoteAPI.CheckViewProofQ}
    (h : AbstractEphemeralVote.CheckViewProofEquivalence c c') : c = c' := by
  funext p; ext x; cases x; exact h p

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters)) :
    ProofBuilder.Params.Agree
      (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters) cparams ∧
      Codec.Invertible codec →
        EphemeralVoteImplementation.implParamsOkAt (crypto.directory addr) cparams →
      AbstractEphemeralVote.Reachable (validator crypto) crypto addr codec cparams
        (refinement crypto addr) EphemeralVoteImplementation.program
          EphemeralVoteImplementation.interface := by
  rintro ⟨hag, hcodec⟩ ⟨hI, hdir⟩
  have hok := ParamsFull.of_agree hag hI
  have hrefl : ∀ u :
      PreprepareAPI.UnsealQ, AbstractEphemeralVote.UnsealEquivalence u u :=
    fun _ _ => rfl
  have hcrefl : ∀ c : EphemeralVoteAPI.CheckViewProofQ,
      AbstractEphemeralVote.CheckViewProofEquivalence c c := fun _ _ => rfl
  have heqv : ∀ qy qy', AbstractEphemeralVote.QueryEquivalence qy qy' ↔
      (qy.getCertificate () = qy'.getCertificate () ∧
        qy.getViewProof () = qy'.getViewProof () ∧
        (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ()) ∧
        qy.nowSendableMessage = qy'.nowSendableMessage ∧
        qy.nowEnterView = qy'.nowEnterView ∧
        qy.sendDigest () = qy'.sendDigest () ∧
        qy.hasCertificate () = qy'.hasCertificate ()) := by
    intro qy qy'
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, funext fun c => h4 c c (hcrefl c), funext fun u =>
          h5 u u (hrefl u), h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, fun c c' hc => ?_, fun u u' hu => ?_, h6⟩
      · rw [checkEqv_eq hc, h4]
      · rw [unsealEqv_eq hu, h5]
  refine ⟨Orders.nat_spec, ⟨?_, ?_⟩, ?_, programHandleValid crypto codec hcodec, ?_,
      ?_, ?_, ?_, ?_⟩
  · intro qy qy'
    simp only [AbstractEphemeralVote.spec]
    rw [heqv, heqv]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h7, h6⟩
      exact ⟨h1.symm, h2.symm, fun c => (h3 c).symm, h4.symm, h5.symm, h7.symm,
        h6.symm⟩
    · rintro ⟨h1, h2, h3, h4, h5, h7, h6⟩
      exact ⟨h1.symm, h2.symm, fun c => (h3 c).symm, h4.symm, h5.symm, h7.symm,
        h6.symm⟩
  · rintro qy qy' qy'' ⟨ha, hb⟩
    simp only [AbstractEphemeralVote.spec] at ha hb ⊢
    rw [heqv] at ha hb ⊢
    obtain ⟨h1, h2, h3, h4, h5, h7, h6⟩ := ha
    obtain ⟨g1, g2, g3, g4, g5, g7, g6⟩ := hb
    exact ⟨h1.trans g1, h2.trans g2, fun c => (h3 c).trans (g3 c),
      h4.trans g4, h5.trans g5, h7.trans g7, h6.trans g6⟩
  · intro ast id evt qy qy' hq
    simp only [AbstractEphemeralVote.spec] at hq
    rw [heqv] at hq
    obtain ⟨h1, h2, h3, h4, h5, h7, h6⟩ := hq
    have hc : qy.checkCertificate = qy'.checkCertificate := by
      funext c; ext x : 2; cases x; exact h3 c
    have hd : qy.sendDigest = qy'.sendDigest := by funext u; cases u; exact h7
    simp only [AbstractEphemeralVote.spec, AbstractEphemeralVote.QueryValid,
      AbstractEphemeralVote.QueryValidHelper, h1, h2, h4, h5, h6, hc, hd]
  · intro st
    exact reachable_state crypto (addr := addr) codec cparams st hcodec hok hdir
  · intro st id evt
    exact reachable_query_init crypto (addr := addr) codec cparams st id evt hok hcodec hdir
  · intro st tr ⟨⟨hinv, hcx⟩, hcs⟩
    exact ⟨⟨reachable_invar crypto (addr := addr) codec cparams st tr hcodec hinv
          (sendCtxStep_of_contextStep crypto (addr := addr) codec cparams st tr hcs),
        ctxOk_next crypto (addr := addr) codec cparams st tr hcodec hinv hcx hcs⟩,
      reachable_extra_next crypto (addr := addr) codec cparams st tr hcodec hinv hcx hcs,
      reachable_node_next crypto (addr := addr) codec cparams st tr hcodec hinv hcx hcs⟩
  · intro st tr id evt
    exact reachable_query_next crypto (addr := addr) codec cparams st tr id evt hok hcodec
  · rintro atask st tr ⟨⟨hinv, -⟩, hc⟩
    exact reachable_task crypto (addr := addr) codec cparams atask st tr hcodec ⟨hinv, hc⟩

theorem codec_invertible_rawVote (msg : EphemeralVoteImplementation.Message)
    (h : match msg with | .rawVote .. => True | _ => False) :
    let codec := EphemeralVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .rawVote val, _ =>
    cases val <;> simp [codec, EphemeralVoteImplementation.messageCodec,
        EphemeralVoteImplementation.encodeMessage,
          EphemeralVoteImplementation.decodeMessage]
    omega

theorem codec_invertible_vote (msg : EphemeralVoteImplementation.Message)
    (h : match msg with | .vote .. => True | _ => False) :
    let codec := EphemeralVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .vote src data proof, _ =>
    have := StreamCodec.size_encodeNat_pos src
    cases proof <;> simp [codec, EphemeralVoteImplementation.messageCodec,
        EphemeralVoteImplementation.encodeMessage,
          EphemeralVoteImplementation.decodeMessage] <;> omega

theorem codec_invertible_retry (msg : EphemeralVoteImplementation.Message)
    (h : match msg with | .retry .. => True | _ => False) :
    let codec := EphemeralVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .retry src, _ =>
    simp [codec, EphemeralVoteImplementation.messageCodec,
      EphemeralVoteImplementation.encodeMessage,
        EphemeralVoteImplementation.decodeMessage]

theorem codec_invertible :
    Codec.Invertible EphemeralVoteImplementation.messageCodec := by
  intro msg
  simp only [Codec.invertibleFor, beq_iff_eq]
  cases msg with
  | rawVote val => exact codec_invertible_rawVote (.rawVote val) trivial
  | vote src data proof =>
     exact codec_invertible_vote (.vote src data proof) trivial
  | retry src => exact codec_invertible_retry (.retry src) trivial
  | rawDigest d =>
    simp [EphemeralVoteImplementation.messageCodec,
      EphemeralVoteImplementation.encodeMessage,
      EphemeralVoteImplementation.decodeMessage]

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf (EphemeralVoteImplementation.Node LazySignature)
        Nonce Nat (AbstractEphemeralVote.sig
        (Codec.Bytes EphemeralVoteImplementation.Message →
        AbstractEphemeralVote.PrivateCall Private) Private
          EphemeralVoteImplementation.Message) :=
  { prog := EphemeralVoteImplementation.leaf,
    spec := AbstractEphemeralVote.proofSpec,
    priv := validator,
    rte := refinement,
    ImplParamsOk := EphemeralVoteImplementation.implParamsOkAt,
    ContextStep := AbstractEphemeralVote.contextStep }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  · intro codec params input hT
    rcases input with ⟨sys, env, ctx, evt⟩
    cases evt with
    | timeout time =>
      show EphemeralVoteImplementation.handleHelper codec _ _ = _
      simp only [EphemeralVoteImplementation.handleHelper]
      split <;> rfl
    | _ => exact hT.elim
  · intro params node hE
    simpa [ProofBuilder.networkProgram, proof, EphemeralVoteImplementation.leaf,
      EphemeralVoteImplementation.empty] using hE
  · intro crypto addr codec params hI hpc
    exact reachable crypto (addr := addr) codec params hpc hI

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => EphemeralVoteImplementation.implParamsOk_of_ui h⟩

end EphemeralRemoveNetwork
