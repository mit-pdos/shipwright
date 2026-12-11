import Framework.Link.Spec
import Lib4H.RelayedVote.Steps
import Lib4H.RelayedVote.Codec
import Framework.Linkaux.OkFrom

open Runtime (NodeID Event Signature Signer)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RelayedRemoveNetwork

theorem tkEMeasureEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (s : RelayedNetwork.State) (send : Option ViewValue)
    (hsend : AbstractRelayedVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode s).nodes = send)
    (hstab : StableOk codec s) (hs : send.isSome = true)
    (hd : atask.dest < s.nodes.length)
    (hds : s.nodes[atask.dest]!.isSome = true)
    (hl : LeaderHonestNodes s.nodes) : measure_ crypto codec cparams atask s =
      (let hpart := AbstractRelayedVote.seqHonest s.nodes
      let hsize := Partition.count hpart
      let leader := interpretLeader s.nodes
      let lnode := s.nodes[leader]!.get!
      if lnode.cert.isNone then
        let data := codec.enc (.rawVote send.get!)
        let voters :=
          if h : data ∈ lnode.voters then lnode.voters.get data h else []
        let hvpart :=
          Partition.and_ hpart (voterPartition s.nodes.length voters)
        let hvsize := Partition.count hvpart
        let left := if hvsize ≤ hsize then hsize - hvsize else 0
        let src := SeqUtil.find (Partition.compl_ hvpart hpart)
        let evt :=
          firstPendingVoteBetween codec s.sched.pendingm s.nodes leader src
        if evt.isSome then (3 + left + left, .messageF evt.get!)
        else
          let evt2 := firstPendingCertificateBetween codec s.sched.pendingm
              s.nodes leader src
          if evt2.isSome then (3 + left + left, .messageF evt2.get!)
          else
            let evt1 := firstPendingRetryBetween codec s.sched.pendingm
                s.nodes src leader
            if evt1.isSome then (3 + left + left + 1, .messageF evt1.get!)
            else (0, .tickF)
      else if s.nodes[atask.dest]!.get!.cert.isNone then
        let evt := firstPendingCertificateBetween codec s.sched.pendingm
            s.nodes atask.dest leader
        if evt.isSome then (1, .messageF evt.get!)
        else
          let evt1 := firstPendingRetryBetween codec s.sched.pendingm
              s.nodes leader atask.dest
          if evt1.isSome then (2, .messageF evt1.get!) else (0, .tickF)
      else (0, .tickF)) := by
  subst hsend
  simp only [measure_]
  rw [ite_eq_left_iff.mpr (fun hc => absurd ⟨hstab, hs, hd, hds, hl⟩ hc)]

theorem tkMeasurePos {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hdest : atask.dest < st.nodes.length)
    (hdests : st.nodes[atask.dest]!.isSome = true)
    (hctx : CtxOk codec st) (hstab0 : StableOk codec st)
    (hl : LeaderHonestNodes st.nodes) (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode
        st).nodes).isSome = true) (huna : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).nodes (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode st).nodes))
    (hrecv : (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode
      st).nodes[atask.dest]!.get!.recv.isNone = true)
    (hvr : VotesRaw codec st) :
    0 < (measure_ crypto codec cparams atask st).1 := by
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  have hspi : SendProofInvar st.nodes := hctx.1
  have hlive :
      AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm :=
      hstab0.1
  have hpv : PendingVotesInvar codec st := hstab0.2.2.1
  have hpc : PendingCertificatesInvar codec st := hstab0.2.2.2
  have hM := tkEMeasureEq crypto codec cparams atask st _ rfl hstab0 hsend hdest
      hdests hl
  rw [hM]
  simp only
  set send := AbstractRelayedVote.computeSend ast.nodes with hsend_def
  set L := interpretLeader st.nodes with hL
  obtain ⟨hLl, hLs⟩ : L < st.nodes.length ∧ st.nodes[L]!.isSome = true := hl
  have hnodes : NodesInvar crypto addr codec st := hinv.1
  have hpmi : PendingMessagesInvar codec st := hinv.2.2.1
  have hLsend : st.nodes[L]!.get!.send = send :=
    unanimousSend_at codec cparams st L hLl hLs hstab0.2.1 huna
  have hLsend' : st.nodes[L]!.get!.send.isSome = true := by
    rw [hLsend]; exact hsend
  have hLvp := hspi L ⟨hLl, hLs⟩ hLsend'
  have hnc : st.nodes[atask.dest]!.get!.cert.isSome = false :=
    stepsCertNoneOfRecv codec cparams st atask.dest hdest hdests hrecv
  by_cases hLc : st.nodes[L]!.get!.cert.isNone = true
  swap
  ·
    have hLc' : st.nodes[L]!.get!.cert.isSome = true := by
      cases hcc : st.nodes[L]!.get!.cert with
      | none => exact absurd (by rw [hcc]; rfl) hLc
      | some _ => rfl
    simp only [hLc, Bool.false_eq_true, ↓reduceIte,
      show st.nodes[atask.dest]!.get!.cert.isNone = true by simpa using hnc]
    have hnone :
        (firstPendingCertificateBetween codec st.sched.pendingm st.nodes
          atask.dest L).isSome = true ∨
        (firstPendingRetryBetween codec st.sched.pendingm st.nodes L
          atask.dest).isSome = true := by
      by_contra hc
      simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hc
      have h1 := no_firstPendingCertificateBetween codec st atask.dest L h hpmi
        hpc (by rw [hc.1]) ⟨hLl, hLs, hLc'⟩ hLvp
        ⟨hdest, hdests⟩
      have h2 := no_firstPendingRetryBetween codec st L atask.dest h hpmi hpv
        (by rw [hc.2]) ⟨hdest, hdests⟩
      rcases hlive.2 atask.dest ⟨hLl, hLs, hdest, hdests, hLc'⟩ with
        h3 | h3 | h3 <;> try simp only [← hL] at h3
      · omega
      · omega
      · rw [hnc] at h3; exact Bool.false_ne_true h3
    rcases hnone with he | he
    · simp only [he, ↓reduceIte]; omega
    · by_cases he' : (firstPendingCertificateBetween codec st.sched.pendingm
          st.nodes atask.dest L).isSome = true
      · simp only [he', ↓reduceIte]; omega
      · simp only [he', he, Bool.false_eq_true, ↓reduceIte]; omega
  simp only [hLc, ↓reduceIte]
  set data := codec.enc
      (RelayedVoteImplementation.Message.rawVote send.get!) with hdata
  set hpart := AbstractRelayedVote.seqHonest st.nodes with hhpart
  set n := st.nodes.length with hn
  set node := st.nodes[L]!.get! with hnode
  set voters :=
      (if h : data ∈ node.voters then node.voters.get data h else []) with
    hvoters
  set hvpart := Partition.and_ hpart (voterPartition n voters) with hhvpart
  set hsize := Partition.count hpart with hhsize
  set hvsize := Partition.count hvpart with hhvsize
  set src := SeqUtil.find (Partition.compl_ hvpart hpart) with hsrc
  set evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes
      L src with hevt
  set evt2 := firstPendingCertificateBetween codec st.sched.pendingm st.nodes
      L src with hevt2
  set evt1 := firstPendingRetryBetween codec st.sched.pendingm st.nodes src
      L with hevt1
  set left := (if hvsize ≤ hsize then hsize - hvsize else 0) with hleft
  have hhl : hpart.length = n := by simp
      [hpart, n, EnumeratedNetwork.honestNodes]
  have hvl : (voterPartition n voters).length = n := by simp [voterPartition]
  have hsub := (Partition.and_sub hpart (voterPartition n voters) (by omega)).1
  have hle : hvsize ≤ hsize := Partition.less_eq _ _ hsub
  have hur : left = 0 → ast.nodes[L]!.get!.recv.isSome = true :=
    (unanimous_received crypto (addr := addr) codec cparams st L data ⟨hLl, hLs⟩
      (hnodes _ ⟨hLl, hLs⟩) hinv.2.2.2.1).2.2
  have hLrecv : ast.nodes[L]!.get!.recv.isSome = false := by
    have hcf : st.nodes[L]!.get!.cert.isSome = false := by
      cases hcc : st.nodes[L]!.get!.cert with
      | none => rfl
      | some _ => rw [hcc] at hLc; exact absurd hLc (by simp)
    have := (interp_nodesAt codec cparams st L).2 hLs
    show (ProofBuilder.interpretNodes interpretNode codec cparams
      st)[L]!.get!.recv.isSome = false
    rw [this]
    simp only [interpretNodeHelper, hcf, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none]
  have hleft0 : left ≠ 0 := by
    intro h0; have := hur h0
    rw [hLrecv] at this; exact absurd this (by simp)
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
  have hssend : st.nodes[src]!.get!.send = send :=
    unanimousSend_at codec cparams st src hsrcl hsrcs hstab0.2.1 huna
  have hssend' : st.nodes[src]!.get!.send.isSome =
      true := by rw [hssend]; exact hsend
  have hsvp := hspi src ⟨hsrcl, hsrcs⟩ hssend'
  have hdataS : codec.enc (.rawVote st.nodes[src]!.get!.send.get!) =
      data := by rw [hssend]
  have hnv : src ∉ node.votes := by
    intro hv
    obtain ⟨hl1, hl2, -, hl4⟩ :=
      voter_received_in_partition crypto (addr := addr) codec cparams st node L
      src hv (hnodes _ ⟨hLl, hLs⟩) hsrcl hsrcs hssend hstab0.2.1
      (hvr L hLl hLs src hv hsrcl hsrcs)
    have hl2' : hvpart[src]! = true := by rw [hl4, hdataS] at hl2; exact hl2
    have h4 : (Partition.compl_ hvpart hpart)[src]! =
        (!(hpart[src]! && (voterPartition n voters)[src]!) && hpart[src]!) :=
      (stepsNhvpartAt hpart (voterPartition n voters) (by omega)
          src (by omega)).2
    have h3 : hvpart[src]! = (hpart[src]! && (voterPartition n voters)[src]!) :=
      (stepsAndAt hpart (voterPartition n voters) (by omega) src (by omega)).2
    rw [hsrcn, ← h3, hl2'] at h4
    simp at h4
  have hnone : evt.isSome = true ∨ evt2.isSome = true ∨ evt1.isSome = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hc
    have h1 := no_firstPendingVoteBetween codec st L src h hpmi hpv
      (show evt.isNone = true by rw [hc.1]) ⟨hsrcl, hsrcs, hssend'⟩ hsvp
        ⟨hLl, hLs⟩
    have h2 := no_firstPendingRetryBetween codec st src L h hpmi hpv
      (show evt1.isNone = true by rw [hc.2.2]) ⟨hLl, hLs⟩
    have h5 : (pendingCertificatesBetween codec st.sched.pendingm L src).card
        = 0 := by
      by_cases hsc : st.nodes[src]!.get!.cert.isSome = true
      · exact no_firstPendingCertificateBetween codec st L src h hpmi hpc
          (show evt2.isNone = true by rw [hc.2.1]) ⟨hsrcl, hsrcs, hsc⟩
          hsvp ⟨hLl, hLs⟩
      · by_contra hne
        obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
        have he' := he
        simp only [pendingCertificatesBetween, Finset.mem_filter] at he'
        obtain ⟨hp, hes, hed, hdec, hcm⟩ := he'
        have := (hpc e ⟨hp, by rw [hes]; exact hsrcl, by rw [hes]; exact hsrcs,
          by rw [hed]; exact hLl, by rw [hed]; exact hLs, hdec⟩ hcm).1
        rw [hes] at this
        exact hsc this
    rcases hlive.1 src ⟨hsrcl, hsrcs, hLl, hLs, hssend', hsvp⟩ with
      h3 | h3 | h3 | h3 | h3 <;> try simp only [← hL] at h3
    · omega
    · omega
    · omega
    · exact hnv h3
    · have : st.nodes[L]!.get!.cert.isSome = false := by
        cases hcc : st.nodes[L]!.get!.cert with
        | none => rfl
        | some _ => rw [hcc] at hLc; exact absurd hLc (by simp)
      rw [this] at h3; exact Bool.false_ne_true h3
  rcases hnone with he | he | he
  · simp only [he, ↓reduceIte]; omega
  · by_cases he' : evt.isSome = true
    · simp only [he', ↓reduceIte]; omega
    · simp only [he', he, Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases he' : evt.isSome = true
    · simp only [he', ↓reduceIte]; omega
    · by_cases he'' : evt2.isSome = true
      · simp only [he', he'', Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [he', he'', he, Bool.false_eq_true, ↓reduceIte]; omega

theorem tkERecvVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h6 : evt ∉ pendingVotesBetween codec (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm id src)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true) (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
      (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : id = interpretLeader st.nodes) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let node' := st'.nodes[id]!.get!
    let data := codec.enc (.rawVote st.nodes[src]!.get!.send.get!)
    let hpart := AbstractRelayedVote.seqHonest st.nodes
    let voters' :=
      if h : data ∈ node'.voters then node'.voters.get data h else []
    (Partition.compl_ (Partition.and_ hpart
      (voterPartition st'.nodes.length voters')) hpart)[src]!
      = false := by
  have :=
    receive_pending_vote crypto (addr := addr) codec cparams st tr evt id src h1 hret h2 h3 hpv
    h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hlead
  rcases tr with g | ⟨d, ctx, l⟩
  · exact this.elim
  · cases l with
    | message created lsrc msg presigs =>
      obtain ⟨rfl, rfl, -, h⟩ := this
      simpa using h
    | _ => exact this.elim

theorem tkERecvVoteAlt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (hf : SimpleNetwork.Fair (.messageF evt) st tr)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true) (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
      (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : id = interpretLeader st.nodes) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let node' := st'.nodes[id]!.get!
    let data := codec.enc (.rawVote st.nodes[src]!.get!.send.get!)
    let hpart := AbstractRelayedVote.seqHonest st.nodes
    let voters' :=
      if h : data ∈ node'.voters then node'.voters.get data h else []
    (Partition.compl_ (Partition.and_ hpart
      (voterPartition st'.nodes.length voters')) hpart)[src]!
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
          h11 h12 h13 h14 hlead
      have e1 : d = id := by rw [hd, hed]
      have e2 : lsrc = src := by rw [hs, hes]
      subst e1 e2
      simpa using this.2
    | _ => exact hf'.elim

theorem tkERecvRetryAlt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes) (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (hf : SimpleNetwork.Fair (.messageF evt) st tr)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true) (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
      (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes id src).isSome =
      true ∨ (firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes
        id src).isSome = true := by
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
          h2 h3 hpv h4 hpc h5
        ⟨by rw [hs, hes], by rw [hd, hed], hm, hc, hp⟩ h7 h8 h9 h10 h11 h12 h13
    | _ => exact hf'.elim

theorem tkRecvCert {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st) (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id src)
    (h6 : evt ∉ pendingCertificatesBetween codec
        (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm id src)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length) (h11 : st.nodes[src]!.isSome = true)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hvp : st.nodes[id]!.get!.vproof.isSome = true)
    (hpls : id = interpretLeader st.nodes ∨
      (src = interpretLeader st.nodes ∧ SchedSigsSigned st.sched)) :
    (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      tr).nodes[id]!.get!.cert.isSome = true := by
  have := receive_pending_certificate_adopt crypto (addr := addr) codec cparams st tr evt id
    src h1 hret h2 hpc h5 h6 h7 h8 h10 h11 h14 (Or.inl hvp) hpls (fun _ => hvp)
  rcases tr with g | ⟨d, ctx, l⟩
  · exact this.elim
  · cases l with
    | message created lsrc msg presigs =>
      obtain ⟨rfl, -, h⟩ := this
      exact h
    | _ => exact this.elim

theorem tkRecvCertAlt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st) (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id src)
    (hf : SimpleNetwork.Fair (.messageF evt) st tr)
    (h7 : id < st.nodes.length) (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length) (h11 : st.nodes[src]!.isSome = true)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hvp : st.nodes[id]!.get!.vproof.isSome = true)
    (hpls : id = interpretLeader st.nodes ∨
      (src = interpretLeader st.nodes ∧ SchedSigsSigned st.sched)) :
    (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      tr).nodes[id]!.get!.cert.isSome = true := by
  have h5' := h5
  simp only [pendingCertificatesBetween, Finset.mem_filter] at h5'
  obtain ⟨hpm, hes, hed, -⟩ := h5'
  have hf' := hf hpm
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hf'.elim
  · cases l with
    | message created lsrc msg presigs =>
      obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
      have := receive_pending_certificate_adopt_alternate crypto (addr := addr) codec cparams
        st (.local_ d ctx (.message created lsrc msg presigs)) evt id src h1
        hret h2 hpc h5 ⟨by rw [hd, hed], by rw [hs, hes], hm, hc, hp⟩ h7 h8
        h10 h11 h14 (Or.inl hvp) hpls (fun _ => hvp)
      have e1 : d = id := by rw [hd, hed]
      subst e1
      exact this
    | _ => exact hf'.elim

theorem tkHandleCertNoVote
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (h0 : Codec.Invertible codec) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h1 : rt.env = ∅)
    (h2 : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (hc : node.cert.isSome = true) (hs : node.send.isSome = true) :
    ∀ t ∈ (RelayedVoteImplementation.handleHelper codec node rt).2,
      ∀ s d p, codec.dec t.msg ≠ some (.vote s d p) := by
  have hinv : ∀ m, codec.dec (codec.enc m) = some m := by
    intro m; have := h0 m; simpa [Codec.invertibleFor] using this
  intro t ht s d p hdec
  have key : ∀ x m sg, t ∈ rt.sys.transmit ∅ x (codec.enc m) sg →
      m = .vote s d p := fun x m sg h => by
    have := (h2.2 x _ sg t h).1
    rw [this, hinv] at hdec; exact Option.some.inj hdec
  have keyAll : ∀ m sg n, t ∈ RuntimeLibrary.transmitAll rt.sys.transmit ∅
      (codec.enc m) sg n → m = .vote s d p := fun m sg n h => by
    rcases mem_transmitAll_of h2.1 h2.2 _ _ _ _ _ h with h | ⟨hm1, -⟩
    · simp at h
    · rw [hm1, hinv] at hdec; exact Option.some.inj hdec
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h1 key keyAll
  subst h1
  cases hr : ctx.retire ()
  case true => simp [RelayedVoteImplementation.handleHelper, hr] at ht
  rw [stepsHandleActive codec node _ hr] at ht
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hci : ctx.interrupt () with _ | _ | _ <;>
      simp only [RelayedVoteImplementation.handleActive, hci, hs,
        ↓reduceIte] at ht
    all_goals (try split_ifs at ht)
    all_goals simp at ht
  · simp [RelayedVoteImplementation.handleActive] at ht
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨vd, vs, proof⟩)
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp only [RelayedVoteImplementation.handleActive, hm, hc,
        apply_ite Prod.snd, ite_self, ↓reduceIte] at ht
      split_ifs at ht
      all_goals first
        | exact absurd ht (Finset.notMem_empty _)
        | exact absurd (key _ _ _ ht) (by simp)
        | exact absurd (keyAll _ _ _ ht) (by simp)
    · simp only [RelayedVoteImplementation.handleActive, hm] at ht
      split at ht
      · exact absurd (key _ _ _ ht) (by simp)
      · rename_i hnm
        split_ifs at ht with hv
        · obtain ⟨⟨ca, cb⟩, hca⟩ := Option.isSome_iff_exists.1 hc
          obtain ⟨⟨va, vb, vc⟩, hva⟩ :=
            Option.isSome_iff_exists.1 (Bool.and_eq_true _ _ ▸ hv).1
          exact absurd hva (hnm _ _ hca)
        · simp at ht
    · simp [RelayedVoteImplementation.handleActive, hm, hc] at ht

theorem tkDeliveredGone {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (d : Nat) (ctx : RelayedVoteAPI.Context)
    (created : Runtime.Time) (s : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce)) (hne : s ≠ d) :
    ({ created := created, dest := d, src := s, msg := msg,
        sigs := EnumeratedNetwork.presigsMessages presigs } :
            EnumeratedNetwork.MessageEvent) ∉
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        (.local_ d ctx (.message created s msg presigs))).sched.pendingm := by
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ d ctx
          (.message created s msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
  · rw [stepsNextStateLocal crypto (addr := addr) _ st d ctx _ hok]
    simp only [EnumeratedNetwork.schedTransmit, EnumeratedNetwork.schedHandle]
    by_cases hst : st.sched.stable = true
    · simp only [hst, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton, not_true_eq_false, and_false, false_or,
        EnumeratedNetwork.mem_transmitMessages, not_exists, not_and]
      intro x _ _ _ h
      exact hne (congrArg EnumeratedNetwork.MessageEvent.src h)
    · simp [hst]
  · simp [EnumeratedNetwork.nextState, hok, EnumeratedNetwork.schedHandle]

theorem tkNoNewVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h0 : Codec.Invertible codec) (dest src : NodeID)
    (hsc : st.nodes[src]!.get!.cert.isSome = true)
    (hssend : st.nodes[src]!.get!.send.isSome = true)
    (h0card : (pendingVotesBetween codec st.sched.pendingm dest src).card = 0) :
    (pendingVotesBetween codec (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm dest src).card = 0 := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
  have he' := he
  simp only [pendingVotesBetween, Finset.mem_filter] at he'
  obtain ⟨hp', hes, hed, hdec, hvote⟩ := he'
  by_cases hin : e ∈ st.sched.pendingm
  · have : e ∈ pendingVotesBetween codec st.sched.pendingm dest src := by
      simp only [pendingVotesBetween, Finset.mem_filter]
      exact ⟨hin, hes, hed, hdec, hvote⟩
    rw [Finset.card_eq_zero] at h0card
    rw [h0card] at this
    simp at this
  obtain ⟨-, ctx, l, -, -, tx, hmem, -, htxm, -⟩ :=
    stepsNewPending crypto (addr := addr) _ st tr e hp' hin
  rw [hes, stepsHandleEq] at hmem
  have hno := tkHandleCertNoVote codec h0 st.nodes[src]!.get!
    _ rfl (stepsInputTransmit _ _ _ _ _ _) hsc hssend _ hmem
  rw [htxm] at hno
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hdec
  rw [hm] at hvote
  cases m with
  | vote s d p => exact hno s d p hm
  | _ => exact hvote.elim

theorem tkStableStep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hdest : atask.dest < st.nodes.length)
    (hdests : st.nodes[atask.dest]!.isSome = true)
    (hctx : CtxOk codec st) (hstab0 : StableOk codec st)
    (hstab' : StableOk codec (EnumeratedNetwork.nextState crypto addr
      (RelayedVoteImplementation.program.handle codec) st tr))
    (hl : LeaderHonestNodes st.nodes) (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode
        st).nodes).isSome = true) (huna : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).nodes (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode st).nodes))
    (hrecv : (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode
      st).nodes[atask.dest]!.get!.recv.isNone = true)
    (hvr : VotesRaw codec st) (hpls : SchedSigsSigned st.sched) :
    let st' := EnumeratedNetwork.nextState crypto addr
      (RelayedVoteImplementation.program.handle codec) st tr
    (measure_ crypto codec cparams atask st').1 <
        (measure_ crypto codec cparams atask st).1 ∨
      (¬ SimpleNetwork.Fair (measure_ crypto codec cparams atask st).2 st tr ∧
        (measure_ crypto codec cparams atask st).1 =
          (measure_ crypto codec cparams atask st').1 ∧
        (measure_ crypto codec cparams atask st).2 =
          (measure_ crypto codec cparams atask st').2) := by
  intro st'
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st with hast
  have hspi : SendProofInvar st.nodes := hctx.1
  have hpv : PendingVotesInvar codec st := hstab0.2.2.1
  have hpc : PendingCertificatesInvar codec st := hstab0.2.2.2
  have hlive :
      AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm :=
    hstab0.1
  have hnodes : NodesInvar crypto addr codec st := hinv.1
  have hpmi : PendingMessagesInvar codec st := hinv.2.2.1
  have hlen' : st'.nodes.length = st.nodes.length :=
    next_length crypto (addr := addr) codec st tr
  have hhon := (next_honest crypto (addr := addr) codec st tr).2
  have hcs := computeSend_monotonic crypto (addr := addr) codec cparams st tr h hinv
    (stable_signed_votes crypto (addr := addr) codec cparams st tr h hinv hctx.2.1
      hstab0.2.1) hsend
  set send := AbstractRelayedVote.computeSend ast.nodes with hsend_def
  set L := interpretLeader st.nodes with hL
  have hL' : interpretLeader st'.nodes = L := by
    simp only [st', hL, interpretLeader, invBInterpretParams crypto (addr := addr) codec st tr,
      next_length crypto (addr := addr) codec st tr]
  obtain ⟨hLl, hLs⟩ : L < st.nodes.length ∧ st.nodes[L]!.isSome = true := hl
  have hl' : LeaderHonestNodes st'.nodes := by
    unfold LeaderHonestNodes
    rw [hL', hlen', next_is_some crypto (addr := addr) codec st tr]
    exact ⟨hLl, hLs⟩
  have hdests' : st'.nodes[atask.dest]!.isSome = true := by
    rw [next_is_some crypto (addr := addr) codec st tr]; exact hdests
  have hsendAt : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send = send := fun i hi hs =>
    unanimousSend_at codec cparams st i hi hs hstab0.2.1 huna
  have hsendAt' : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send.isSome = true := fun i hi hs => by
    rw [hsendAt i hi hs]; exact hsend
  have hnoret : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      ¬ (CRetiring st tr ∧ (match (generalizing := false) tr with
        | .local_ d _ _ => d = i | .global _ => False)) := by
    intro i hi hs ⟨hc, hm⟩
    apply retiring_unstable crypto (addr := addr) codec cparams st tr hinv hc _ hstab'
    cases tr with
    | global g => exact hm.elim
    | local_ d ctx l =>
      simp only at hm ⊢
      rw [hm]; exact ⟨hi, hs, hsendAt' i hi hs⟩
  have hfacts := fun i hi hs => stepsNodeFacts crypto (addr := addr) codec st tr i
    (stepsRetireFalse st tr i (hnoret i hi hs))
  have hpos := tkMeasurePos crypto (addr := addr) codec cparams atask st h hinv hdest hdests
    hctx hstab0 ⟨hLl, hLs⟩ hsend huna hrecv hvr
  have hM := tkEMeasureEq crypto codec cparams atask st _ rfl hstab0 hsend hdest
      hdests ⟨hLl, hLs⟩
  have hM' := tkEMeasureEq crypto codec cparams atask st' send hcs.symm
    hstab' hsend (by rw [hlen']; exact hdest) hdests' hl'
  rw [hM, hM']
  rw [hM] at hpos
  simp only [hL', hlen'] at hpos ⊢
  rw [← hL] at hpos ⊢
  rw [← hast] at hpos ⊢
  rw [← hsend_def] at hpos ⊢
  have hnc : st.nodes[atask.dest]!.get!.cert.isSome = false :=
    stepsCertNoneOfRecv codec cparams st atask.dest hdest hdests hrecv
  have hdvp : st.nodes[atask.dest]!.get!.vproof.isSome = true :=
    hspi atask.dest ⟨hdest, hdests⟩ (hsendAt' _ hdest hdests)
  have hLvp : st.nodes[L]!.get!.vproof.isSome = true :=
    hspi L ⟨hLl, hLs⟩ (hsendAt' _ hLl hLs)
  by_cases hLc : st.nodes[L]!.get!.cert.isSome = true
  ·
    have hLc' : st'.nodes[L]!.get!.cert.isSome = true := by
      rw [(hfacts L hLl hLs).2.2.2.2.1 hLc]; exact hLc
    have e1 : st.nodes[L]!.get!.cert.isNone = false := by simpa using hLc
    have e2 : st'.nodes[L]!.get!.cert.isNone = false := by simpa using hLc'
    have e3 : st.nodes[atask.dest]!.get!.cert.isNone = true := by
      simpa using hnc
    simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    have hdL : atask.dest ≠ L := by
      intro he; rw [he] at hnc; rw [hnc] at hLc; exact Bool.false_ne_true hLc
    by_cases hdc' : st'.nodes[atask.dest]!.get!.cert.isNone = true
    swap
    · left
      simp only [hdc', Bool.false_eq_true, ↓reduceIte]
      exact hpos
    simp only [hdc', ↓reduceIte]
    have hdc'' : st'.nodes[atask.dest]!.get!.cert.isSome = false := by
      simpa using hdc'
    set ec := firstPendingCertificateBetween codec st.sched.pendingm st.nodes
      atask.dest L with hec_def
    set er := firstPendingRetryBetween codec st.sched.pendingm st.nodes L
      atask.dest with her_def
    set ec' := firstPendingCertificateBetween codec st'.sched.pendingm
      st'.nodes atask.dest L with hec'_def
    set er' := firstPendingRetryBetween codec st'.sched.pendingm st'.nodes L
      atask.dest with her'_def
    by_cases hec : ec.isSome = true
    ·
      have hmem : ec.get! ∈ pendingCertificatesBetween codec st.sched.pendingm
          atask.dest L :=
        stepsFirstPendingCertificateMem codec _ _ _ _ _
          (Option.some_get! _ hec).symm
      by_cases hin : ec.get! ∈ pendingCertificatesBetween codec
          st'.sched.pendingm atask.dest L
      · have hst : ec = ec' :=
          firstPendingCertificateBetween_stable crypto (addr := addr) codec st tr atask.dest L
            hpmi hpc h (hnoret L hLl hLs) ⟨hec, hin⟩
        right
        rw [← hst]
        simp only [hec, ↓reduceIte, and_self, and_true]
        intro hf
        have hmem' := hmem
        simp only [pendingCertificatesBetween, Finset.mem_filter] at hmem'
        have hf' := hf hmem'.1
        rcases tr with g | ⟨d, ctx, l⟩
        · exact hf'.elim
        · cases l with
          | message created lsrc msg presigs =>
            obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
            have := receive_pending_certificate_adopt_alternate crypto (addr := addr) codec
              cparams st (.local_ d ctx (.message created lsrc msg presigs))
              ec.get! atask.dest L h (hnoret _ hdest hdests) hnodes hpc hmem
              ⟨by rw [hd, hmem'.2.2.1], by rw [hs, hmem'.2.1], hm, hc, hp⟩
              hdest hdests hLl hLs hnc (Or.inl hdvp) (Or.inr ⟨hL, hpls⟩) (fun _ => hdvp)
            have e : d = atask.dest := by rw [hd, hmem'.2.2.1]
            subst e
            simp only at this
            rw [this] at hdc''; exact absurd hdc'' (by decide)
          | _ => exact hf'.elim
      · exfalso
        have := receive_pending_certificate_adopt crypto (addr := addr) codec cparams st tr
          ec.get! atask.dest L h (hnoret _ hdest hdests) hnodes hpc hmem hin
          hdest hdests hLl hLs hnc (Or.inl hdvp) (Or.inr ⟨hL, hpls⟩) (fun _ => hdvp)
        rcases tr with g | ⟨d, ctx, l⟩
        · exact this.elim
        · cases l with
          | message created lsrc msg presigs =>
            obtain ⟨rfl, -, hcs'⟩ := this
            rw [hcs'] at hdc''; exact absurd hdc'' (by decide)
          | _ => exact this.elim
    ·
      simp only [hec, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have her : er.isSome = true := by
        by_contra hc; simp [hc] at hpos
      simp only [her, ↓reduceIte] at hpos ⊢
      by_cases hec' : ec'.isSome = true
      · left; simp only [hec', ↓reduceIte]; omega
      simp only [hec', Bool.false_eq_true, ↓reduceIte]
      have hmem1 : er.get! ∈ pendingRetriesBetween codec st.sched.pendingm L
          atask.dest :=
        stepsFirstPendingRetryMem codec _ _ _ _ _ (Option.some_get! _ her).symm
      by_cases hin : er.get! ∈ pendingRetriesBetween codec st'.sched.pendingm
          L atask.dest
      · have hst : er = er' :=
          firstPendingRetryBetween_stable crypto (addr := addr) codec st tr L atask.dest hpmi
            hpv h hdest hdests ⟨her, hin⟩
        right
        rw [← hst]
        simp only [her, ↓reduceIte, and_self, and_true]
        intro hf
        have hmem' := hmem1
        simp only [pendingRetriesBetween, Finset.mem_filter] at hmem'
        have hf' := hf hmem'.1
        have hin' := hin
        simp only [pendingRetriesBetween, Finset.mem_filter] at hin'
        rcases tr with g | ⟨d, ctx, l⟩
        · exact hf'.elim
        · cases l with
          | message created lsrc msg presigs =>
            obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
            have heq : er.get! = EnumeratedNetwork.MessageEvent.mk
                created d lsrc msg
                (EnumeratedNetwork.presigsMessages presigs) := by
              rw [hd, hc, hs, hm, hp]
            have hne : lsrc ≠ d := by
              rw [hs, hd, hmem'.2.1, hmem'.2.2.1]; exact hdL
            exact tkDeliveredGone crypto (addr := addr) codec st d ctx created lsrc msg
              presigs hne (heq ▸ hin'.1)
          | _ => exact hf'.elim
      · exfalso
        have := receive_pending_retry_cert crypto (addr := addr) codec cparams st tr er.get!
          atask.dest L h (hnoret L hLl hLs) hnodes hpmi hpc hmem1 hin hdest
          hdests hLl hLs hLc
        exact hec' this
  ·
    have e1 : st.nodes[L]!.get!.cert.isNone = true := by
      cases hcc : st.nodes[L]!.get!.cert with
      | none => rfl
      | some _ => rw [hcc] at hLc; exact absurd rfl hLc
    simp only [e1, ↓reduceIte] at hpos ⊢
    have hhon' : AbstractRelayedVote.seqHonest st'.nodes =
        AbstractRelayedVote.seqHonest st.nodes := hhon
    simp only [hhon'] at hpos ⊢
    set data := codec.enc
        (RelayedVoteImplementation.Message.rawVote send.get!) with hdata
    set hpart := AbstractRelayedVote.seqHonest st.nodes with hhpart
    set n := st.nodes.length with hn
    set node := st.nodes[L]!.get! with hnode
    set node' := st'.nodes[L]!.get! with hnode'
    set voters :=
        (if h : data ∈ node.voters then node.voters.get data h else []) with
      hvoters
    set voters' :=
        (if h : data ∈ node'.voters then node'.voters.get data h else []) with
      hvoters'
    set hvpart := Partition.and_ hpart (voterPartition n voters) with hhvpart
    set hvpart' := Partition.and_ hpart (voterPartition n voters') with
      hhvpart'
    set hsize := Partition.count hpart with hhsize
    set hvsize := Partition.count hvpart with hhvsize
    set hvsize' := Partition.count hvpart' with hhvsize'
    set src := SeqUtil.find (Partition.compl_ hvpart hpart) with hsrc
    set src' := SeqUtil.find (Partition.compl_ hvpart' hpart) with hsrc'
    set evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes
        L src with hevt
    set evt2 := firstPendingCertificateBetween codec st.sched.pendingm
        st.nodes L src with hevt2
    set evt1 := firstPendingRetryBetween codec st.sched.pendingm st.nodes src
        L with hevt1
    set evt' := firstPendingVoteBetween codec st'.sched.pendingm st'.nodes
        L src' with hevt'
    set evt2' := firstPendingCertificateBetween codec st'.sched.pendingm
        st'.nodes L src' with hevt2'
    set evt1' := firstPendingRetryBetween codec st'.sched.pendingm st'.nodes
        src' L with hevt1'
    set left := (if hvsize ≤ hsize then hsize - hvsize else 0) with hleft
    set left' := (if hvsize' ≤ hsize then hsize - hvsize' else 0) with hleft'
    have hge : 3 + left + left ≤ (if evt.isSome = true then
        (3 + left + left, EnumeratedNetwork.Task.messageF evt.get!)
      else if evt2.isSome = true then
        (3 + left + left, EnumeratedNetwork.Task.messageF evt2.get!)
      else if evt1.isSome = true then
        (3 + left + left + 1, EnumeratedNetwork.Task.messageF evt1.get!)
      else (0, EnumeratedNetwork.Task.tickF)).1 := by
      split_ifs at hpos ⊢ <;> simp only at hpos ⊢ <;> omega
    by_cases hLc' : st'.nodes[L]!.get!.cert.isSome = true
    ·
      left
      have e2 : st'.nodes[L]!.get!.cert.isNone = false := by simpa using hLc'
      simp only [e2, Bool.false_eq_true, ↓reduceIte]
      refine lt_of_lt_of_le ?_ hge
      split_ifs <;> simp only <;> omega
    have e2 : st'.nodes[L]!.get!.cert.isNone = true := by simpa using hLc'
    simp only [e2, ↓reduceIte]
    have hhl : hpart.length = n := by simp
        [hpart, n, EnumeratedNetwork.honestNodes]
    have hvl : (voterPartition n voters).length = n := by simp [voterPartition]
    have hvl' : (voterPartition n voters').length = n := by
      simp [voterPartition]
    have hsub :=
      (Partition.and_sub hpart (voterPartition n voters) (by omega)).1
    have hsub' :=
      (Partition.and_sub hpart (voterPartition n voters') (by omega)).1
    have hle : hvsize ≤ hsize := Partition.less_eq _ _ hsub
    have hle' : hvsize' ≤ hsize := Partition.less_eq _ _ hsub'
    have hur : left = 0 → ast.nodes[L]!.get!.recv.isSome = true :=
      (unanimous_received crypto (addr := addr) codec cparams st L data ⟨hLl, hLs⟩
        (hnodes _ ⟨hLl, hLs⟩) hinv.2.2.2.1).2.2
    have hLrecv : ast.nodes[L]!.get!.recv.isSome = false := by
      have hcf : st.nodes[L]!.get!.cert.isSome = false :=
        Bool.eq_false_iff.2 hLc
      have := (interp_nodesAt codec cparams st L).2 hLs
      show (ProofBuilder.interpretNodes interpretNode codec cparams
        st)[L]!.get!.recv.isSome = false
      rw [this]
      simp only [interpretNodeHelper, hcf, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none]
    have hleft0 : left ≠ 0 := by
      intro h0; have := hur h0
      rw [hLrecv] at this; exact absurd this (by simp)
    have hlt : hvsize < hsize := by
      simp only [left, hle, ↓reduceIte] at hleft0; omega
    obtain ⟨hsrcl0, hsrcn⟩ : src < (Partition.compl_ hvpart hpart).length ∧
        (Partition.compl_ hvpart hpart)[src]! = true :=
      witness_partition_helper hpart (voterPartition n voters) (by omega) hlt
    have hsrch : hpart[src]! = true :=
      decompose_partition_helper src hpart (voterPartition n voters)
        (by omega) ⟨hsrcl0, hsrcn⟩
    have hsrcl : src < st.nodes.length := by
      have : (Partition.compl_ hvpart hpart).length = n := by
        rw [(Partition.compl_spec hvpart hpart).1 hsub, hhl]
      omega
    have hsrcs : st.nodes[src]!.isSome = true := by
      rw [hhpart, stepsSeqHonestAt _ _ hsrcl] at hsrch; exact hsrch
    have hssend : st.nodes[src]!.get!.send = send := hsendAt src hsrcl hsrcs
    have hssend' : st.nodes[src]!.get!.send.isSome = true :=
      hsendAt' src hsrcl hsrcs
    have hsvp := hspi src ⟨hsrcl, hsrcs⟩ hssend'
    have hdataS : codec.enc (.rawVote st.nodes[src]!.get!.send.get!) =
        data := by rw [hssend]
    have hnv : src ∉ node.votes := by
      intro hv
      obtain ⟨hl1, hl2, -, hl4⟩ :=
        voter_received_in_partition crypto (addr := addr) codec cparams st node L
        src hv (hnodes _ ⟨hLl, hLs⟩) hsrcl hsrcs hssend hstab0.2.1
        (hvr L hLl hLs src hv hsrcl hsrcs)
      have hl2' : hvpart[src]! = true := by rw [hl4, hdataS] at hl2; exact hl2
      have h4 : (Partition.compl_ hvpart hpart)[src]! =
          (!(hpart[src]! && (voterPartition n voters)[src]!) && hpart[src]!) :=
        (stepsNhvpartAt hpart (voterPartition n voters) (by omega)
            src (by omega)).2
      have h3 : hvpart[src]! =
          (hpart[src]! && (voterPartition n voters)[src]!) :=
        (stepsAndAt hpart (voterPartition n voters) (by omega) src (by omega)).2
      rw [hsrcn, ← h3, hl2'] at h4
      simp at h4
    have hLnc : st.nodes[L]!.get!.cert.isSome = false := Bool.eq_false_iff.2 hLc
    have hgrow : Partition.sub_ hvpart hvpart' = true := by
      by_cases hrr : ∃ ctx l, tr = .local_ L ctx l ∧ ctx.retire () = true
      · obtain ⟨ctx, l, htr, hr⟩ := hrr
        rcases nextNode_at crypto (addr := addr) codec st tr L with heq |
            ⟨ctx', l', htr', -, -, hok, -⟩
        · have hnn : node' = node := by
            show st'.nodes[L]!.get! = st.nodes[L]!.get!
            rw [show st'.nodes[L]! = st.nodes[L]! from heq]
          rw [hhvpart', hvoters', hnn]
          exact (Partition.sub_iff _ _).2 ⟨rfl, fun _ _ _ hi => hi⟩
        · rw [htr] at htr'
          cases htr'
          have := stepsRetireFalse st tr L (hnoret L hLl hLs) ctx l htr
            (htr ▸ hok)
          rw [hr] at this; exact absurd this (by simp)
      · have := voterPartition_growth crypto (addr := addr) codec cparams st tr L data
            hLl hLs (by
          intro hm
          cases tr with
          | global g => exact hm
          | local_ d ctx l =>
            obtain ⟨hd, hr⟩ := hm
            exact hrr ⟨ctx, l, by rw [hd], hr⟩)
        simp only at this
        rw [hlen'] at this
        exact this
    have hge' : hvsize ≤ hvsize' := Partition.less_eq _ _ hgrow
    have hlleft : left = hsize - hvsize := by simp [left, hle]
    have hlleft' : left' = hsize - hvsize' := by simp [left', hle']
    by_cases hll : hvsize' = hvsize
    swap
    ·
      left
      have : hvsize < hvsize' := lt_of_le_of_ne hge' (Ne.symm hll)
      refine lt_of_lt_of_le ?_ hge
      split_ifs <;> simp only <;> omega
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
    have hevt'eq : evt' = firstPendingVoteBetween codec st'.sched.pendingm
        st'.nodes L src := by rw [hevt', hsrceq]
    have hevt2'eq : evt2' = firstPendingCertificateBetween codec
        st'.sched.pendingm st'.nodes L src := by rw [hevt2', hsrceq]
    have hevt1'eq : evt1' = firstPendingRetryBetween codec st'.sched.pendingm
        st'.nodes src L := by rw [hevt1', hsrceq]
    have hmiss : (Partition.compl_ (Partition.and_ hpart
        (voterPartition n voters')) hpart)[src]! = true := by
      show (Partition.compl_ hvpart' hpart)[src]! = true
      rw [hveq]; exact hsrcn
    have hLnret := hnoret L hLl hLs
    have hsnret := hnoret src hsrcl hsrcs
    by_cases he : evt.isSome = true
    ·
      have hmem : evt.get! ∈ pendingVotesBetween codec st.sched.pendingm L
          src :=
        stepsFirstPendingVoteMem codec _ _ _ _ _ (Option.some_get! _ he).symm
      have hrecv' : ∀ e, e ∈ pendingVotesBetween codec st.sched.pendingm L
          src → e ∈ pendingVotesBetween codec st'.sched.pendingm L src := by
        intro e he'
        by_contra hin
        have := tkERecvVote crypto (addr := addr) codec cparams st tr e L src h hLnret hnodes
          hpmi hpv hspi he' hin hLl hLs hLvp hsrcl hsrcs hssend' hnv hLnc hL
        simp only at this
        rw [hdataS, hlen'] at this
        rw [this] at hmiss
        exact absurd hmiss (by simp)
      have hst : evt = evt' := by
        rw [hevt'eq]
        exact firstPendingVoteBetween_stable crypto (addr := addr) codec st tr L src hpmi hpv
          h hsnret ⟨he, hrecv' _ hmem⟩
      right
      rw [← hst]
      simp only [he, ↓reduceIte, and_self, and_true]
      intro hf
      have := tkERecvVoteAlt crypto (addr := addr) codec cparams st tr evt.get! L src h
        hLnret hnodes hpmi hpv hspi hmem hf hLl hLs hLvp hsrcl hsrcs hssend'
        hnv hLnc hL
      simp only at this
      rw [hdataS, hlen'] at this
      rw [this] at hmiss
      exact absurd hmiss (by simp)
    have he' : evt.isNone = true := by
      cases hc : evt with
      | none => rfl
      | some _ => rw [hc] at he; exact absurd rfl he
    have he0 : (pendingVotesBetween codec st.sched.pendingm L src).card = 0 :=
      no_firstPendingVoteBetween codec st L src h hpmi hpv he'
        ⟨hsrcl, hsrcs, hssend'⟩ hsvp ⟨hLl, hLs⟩
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hge ⊢
    by_cases he2 : evt2.isSome = true
    ·
      have hmem2 : evt2.get! ∈ pendingCertificatesBetween codec
          st.sched.pendingm L src :=
        stepsFirstPendingCertificateMem codec _ _ _ _ _
          (Option.some_get! _ he2).symm
      have hsc : st.nodes[src]!.get!.cert.isSome = true := by
        have hm' := hmem2
        simp only [pendingCertificatesBetween, Finset.mem_filter] at hm'
        obtain ⟨hp, hes, hed, hdec, hcm⟩ := hm'
        have := (hpc _ ⟨hp, by rw [hes]; exact hsrcl, by rw [hes]; exact hsrcs,
          by rw [hed]; exact hLl, by rw [hed]; exact hLs, hdec⟩ hcm).1
        rw [hes] at this
        exact this
      have hev' : evt'.isSome = false := by
        have hc0 := tkNoNewVote crypto (addr := addr) codec st tr h L src hsc hssend' he0
        rw [hevt'eq]
        simp only [firstPendingVoteBetween]
        rw [ite_eq_right (fun hc => by
          have := hc.2.2.2
          change 0 < (pendingVotesBetween codec st'.sched.pendingm L src).card
            at this
          rw [hc0] at this; exact absurd this (by decide))]
        rfl
      simp only [hev', he2, Bool.false_eq_true, ↓reduceIte] at hge ⊢
      by_cases hin : evt2.get! ∈ pendingCertificatesBetween codec
          st'.sched.pendingm L src
      · have hst : evt2 = evt2' := by
          rw [hevt2'eq]
          exact firstPendingCertificateBetween_stable crypto (addr := addr) codec st tr L src
            hpmi hpc h hsnret ⟨he2, hin⟩
        right
        rw [← hst]
        simp only [he2, ↓reduceIte, and_self, and_true]
        intro hf
        exact hLc' (tkRecvCertAlt crypto (addr := addr) codec cparams st tr evt2.get! L src
          h hLnret hnodes hpc hmem2 hf hLl hLs hsrcl hsrcs hLnc hLvp (Or.inl hL))
      · exfalso
        exact hLc' (tkRecvCert crypto (addr := addr) codec cparams st tr evt2.get! L src h
          hLnret hnodes hpc hmem2 hin hLl hLs hsrcl hsrcs hLnc hLvp (Or.inl hL))
    simp only [he2, Bool.false_eq_true, ↓reduceIte] at hge ⊢
    have he1 : evt1.isSome = true := by
      by_contra hc; simp [hc] at hge
    simp only [he1, ↓reduceIte] at hge ⊢
    by_cases hv' : evt'.isSome = true ∨ evt2'.isSome = true
    · left
      rcases hv' with hv' | hv'
      · simp only [hv', ↓reduceIte]; omega
      · by_cases hv'' : evt'.isSome = true
        · simp only [hv'', ↓reduceIte]; omega
        · simp only [hv'', hv', Bool.false_eq_true, ↓reduceIte]; omega
    have hv1 : evt'.isSome = false := by
      cases hc : evt'.isSome
      · rfl
      · exact absurd (Or.inl hc) hv'
    have hv2 : evt2'.isSome = false := by
      cases hc : evt2'.isSome
      · rfl
      · exact absurd (Or.inr hc) hv'
    simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte]
    have hmem1 : evt1.get! ∈ pendingRetriesBetween codec st.sched.pendingm src
        L :=
      stepsFirstPendingRetryMem codec _ _ _ _ _ (Option.some_get! _ he1).symm
    by_cases hin : evt1.get! ∈ pendingRetriesBetween codec st'.sched.pendingm
        src L
    · have hst : evt1 = evt1' := by
        rw [hevt1'eq]
        exact firstPendingRetryBetween_stable crypto (addr := addr) codec st tr src L hpmi hpv
          h hLl hLs ⟨he1, hin⟩
      right
      rw [← hst]
      simp only [he1, ↓reduceIte, and_self, and_true]
      intro hf
      have := tkERecvRetryAlt crypto (addr := addr) codec cparams st tr evt1.get! L src h
        hsnret hnodes hpmi hpv hspi hpc hmem1 hf hLl hLs hLvp hsrcl hsrcs
        hssend' hnv
      simp only at this
      rw [← hevt'eq, ← hevt2'eq] at this
      rcases this with h' | h'
      · rw [hv1] at h'; exact Bool.false_ne_true h'
      · rw [hv2] at h'; exact Bool.false_ne_true h'
    · exfalso
      have := receive_pending_retry crypto (addr := addr) codec cparams st tr evt1.get! L src
        h hsnret hnodes hpmi hpv hspi hpc hmem1 hin hLl hLs hLvp hsrcl hsrcs
        hssend' hnv
      simp only at this
      rw [← hevt'eq, ← hevt2'eq] at this
      rcases this with h' | h'
      · rw [hv1] at h'; exact Bool.false_ne_true h'
      · rw [hv2] at h'; exact Bool.false_ne_true h'

theorem leader_retiring_unstable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (hrel : LeaderCertRelayed codec st) (h2 : CRetiring st tr)
    (h3 : match tr with
      | .local_ dest _ _ =>
        dest = interpretLeader st.nodes ∧
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          st.nodes[dest]!.get!.cert.isSome = true
      | .global _ => False) :
    ¬ StableOk codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨hdL, hd, hsd, hc⟩ := h3
    obtain ⟨hr, ht⟩ := h2
    have hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
          ⟨hd, hsd, by cases l <;> simp_all⟩
    obtain ⟨hn, -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
    obtain ⟨-, -, -, f5, -⟩ :=
        stepRt_facts crypto st (.local_ dest ctx l) dest ctx
    have hnode : (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).nodes[dest]!.get! =
        RelayedVoteImplementation.init st.nodes[dest]!.get!.params := by
      rw [hn, handle_retire _ _ _ (by rw [f5]; exact hr)]
      rw [getElem!_pos _ dest (by simpa using hd)]; simp
    intro hst
    obtain ⟨env, henv, hsrc, hnr⟩ := hrel (hdL ▸ hd) (hdL ▸ hsd) (hdL ▸ hc)
    have hes : env.src = dest := hsrc.trans hdL.symm
    have := ((hst.2.1 env) ⟨invBSigned crypto (addr := addr) codec st _ henv,
      by rw [next_length, hes]; exact hd,
      by rw [next_is_some, hes]; exact hsd⟩).2 hnr
    rw [hes, hnode] at this
    simp [RelayedVoteImplementation.init] at this

theorem tkMeasurePosLH {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hdest : atask.dest < st.nodes.length)
    (hdests : st.nodes[atask.dest]!.isSome = true)
    (hstab0 : StableOk codec st)
    (hl : LeaderHonestNodes st.nodes) (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode
        st).nodes).isSome = true)
    (hrecv : (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode
      st).nodes[atask.dest]!.get!.recv.isNone = true)
    (hLc' : st.nodes[interpretLeader st.nodes]!.get!.cert.isSome = true)
    (hLvp : st.nodes[interpretLeader st.nodes]!.get!.vproof.isSome = true) :
    0 < (measure_ crypto codec cparams atask st).1 := by
  have hlive :
      AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm :=
      hstab0.1
  have hpv : PendingVotesInvar codec st := hstab0.2.2.1
  have hpc : PendingCertificatesInvar codec st := hstab0.2.2.2
  have hM := tkEMeasureEq crypto codec cparams atask st _ rfl hstab0 hsend hdest
      hdests hl
  rw [hM]
  simp only
  set L := interpretLeader st.nodes with hL
  obtain ⟨hLl, hLs⟩ : L < st.nodes.length ∧ st.nodes[L]!.isSome = true := hl
  have hpmi : PendingMessagesInvar codec st := hinv.2.2.1
  have hnc : st.nodes[atask.dest]!.get!.cert.isSome = false :=
    stepsCertNoneOfRecv codec cparams st atask.dest hdest hdests hrecv
  have hLc : st.nodes[L]!.get!.cert.isNone = false := by simpa using hLc'
  simp only [hLc, Bool.false_eq_true, ↓reduceIte,
    show st.nodes[atask.dest]!.get!.cert.isNone = true by simpa using hnc]
  have hnone :
      (firstPendingCertificateBetween codec st.sched.pendingm st.nodes
        atask.dest L).isSome = true ∨
      (firstPendingRetryBetween codec st.sched.pendingm st.nodes L
        atask.dest).isSome = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hc
    have h1 := no_firstPendingCertificateBetween codec st atask.dest L h hpmi
      hpc (by rw [hc.1]) ⟨hLl, hLs, hLc'⟩ hLvp
      ⟨hdest, hdests⟩
    have h2 := no_firstPendingRetryBetween codec st L atask.dest h hpmi hpv
      (by rw [hc.2]) ⟨hdest, hdests⟩
    rcases hlive.2 atask.dest ⟨hLl, hLs, hdest, hdests, hLc'⟩ with
      h3 | h3 | h3 <;> try simp only [← hL] at h3
    · omega
    · omega
    · rw [hnc] at h3; exact Bool.false_ne_true h3
  rcases hnone with he | he
  · simp only [he, ↓reduceIte]; omega
  · by_cases he' : (firstPendingCertificateBetween codec st.sched.pendingm
        st.nodes atask.dest L).isSome = true
    · simp only [he', ↓reduceIte]; omega
    · simp only [he', he, Bool.false_eq_true, ↓reduceIte]; omega

theorem tkStableStepLH {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hdest : atask.dest < st.nodes.length)
    (hdests : st.nodes[atask.dest]!.isSome = true)
    (hctx : CtxOk codec st) (hstab0 : StableOk codec st)
    (hstab' : StableOk codec (EnumeratedNetwork.nextState crypto addr
      (RelayedVoteImplementation.program.handle codec) st tr))
    (hl : LeaderHonestNodes st.nodes) (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode
        st).nodes).isSome = true)
    (hrecv : (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode
      st).nodes[atask.dest]!.get!.recv.isNone = true)
    (hpls : SchedSigsSigned st.sched)
    (hLc : st.nodes[interpretLeader st.nodes]!.get!.cert.isSome = true)
    (hvp : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.vproof.isSome = true)
    (hrel : LeaderCertRelayed codec st)
    (hnrd : ¬ (CRetiring st tr ∧
      (match (generalizing := false) tr with
        | .local_ d _ _ => d = atask.dest | .global _ => False))) :
    let st' := EnumeratedNetwork.nextState crypto addr
      (RelayedVoteImplementation.program.handle codec) st tr
    (measure_ crypto codec cparams atask st').1 <
        (measure_ crypto codec cparams atask st).1 ∨
      (¬ SimpleNetwork.Fair (measure_ crypto codec cparams atask st).2 st tr ∧
        (measure_ crypto codec cparams atask st).1 =
          (measure_ crypto codec cparams atask st').1 ∧
        (measure_ crypto codec cparams atask st).2 =
          (measure_ crypto codec cparams atask st').2) := by
  intro st'
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st with hast
  have hpv : PendingVotesInvar codec st := hstab0.2.2.1
  have hpc : PendingCertificatesInvar codec st := hstab0.2.2.2
  have hnodes : NodesInvar crypto addr codec st := hinv.1
  have hpmi : PendingMessagesInvar codec st := hinv.2.2.1
  have hlen' : st'.nodes.length = st.nodes.length :=
    next_length crypto (addr := addr) codec st tr
  have hcs := computeSend_monotonic crypto (addr := addr) codec cparams st tr h hinv
    (stable_signed_votes crypto (addr := addr) codec cparams st tr h hinv hctx.2.1
      hstab0.2.1) hsend
  set send := AbstractRelayedVote.computeSend ast.nodes with hsend_def
  set L := interpretLeader st.nodes with hL
  have hL' : interpretLeader st'.nodes = L := by
    simp only [st', hL, interpretLeader, invBInterpretParams crypto (addr := addr) codec st tr,
      next_length crypto (addr := addr) codec st tr]
  obtain ⟨hLl, hLs⟩ : L < st.nodes.length ∧ st.nodes[L]!.isSome = true := hl
  have hl' : LeaderHonestNodes st'.nodes := by
    unfold LeaderHonestNodes
    rw [hL', hlen', next_is_some crypto (addr := addr) codec st tr]
    exact ⟨hLl, hLs⟩
  have hdests' : st'.nodes[atask.dest]!.isSome = true := by
    rw [next_is_some crypto (addr := addr) codec st tr]; exact hdests
  have hnoretL : ¬ (CRetiring st tr ∧ (match (generalizing := false) tr with
      | .local_ d _ _ => d = L | .global _ => False)) := by
    intro ⟨hc, hm⟩
    apply leader_retiring_unstable crypto (addr := addr) codec st tr hrel hc _ hstab'
    cases tr with
    | global g => exact hm.elim
    | local_ d ctx l =>
      simp only at hm ⊢
      rw [hm]; exact ⟨rfl, hLl, hLs, hLc⟩
  have hfactsL := stepsNodeFacts crypto (addr := addr) codec st tr L
    (stepsRetireFalse st tr L hnoretL)
  have hLvp : st.nodes[L]!.get!.vproof.isSome = true := hvp L hLl hLs
  have hpos := tkMeasurePosLH crypto (addr := addr) codec cparams atask st h hinv hdest hdests
    hstab0 ⟨hLl, hLs⟩ hsend hrecv hLc hLvp
  have hM := tkEMeasureEq crypto codec cparams atask st _ rfl hstab0 hsend hdest
      hdests ⟨hLl, hLs⟩
  have hM' := tkEMeasureEq crypto codec cparams atask st' send hcs.symm
    hstab' hsend (by rw [hlen']; exact hdest) hdests' hl'
  rw [hM, hM']
  rw [hM] at hpos
  simp only [hL', hlen'] at hpos ⊢
  rw [← hL] at hpos ⊢
  rw [← hast] at hpos ⊢
  rw [← hsend_def] at hpos ⊢
  have hnc : st.nodes[atask.dest]!.get!.cert.isSome = false :=
    stepsCertNoneOfRecv codec cparams st atask.dest hdest hdests hrecv
  have hdvp : st.nodes[atask.dest]!.get!.vproof.isSome = true :=
    hvp atask.dest hdest hdests
  have hLc' : st'.nodes[L]!.get!.cert.isSome = true := by
    rw [hfactsL.2.2.2.2.1 hLc]; exact hLc
  have e1 : st.nodes[L]!.get!.cert.isNone = false := by simpa using hLc
  have e2 : st'.nodes[L]!.get!.cert.isNone = false := by simpa using hLc'
  have e3 : st.nodes[atask.dest]!.get!.cert.isNone = true := by
    simpa using hnc
  simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
  have hdL : atask.dest ≠ L := by
    intro he; rw [he] at hnc; rw [hnc] at hLc; exact Bool.false_ne_true hLc
  by_cases hdc' : st'.nodes[atask.dest]!.get!.cert.isNone = true
  swap
  · left
    simp only [hdc', Bool.false_eq_true, ↓reduceIte]
    exact hpos
  simp only [hdc', ↓reduceIte]
  have hdc'' : st'.nodes[atask.dest]!.get!.cert.isSome = false := by
    simpa using hdc'
  set ec := firstPendingCertificateBetween codec st.sched.pendingm st.nodes
    atask.dest L with hec_def
  set er := firstPendingRetryBetween codec st.sched.pendingm st.nodes L
    atask.dest with her_def
  set ec' := firstPendingCertificateBetween codec st'.sched.pendingm
    st'.nodes atask.dest L with hec'_def
  set er' := firstPendingRetryBetween codec st'.sched.pendingm st'.nodes L
    atask.dest with her'_def
  by_cases hec : ec.isSome = true
  ·
    have hmem : ec.get! ∈ pendingCertificatesBetween codec st.sched.pendingm
        atask.dest L :=
      stepsFirstPendingCertificateMem codec _ _ _ _ _
        (Option.some_get! _ hec).symm
    by_cases hin : ec.get! ∈ pendingCertificatesBetween codec
        st'.sched.pendingm atask.dest L
    · have hst : ec = ec' :=
        firstPendingCertificateBetween_stable crypto (addr := addr) codec st tr atask.dest L
          hpmi hpc h hnoretL ⟨hec, hin⟩
      right
      rw [← hst]
      simp only [hec, ↓reduceIte, and_self, and_true]
      intro hf
      have hmem' := hmem
      simp only [pendingCertificatesBetween, Finset.mem_filter] at hmem'
      have hf' := hf hmem'.1
      rcases tr with g | ⟨d, ctx, l⟩
      · exact hf'.elim
      · cases l with
        | message created lsrc msg presigs =>
          obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
          have := receive_pending_certificate_adopt_alternate crypto (addr := addr) codec
            cparams st (.local_ d ctx (.message created lsrc msg presigs))
            ec.get! atask.dest L h hnrd hnodes hpc hmem
            ⟨by rw [hd, hmem'.2.2.1], by rw [hs, hmem'.2.1], hm, hc, hp⟩
            hdest hdests hLl hLs hnc (Or.inl hdvp) (Or.inr ⟨hL, hpls⟩) (fun _ => hdvp)
          have e : d = atask.dest := by rw [hd, hmem'.2.2.1]
          subst e
          simp only at this
          rw [this] at hdc''; exact absurd hdc'' (by decide)
        | _ => exact hf'.elim
    · exfalso
      have := receive_pending_certificate_adopt crypto (addr := addr) codec cparams st tr
        ec.get! atask.dest L h hnrd hnodes hpc hmem hin
        hdest hdests hLl hLs hnc (Or.inl hdvp) (Or.inr ⟨hL, hpls⟩) (fun _ => hdvp)
      rcases tr with g | ⟨d, ctx, l⟩
      · exact this.elim
      · cases l with
        | message created lsrc msg presigs =>
          obtain ⟨rfl, -, hcs'⟩ := this
          rw [hcs'] at hdc''; exact absurd hdc'' (by decide)
        | _ => exact this.elim
  ·
    simp only [hec, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    have her : er.isSome = true := by
      by_contra hc; simp [hc] at hpos
    simp only [her, ↓reduceIte] at hpos ⊢
    by_cases hec' : ec'.isSome = true
    · left; simp only [hec', ↓reduceIte]; omega
    simp only [hec', Bool.false_eq_true, ↓reduceIte]
    have hmem1 : er.get! ∈ pendingRetriesBetween codec st.sched.pendingm L
        atask.dest :=
      stepsFirstPendingRetryMem codec _ _ _ _ _ (Option.some_get! _ her).symm
    by_cases hin : er.get! ∈ pendingRetriesBetween codec st'.sched.pendingm
        L atask.dest
    · have hst : er = er' :=
        firstPendingRetryBetween_stable crypto (addr := addr) codec st tr L atask.dest hpmi
          hpv h hdest hdests ⟨her, hin⟩
      right
      rw [← hst]
      simp only [her, ↓reduceIte, and_self, and_true]
      intro hf
      have hmem' := hmem1
      simp only [pendingRetriesBetween, Finset.mem_filter] at hmem'
      have hf' := hf hmem'.1
      have hin' := hin
      simp only [pendingRetriesBetween, Finset.mem_filter] at hin'
      rcases tr with g | ⟨d, ctx, l⟩
      · exact hf'.elim
      · cases l with
        | message created lsrc msg presigs =>
          obtain ⟨hd, hc, hs, hm, hp⟩ := hf'
          have heq : er.get! = EnumeratedNetwork.MessageEvent.mk
              created d lsrc msg
              (EnumeratedNetwork.presigsMessages presigs) := by
            rw [hd, hc, hs, hm, hp]
          have hne : lsrc ≠ d := by
            rw [hs, hd, hmem'.2.1, hmem'.2.2.1]; exact hdL
          exact tkDeliveredGone crypto (addr := addr) codec st d ctx created lsrc msg
            presigs hne (heq ▸ hin'.1)
        | _ => exact hf'.elim
    · exfalso
      have := receive_pending_retry_cert crypto (addr := addr) codec cparams st tr er.get!
        atask.dest L h hnoretL hnodes hpmi hpc hmem1 hin hdest
        hdests hLl hLs hLc
      exact hec' this

theorem leaderHoldsTask_of {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) (hLH : LeaderHoldsNodes st.nodes)
    (hrel : LeaderCertRelayed codec st) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.Nat_ interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        RelayedVoteImplementation.program
      (AbstractRelayedVote.Fair (validator crypto codec) crypto codec)
      (fun _ _ => True) atask st tr := by
  simp only [ProofBuilder.ReducedConditionsTaskAt]
  intro ⟨hinv, _⟩
  have hpls : SchedSigsSigned st.sched := hinv.2.2.2.2.1
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  by_cases hF : AbstractRelayedVote.Fair ((validator crypto) codec) crypto
      codec atask ast
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hF
  right
  simp only [AbstractRelayedVote.Fair, AbstractRelayedVote.FairHelper,
      not_imp] at hF
  obtain ⟨⟨⟨dn, hdn, hrecv', -⟩, hsend, -, hdl', hps, -, hnr⟩, -⟩ := hF
  obtain ⟨-, hLc, hvp⟩ := hLH
  have hnrd : ¬ (CRetiring st tr ∧
      (match (generalizing := false) tr with
        | .local_ d _ _ => d = atask.dest | .global _ => False)) := by
    rintro ⟨hc, hm⟩
    cases tr with
    | global g => exact hm.elim
    | local_ d ctx l =>
      simp only [NetworkAbstraction.filterTransition] at hnr hm
      simp at hnr
      have hc1 := hc.1
      simp [hnr hm] at hc1
  obtain ⟨hdl, hdis, hdneq⟩ := honestNode_iff_get!.1 hdn
  have hrecv : ast.nodes[atask.dest]!.get!.recv.isNone = true := hdneq ▸ hrecv'
  have hdest : atask.dest < st.nodes.length := by
    simpa [ast, ProofBuilder.interpretStateExtra, stepsInterpLen] using hdl
  have hdests : st.nodes[atask.dest]!.isSome = true := by
    have := (interp_nodesAt codec cparams st atask.dest).1
    simp only [ast, ProofBuilder.interpretStateExtra] at hdis
    rwa [this] at hdis
  have hctx : CtxOk codec st := by
    by_contra hc
    simp [ast, ProofBuilder.interpretStateExtra, interpretExtra,
        interpretDeadline, hc] at hdl'
  have hl : LeaderHonestNodes st.nodes := by
    by_contra hc
    simp [ast, ProofBuilder.interpretStateExtra, interpretExtra,
        interpretDeadline, hc] at hdl'
  have hstab0 : StableOk codec st := by
    simpa [ast, ProofBuilder.interpretStateExtra, interpretExtra] using hps
  by_cases hstab' : StableOk codec
      (EnumeratedNetwork.nextState crypto addr
          (RelayedVoteImplementation.program.handle codec) st tr)
  swap
  ·
    left
    have hM0 : measure_ crypto codec cparams atask
        (EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.program.handle codec) st tr) =
        (0, .tickF) := by
      simp only [measure_]
      rw [ite_eq_right (fun hc => hstab' hc.1)]
    rw [hM0]
    exact tkMeasurePosLH crypto (addr := addr) codec cparams atask st h hinv hdest hdests
      hstab0 hl hsend (by simpa [ast] using hrecv) hLc (hvp _ hl.1 hl.2)
  rcases tkStableStepLH crypto (addr := addr) codec cparams atask st tr h hinv hdest hdests hctx
      hstab0 hstab' hl hsend (by simpa [ast] using hrecv) hpls hLc hvp hrel hnrd with
    hlt | ⟨hnf', he1, he2⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨hnf', he1, he2⟩

def LeaderHoldsTask : Prop :=
  ∀ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce),
    Codec.Invertible codec → LeaderHoldsNodes st.nodes →
    ¬ AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)) →
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.Nat_ interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        RelayedVoteImplementation.program
      (AbstractRelayedVote.Fair (validator crypto codec) crypto codec)
      (fun _ _ => True) atask st tr

def LeaderCertRelayedHyp : Prop :=
  ∀ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature)),
    Invar crypto addr codec cparams st → LeaderHoldsNodes st.nodes →
    LeaderCertRelayed codec st

theorem leaderHoldsTask_of_relayed (hR : LeaderCertRelayedHyp) :
    LeaderHoldsTask := by
  intro Nonce crypto addr codec cparams atask st tr h hLH _
  have key := fun (hinv : Invar crypto addr codec cparams st) =>
    leaderHoldsTask_of crypto (addr := addr) codec cparams atask st tr h hLH
      (hR crypto addr codec cparams st hinv hLH)
  simp only [ProofBuilder.ReducedConditionsTaskAt] at key ⊢
  intro hpre
  exact key hpre.1 hpre

theorem leaderCertRelayedHyp_holds : LeaderCertRelayedHyp :=
  fun _ _ _ _ _ hinv _ => hinv.2.2.2.2.2.1

theorem leaderHoldsTask_holds : LeaderHoldsTask :=
  leaderHoldsTask_of_relayed leaderCertRelayedHyp_holds

theorem tkReachableTask {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.Nat_ interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        RelayedVoteImplementation.program
      (AbstractRelayedVote.Fair (validator crypto codec) crypto codec)
      (fun _ _ => True) atask st tr := by
  by_cases hLH : LeaderHoldsNodes st.nodes ∧ ¬ AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st))
  · exact leaderHoldsTask_holds crypto addr codec cparams atask st tr h hLH.1 hLH.2
  simp only [ProofBuilder.ReducedConditionsTaskAt]
  intro ⟨hinv, _⟩
  have hvr := votesRaw_of crypto (addr := addr) codec cparams st hinv
  have hpls : SchedSigsSigned st.sched := hinv.2.2.2.2.1
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  by_cases hF : AbstractRelayedVote.Fair ((validator crypto) codec) crypto
      codec atask ast
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hF
  right
  simp only [AbstractRelayedVote.Fair, AbstractRelayedVote.FairHelper,
      not_imp] at hF
  obtain ⟨⟨⟨dn, hdn, hrecv', -⟩, hsend, huna, hdl', hps, -, -⟩, -⟩ := hF
  replace huna : AbstractRelayedVote.UnanimousSend ast.nodes
      (AbstractRelayedVote.computeSend ast.nodes) :=
    huna.elim id (fun hl => by_contra (fun hu =>
      hLH ⟨(exCLeaderHoldsIff codec cparams st).1 hl, hu⟩))
  obtain ⟨hdl, hdis, hdneq⟩ := honestNode_iff_get!.1 hdn
  have hrecv : ast.nodes[atask.dest]!.get!.recv.isNone = true := hdneq ▸ hrecv'
  have hdest : atask.dest < st.nodes.length := by
    simpa [ast, ProofBuilder.interpretStateExtra, stepsInterpLen] using hdl
  have hdests : st.nodes[atask.dest]!.isSome = true := by
    have := (interp_nodesAt codec cparams st atask.dest).1
    simp only [ast, ProofBuilder.interpretStateExtra] at hdis
    rwa [this] at hdis
  have hctx : CtxOk codec st := by
    by_contra hc
    simp [ast, ProofBuilder.interpretStateExtra, interpretExtra,
        interpretDeadline, hc] at hdl'
  have hl : LeaderHonestNodes st.nodes := by
    by_contra hc
    simp [ast, ProofBuilder.interpretStateExtra, interpretExtra,
        interpretDeadline, hc] at hdl'
  have hstab0 : StableOk codec st := by
    simpa [ast, ProofBuilder.interpretStateExtra, interpretExtra] using hps
  by_cases hstab' : StableOk codec
      (EnumeratedNetwork.nextState crypto addr
          (RelayedVoteImplementation.program.handle codec) st tr)
  swap
  ·
    left
    have hM0 : measure_ crypto codec cparams atask
        (EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.program.handle codec) st tr) =
        (0, .tickF) := by
      simp only [measure_]
      rw [ite_eq_right (fun hc => hstab' hc.1)]
    rw [hM0]
    exact tkMeasurePos crypto (addr := addr) codec cparams atask st h hinv hdest hdests hctx
      hstab0 hl hsend huna (by simpa [ast] using hrecv) hvr
  rcases tkStableStep crypto (addr := addr) codec cparams atask st tr h hinv hdest hdests hctx
      hstab0 hstab' hl hsend huna (by simpa [ast] using hrecv) hvr hpls with
    hlt | ⟨hnf', he1, he2⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨hnf', he1, he2⟩

theorem reachable_task_unanimous {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) (h3 :
      let st' := EnumeratedNetwork.nextState crypto addr
        (RelayedVoteImplementation.program.handle codec) st tr
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let ftr := NetworkAbstraction.filterTransition st tr
      let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
          (AbstractRelayedVote.ExtraTransition Private) :=
        { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
      let amu := (measure_ crypto codec cparams atask st).1
      let _ctask := (measure_ crypto codec cparams atask st).2
      let amu' := (measure_ crypto codec cparams atask st').1
      let _ctask' := (measure_ crypto codec cparams atask st').2
      let send := AbstractRelayedVote.computeSend ast.nodes
      ¬ AbstractRelayedVote.Fair ((validator crypto) codec) crypto codec atask
        ast atr ∧ amu ≤ amu' ∧
      send.isSome = true ∧
      AbstractRelayedVote.UnanimousSend ast.nodes send ∧
      atask.dest < st.nodes.length ∧
      st.nodes[atask.dest]!.isSome = true ∧
      AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm) :
    let st' := EnumeratedNetwork.nextState crypto addr
      (RelayedVoteImplementation.program.handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ftr := NetworkAbstraction.filterTransition st tr
    let _atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    let amu := (measure_ crypto codec cparams atask st).1
    let ctask := (measure_ crypto codec cparams atask st).2
    let amu' := (measure_ crypto codec cparams atask st').1
    let ctask' := (measure_ crypto codec cparams atask st').2
    let _send := AbstractRelayedVote.computeSend ast.nodes
    amu = amu' ∧ ctask = ctask' ∧ ¬ SimpleNetwork.Fair ctask st tr := by
  intro st' ast ftr atr amu ctask amu' ctask' send
  obtain ⟨hF, hle, -⟩ := h3
  have hT := tkReachableTask crypto (addr := addr) codec cparams atask st tr h1
  simp only [ProofBuilder.ReducedConditionsTaskAt] at hT
  rcases hT ⟨h2, trivial⟩ with hf | hlt | ⟨hnf, he, hc⟩
  · exact absurd hf hF
  · simp only [Orders.Nat_, Order.NatLess] at hlt
    omega
  · exact ⟨he, hc, hnf⟩

theorem reachable_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.Nat_ interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        RelayedVoteImplementation.program
      (AbstractRelayedVote.Fair (validator crypto codec) crypto codec)
      (fun _ _ => True) atask st tr :=
  tkReachableTask crypto (addr := addr) codec cparams atask st tr h

theorem voterIDs_bound (size : NodeID) (voters : List (NodeID × Signature))
    (h : RelayedVoteImplementation.checkCertificateVoterIDs size
        voters = true) : (RelayedVoteImplementation.voterIDs voters).card ≤
      Partition.count (voterPartition size voters) := by
  rw [voterPartitionCount]
  apply Finset.card_le_card
  intro x hx
  have hx' := hx
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hx'
  obtain ⟨i, hi, rfl⟩ := hx'
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨(checkCertificateVoterIDsIff size voters).1 h i hi, hx⟩

theorem decodeVoteAnywaySome {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : (decodeVoteAnyway crypto codec msg sigs).isSome = true) :
    ∃ src data proof val, codec.dec msg = some (.vote src data proof) ∧
      sigs.length = 1 ∧ codec.dec data = some (.rawVote val) ∧
      decodeVoteAnyway crypto codec msg sigs =
        some { src := src, raw := data, val := val, proof := proof } := by
  unfold decodeVoteAnyway at h ⊢
  cases hm : codec.dec msg with
  | none => simp [hm] at h
  | some m =>
    cases m with
    | rawVote => simp [hm] at h
    | retry => simp [hm] at h
    | certificate => simp [hm] at h
    | vote src data proof =>
      by_cases hs : sigs.length = 1
      · cases hv : codec.dec data with
        | none => simp [hm, hs, hv] at h
        | some m' =>
          cases m' with
          | vote => simp [hm, hs, hv] at h
          | retry => simp [hm, hs, hv] at h
          | certificate => simp [hm, hs, hv] at h
          | rawVote val =>
            by_cases hsig :
                EnumeratedNetwork.ValidSig crypto src data (sigs[0]'(by omega))
            · exact ⟨src, data, proof, val, rfl, hs, hv, by simp [hs, hv, hsig]⟩
            · simp [hm, hs, hv, hsig] at h
      · simp [hm, hs] at h

theorem newCertificateValid_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractRelayedVote.NewCertificateValid codec (validator crypto codec)
      ast.extra.params.view ast.extra.priv := by
  intro ast id msg sigs hdec
  simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra,
    interpretPrivate,
    validator, voteNewCertificate, privateCheckCertificate] at hdec ⊢
  obtain ⟨src, data, proof, val, hm, hs, hv, hd⟩ :=
      decodeVoteAnywaySome crypto codec msg sigs hdec
  simp only [hd, Option.get!_some, ne_eq, not_true_eq_false, ↓reduceIte]
  intro hlen
  simp only [voteNewCertificateHelper] at hlen ⊢
  split_ifs at hlen ⊢ with c1 c2 c3 c3
  all_goals try (simp at hlen; done)
  · obtain ⟨hsrcv, hsrc, hver, hsm⟩ := c3
    obtain ⟨_, _, _, _, _, _, _, hcoll, -, -⟩ := h2.1 id ⟨c1.1, c1.2.1⟩
    obtain ⟨hsub, hcnt, hvinv⟩ := hcoll data c2
    rw [Dafny.Map.get_eq_get! _ _ c2] at hsm ⊢
    refine ndDVerifyAppend codec _ _ data _ src _ val hcnt ?_ ?_
        hsrc hver hsm hv
    · intro hm'
      exact hsrcv ((Dafny.Map.mem_keys _ _).1 (hsub hm'))
    · intro i hi
      exact ⟨(hvinv i hi).1, (hvinv i hi).2⟩
  · obtain ⟨_, hsrc, hver, hsm⟩ := c3
    refine ndDVerifyAppend codec _ _ data [] src _ val ?_ (by simp [
      RelayedVoteImplementation.voterIDs]) (by simp) hsrc hver hsm hv
    rw [voterPartitionCount]
    simp [RelayedVoteImplementation.voterIDs]

theorem qyDecodeExclusive {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) :
    AbstractRelayedVote.DecodeExclusive (validator crypto codec) := by
  intro msg sigs h
  obtain ⟨src, data, proof, val, hm, -⟩ :=
    decodeVoteAnywaySome crypto codec msg sigs h
  simp [validator, decodeCertAnyway, hm]

theorem qyInterpAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (id : Nat) (node : SNode) (hid : id < st.nodes.length)
    (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    id < ast.nodes.length ∧
      ast.nodes[id]! = some (interpretNodeHelper codec st id node) := by
  intro ast
  refine
      ⟨by simp [ast, ProofBuilder.interpretStateExtra, stepsInterpLen, hid], ?_⟩
  simp only [ast, ProofBuilder.interpretStateExtra,
    stepsInterpAt codec cparams st id hid, hn, Option.map_some]

theorem qyLeaderIff {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : Nat) (node : SNode)
    (hni : NodeInvar crypto addr codec st id node) :
    RelayedVoteImplementation.isLeader node = true ↔
      AbstractRelayedVote.IsLeader (interpretParams st.nodes) st.nodes.length
        id := by
  obtain ⟨hp, hsize, hid, -⟩ := hni
  simp only [RelayedVoteImplementation.isLeader,
    RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
    AbstractRelayedVote.IsLeader, AbstractRelayedVote.leaderOf, ← hp, hsize,
    hid, beq_iff_eq]

theorem qyCertFromLeaderIff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : RelayedNetwork.State) (id : Nat) (node : SNode)
    (hlead : RelayedVoteImplementation.isLeader node = true ↔
      AbstractRelayedVote.IsLeader (interpretParams st.nodes) st.nodes.length id)
    (hL : RelayedVoteImplementation.leader node = interpretLeader st.nodes)
    (msg : Runtime.Message) (sigs : List Signature) :
    RelayedVoteImplementation.certificateFromLeader node
        (EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed) msg sigs = true ↔
      AbstractRelayedVote.IsLeader (interpretParams st.nodes) st.nodes.length id ∨
        privateFromLeader crypto ({ nodes := st.nodes, signed := st.sched.signed } : Private)
          (AbstractRelayedVote.leaderOf (interpretParams st.nodes) st.nodes.length)
          msg sigs := by
  rw [← hlead]
  simp only [RelayedVoteImplementation.certificateFromLeader, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, privateFromLeader, hL, interpretLeader]

theorem qyEnterViewOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node)
    (hni : NodeInvar crypto addr codec st id node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto
                     (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    AbstractRelayedVote.NowEnterViewOk (validator crypto codec) codec
      ast.nodes ast.extra.params ast.extra.priv
      id evt (RelayedVoteImplementation.checkEnterView codec node input) := by
  intro ast input unseal_
  obtain ⟨hl, ha⟩ := qyInterpAt codec cparams st id node hid hn
  have hlead := qyLeaderIff crypto (addr := addr) codec st id node hni
  have hcfl := qyCertFromLeaderIff crypto st id node hlead
    (stepsLeaderEq crypto codec st id node hni)
  obtain ⟨-, hsize, -, -, -, -, -, -, hcv, -⟩ := hni
  simp only [ast] at *
  rw [AbstractRelayedVote.nowEnterViewOkAt_old]
  simp only [ha, hl, Option.isSome_some, Option.get!_some, true_and,
    interpretNodeHelper]
  simp only [ProofBuilder.interpretStateExtra, interpretExtra, interpretPrivate,
      stepsInterpLen]
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  cases hv : node.vproof with
  | some vp => simp [RelayedVoteImplementation.checkEnterView, hv]
  | none =>
    have hc : node.cert = none := by
      cases hcc : node.cert with
      | none => rfl
      | some c => simp [hcc, hv] at hcv
    cases evt with
    | message msg sigs =>
      simp only [RelayedVoteImplementation.checkEnterView, hv,
        Option.isNone_none, ↓reduceIte, input]
      cases hm : codec.dec msg with
      | none =>
        simp [RelayedVoteImplementation.processNewVoteHelper2, hm,
          AbstractRelayedVote.AcceptVoteHelper,
          AbstractRelayedVote.AcceptCertificateMessageHelper]
      | some m =>
        cases m with
        | rawVote => simp [RelayedVoteImplementation.processNewVoteHelper2, hm,
            AbstractRelayedVote.AcceptVoteHelper,
            AbstractRelayedVote.AcceptCertificateMessageHelper, validator,
            decodeVoteAnyway, decodeCertAnyway]
        | retry => simp [RelayedVoteImplementation.processNewVoteHelper2, hm,
            AbstractRelayedVote.AcceptVoteHelper,
            AbstractRelayedVote.AcceptCertificateMessageHelper, validator,
            decodeVoteAnyway, decodeCertAnyway]
        | certificate votedata voters proof =>
          have hdc : decodeCertAnyway codec msg sigs =
              some (votedata, voters, proof) := by
            simp [decodeCertAnyway, hm]
          have hdv : decodeVoteAnyway crypto codec msg sigs = none := by
            simp [decodeVoteAnyway, hm]
          simp only [RelayedVoteImplementation.processNewVoteHelper2, hm, hc,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            AbstractRelayedVote.AcceptVoteHelper,
            AbstractRelayedVote.AcceptCertificateMessageHelper,
            AbstractRelayedVote.messageProof, validator, hdc, hdv,
            privateCheckCertificate, hsize, ne_eq,
            not_true_eq_false, Option.isSome_some, Option.get!_some,
            RelayedVoteAPI.checkViewProof, EphemeralVoteAPI.checkViewProof,
            RuntimeLibrary.futureOptionBool, false_and, false_or, true_and]
          cases hp : proof with
          | none => simp
          | some p =>
            simp only [Option.isSome_some, Option.get!_some, true_and]
            cases hu : unseal_ p () with
            | none => simp
            | some v =>
              have hc := hcfl msg sigs
              cases hX : RelayedVoteImplementation.certificateFromLeader node
                  (EnumeratedNetwork.verify crypto
                    (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed) msg sigs <;>
                simp only [hX, Bool.false_eq_true, false_iff, true_iff] at hc <;>
              cases RelayedVoteImplementation.verifyCertificate codec
                  (EnumeratedNetwork.verify crypto
                      (EnumeratedNetwork.honestNodes st.nodes)
                    st.sched.signed) st.nodes.length
                  { votedata := votedata, voters := voters } () <;>
                first
                  | (simp [hX, hc]; done)
                  | simp (config := { contextual := true }) [hX, hc, hv, hlead]
        | vote src data proof =>
          have hdc : decodeCertAnyway codec msg sigs = none := by
            simp [decodeCertAnyway, hm]
          simp only [RelayedVoteImplementation.processNewVoteHelper2, hm,
            AbstractRelayedVote.AcceptVoteHelper,
            AbstractRelayedVote.AcceptCertificateMessageHelper, validator,
            hdc, Option.isSome_none, Bool.false_eq_true, false_and,
              decodeVoteAnyway, PrivateAccept,
            PrivateAcceptHelper, RelayedVoteImplementation.processNewVote,
            RelayedVoteImplementation.processNewVoteHelper, hpn,
              hv, hid, hsize, ← hlead]
          have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
          by_cases c0 : RelayedVoteImplementation.isLeader node = true
          swap; · simp [c0]
          by_cases c1 : src ∈ node.votes
          · simp [c0, c1]
          by_cases c2 : src ≥ st.nodes.length
          · simp [c0, c1, c2]
          by_cases c3 : sigs.length = 1
          swap; · simp [c0, c1, c2, c3]
          cases proof with
          | none => simp [c0, c1, c2, c3]
          | some pf =>
            cases hd : codec.dec data with
            | none => simp [c0, c1, c2, c3, hc]
            | some m' =>
              cases m' with
              | vote => simp [c0, c1, c2, c3, hc]
              | retry => simp [c0, c1, c2, c3, hc]
              | certificate => simp [c0, c1, c2, c3, hc]
              | rawVote val =>
                by_cases cv :
                    EnumeratedNetwork.verify crypto
                        (EnumeratedNetwork.honestNodes st.nodes)
                    st.sched.signed src data sigs[0]! () = true
                · have hvs : EnumeratedNetwork.ValidSig crypto src data
                    sigs[0]! := by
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
                    simp [c0, c1, c2, c3, hc, cv, hu,
                      RelayedVoteAPI.checkViewProof,
                      EphemeralVoteAPI.checkViewProof,
                        RuntimeLibrary.futureOptionBool]
                  | some v =>
                    simp [c0, c1, c2, c3, hc, cv, hu, hvs, hsn', c2',
                      AbstractRelayedVote.messageProof,
                      decodeVoteAnyway, hm, hd, RelayedVoteAPI.checkViewProof,
                      EphemeralVoteAPI.checkViewProof,
                        RuntimeLibrary.futureOptionBool]
                · have h0 : sigs[0]! = sigs[0]'(by omega) :=
                      getElem!_pos sigs 0 (by omega)
                  rw [h0] at cv
                  simp [c0, c1, c2, c3, hc, cv]
    | _ => simp [RelayedVoteImplementation.checkEnterView, hv,
        RelayedVoteImplementation.processNewVoteHelper2]

theorem fromLeaderHeld_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (h1 : Codec.Invertible codec) :
    AbstractRelayedVote.FromLeaderHeld (validator crypto codec)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st) := by
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st with hast
  intro hps node msg sigs hh hdc hfl
  generalize hldr : AbstractRelayedVote.leaderOf ast.extra.params
    ast.nodes.length = ldr at hh hfl
  obtain ⟨hl, hs, hg⟩ := honestNode_iff_get!.1 hh
  have hlen : ast.nodes.length = st.nodes.length := stepsInterpLen codec cparams st
  rw [hlen] at hl
  have hat : ast.nodes[ldr]! = st.nodes[ldr]!.map (interpretNodeHelper codec st ldr) :=
    stepsInterpAt codec cparams st ldr hl
  have hstab : StableOk codec st := by
    simpa [ast, ProofBuilder.interpretStateExtra, interpretExtra] using hps
  cases hn : st.nodes[ldr]! with
  | none => rw [hat, hn] at hs; simp at hs
  | some n0 =>
    rw [hat, hn] at hg
    simp only [Option.map_some, Option.get!_some] at hg
    subst hg
    have hhon : (EnumeratedNetwork.honestNodes st.nodes)[ldr]! = true := by
      rw [getElem!_pos _ ldr (by simp [EnumeratedNetwork.honestNodes]; exact hl)]
      simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
      rw [← getElem!_pos st.nodes ldr hl, hn]; rfl
    obtain ⟨-, hv⟩ := hfl
    simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra,
      interpretPrivate, EnumeratedNetwork.verify, decide_eq_true_eq] at hv
    have hmem := hv.2 ⟨by simp [EnumeratedNetwork.honestNodes]; exact hl, hhon⟩
    have hsome : st.nodes[ldr]!.isSome = true := by rw [hn]; rfl
    have hraw : ¬ IsRawEnv codec ⟨ldr, msg⟩ := by
      rintro ⟨v, hvm⟩
      have hi := h1 (.rawVote v)
      simp only [Codec.invertibleFor, beq_iff_eq] at hi
      simp only [validator, decodeCertAnyway] at hdc
      simp only at hvm
      rw [hvm, hi] at hdc
      simp at hdc
    have hc := ((hstab.2.1 ⟨ldr, msg⟩ ⟨hmem, hl, hsome⟩).2 hraw).2.1
    rw [hn] at hc
    simp only [Option.get!_some] at hc
    simp [interpretNodeHelper, hc]

theorem qyValid {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (h1 : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto
                     (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    (ast.extra.ctxok = true ∧
        ¬ (id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true ∧
          ast.nodes[id]!.get!.retired = true) →
      AbstractRelayedVote.NowSendableMessageOk (validator crypto codec)
        codec ast.nodes ast.extra.params ast.extra.priv id evt
          (RelayedVoteImplementation.checkSendableMessage codec node input)) →
    AbstractRelayedVote.CheckCertificateSecure ast.extra
      (RelayedVoteImplementation.checkCertificate codec node input)
      (AbstractRelayedVote.computeSend ast.nodes) →
    AbstractRelayedVote.CheckCertificateCorrect
      (privateCheckCertificate crypto codec) ast →
    AbstractRelayedVote.QueryValid ((validator crypto) codec) codec ast id evt
      (RelayedVoteImplementation.interfaceHelper codec node input) := by
  intro ast input hS hSec hCorr
  have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [hpn] at hni
  have hev := qyEnterViewOk crypto (addr := addr) codec cparams st id node evt sign hid hn hni
  obtain ⟨hpar, hsize, -⟩ := hni
  have hview : node.params.view = (interpretParams st.nodes).view := by
    rw [← hpar]
  obtain ⟨hl, ha⟩ := qyInterpAt codec cparams st id node hid hn
  refine ⟨fun ⟨h1, h2⟩ => hS
    ⟨h1, fun ⟨a, b, c⟩ => h2 ⟨_, honestNode_iff_get!.2 ⟨a, b, rfl⟩, c⟩⟩,
    hev, ?_, ?_, ?_, hSec, hCorr, ?_, privateAccept_equivalence crypto codec,
    newCertificateValid_ok crypto (addr := addr) codec cparams st h1 hinv,
    privateCheckCertificate_decodes crypto codec _,
    qyDecodeExclusive crypto codec, fromLeaderHeld_ok crypto codec cparams st h1⟩
  · intro hc; exact absurd ⟨_, honestNode_iff_get!.2 ⟨hl, by rw [ha]; rfl, rfl⟩⟩
        hc
  · intro n hn'
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn'
    simp only [ast] at ha ⊢
    rw [ha]
    simp only [Option.get!_some, interpretNodeHelper,
      RelayedVoteImplementation.interface,
      RelayedVoteImplementation.interfaceHelper,
        RelayedVoteImplementation.getCertificate,
      RelayedVoteImplementation.getViewProof]
    refine ⟨?_, ?_⟩
    · cases hc : node.cert with
      | none => rfl
      | some c => simp [hview]
    · have key : ∀ x : Option (ViewProof × ViewValue × Option ValueCertificate),
          (match x with | some v => some v.1 | none => none) =
            if x.isSome = true then some x.get!.1 else none := by
        intro x; cases x <;> rfl
      exact key _
  · simp only [RelayedVoteImplementation.interface,
      RelayedVoteImplementation.interfaceHelper,
        RelayedVoteImplementation.getCertificate,
      RelayedVoteImplementation.hasCertificate]
    cases node.cert <;> rfl
  · intro cert
    simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra,
      interpretPrivate,
      validator, privateCheckCertificate, RelayedVoteImplementation.interface,
      RelayedVoteImplementation.interfaceHelper,
        RelayedVoteImplementation.checkCertificate,
      RelayedVoteImplementation.checkCertificateHelper, hview, hsize, input]
    split_ifs <;> rfl

theorem qyProcessSome (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (node : SNode) (verify : Verifier) (evt : Event)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ)
    (h : (RelayedVoteImplementation.processNewVote codec node verify evt
        pfcheck).isSome = true) :
    ∃ msg sigs src data proof val, evt = .message msg sigs ∧
      codec.dec msg = some (.vote src data proof) ∧
      RelayedVoteImplementation.isLeader node = true ∧ src ∉ node.votes ∧
      src < node.params.size ∧ sigs.length = 1 ∧
        ¬ (node.vproof = none ∧ proof = none) ∧
      codec.dec data = some (.rawVote val) ∧
        verify src data sigs[0]! () = true ∧
      (node.vproof = none → pfcheck proof.get! () = true) ∧
      RelayedVoteImplementation.processNewVote codec node verify evt pfcheck =
        some (val,
            (if hd : data ∈ node.voters then node.voters.get data hd else []) ++
            [(src, sigs[0]!)], Quorum.supermajority node.params.size ((if hd :
              data ∈ node.voters then node.voters.get data hd else []) ++
              [(src, sigs[0]!)]).length && node.cert.isNone, proof,
            if node.vproof.isSome then node.vproof.get!.1 else proof.get!) := by
  simp only [RelayedVoteImplementation.processNewVote,
    RelayedVoteImplementation.processNewVoteHelper] at h ⊢
  cases evt with
  | message msg sigs =>
    cases hm : codec.dec msg with
    | none => simp [hm] at h
    | some m =>
      cases m with
      | rawVote => simp [hm] at h
      | retry => simp [hm] at h
      | certificate => simp [hm] at h
      | vote src data proof =>
        simp only [hm] at h ⊢
        by_cases c0 : RelayedVoteImplementation.isLeader node = true
        swap; · simp [c0] at h
        simp only [c0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases c1 : src ∈ node.votes
        · simp [c1] at h
        by_cases c2 : src ≥ node.params.size
        · simp [c1, c2] at h
        by_cases c3 : sigs.length = 1
        swap; · simp [c1, c2, c3] at h
        by_cases c4v : node.vproof.isNone = true
        · simp [c1, c2, c3, c4v] at h
        have c4' : node.vproof.isNone = false := Bool.eq_false_iff.mpr c4v
        have c4 : ¬ (node.vproof = none ∧ proof = none) := by
          intro hc; simp [hc.1] at c4v
        by_cases c5 : node.cert.isSome = true
        · simp [c1, c2, c3, c4', c5] at h
        have c5' : node.cert.isSome = false := by simpa using c5
        cases hd : codec.dec data with
        | none => simp [c1, c2, c3, c4', c5', hd] at h
        | some m' =>
          cases m' with
          | vote => simp [c1, c2, c3, c4', c5', hd] at h
          | retry => simp [c1, c2, c3, c4', c5', hd] at h
          | certificate => simp [c1, c2, c3, c4', c5', hd] at h
          | rawVote val =>
            simp only [c1, c2, c3, c4', c5', hd, ↓reduceIte, ne_eq,
              not_true_eq_false, Bool.false_eq_true] at h ⊢
            by_cases hok : (verify src data sigs[0]! () &&
                (if node.vproof.isSome = true then RuntimeLibrary.futureTrue
                  else pfcheck proof.get!) ()) = true
            · simp only [hok, ↓reduceIte] at h ⊢
              refine ⟨msg, sigs, src, data, proof, val, rfl, hm, trivial, c1,
                Nat.lt_of_not_le c2, c3, c4, hd, ?_, ?_, rfl⟩
              · simp only [Bool.and_eq_true] at hok; exact hok.1
              · intro hv; simp only [Bool.and_eq_true, hv, Option.isSome_none]
                    at hok
                simpa using hok.2
            · simp only [hok, Bool.false_eq_true, ↓reduceIte,
                  Option.isSome_none] at h
  | _ => simp at h

theorem qyDecodeEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (msg : Runtime.Message) (sigs : List Signature) (src : NodeID)
    (data : Runtime.Message) (proof : Option ViewProof) (val : ViewValue)
    (hm : codec.dec msg = some (.vote src data proof)) (hs : sigs.length = 1)
    (hd : codec.dec data = some (.rawVote val))
    (hv : EnumeratedNetwork.ValidSig crypto src data sigs[0]!) :
    decodeVoteAnyway crypto codec msg sigs =
      some { src := src, raw := data, val := val, proof := proof } := by
  rw [getElem!_pos sigs 0 (by omega)] at hv
  simp [decodeVoteAnyway, hm, hs, hd, hv]

theorem qyVlistFacts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (id : Nat) (node : SNode) (data : Runtime.Message) (src : NodeID)
    (sig : Signature)
    (hni : NodeInvar crypto addr codec st id node) (hsrc : src ∉ node.votes)
    (hsl : src < st.nodes.length)
    (hver : EnumeratedNetwork.verify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      src data sig () = true) :
    let vlist := if h : data ∈ node.voters then node.voters.get data h else []
    Partition.count (voterPartition st.nodes.length (vlist ++ [(src, sig)])) =
      vlist.length + 1 ∧
    AllVotersVerified crypto st
      { votedata := data, voters := vlist ++ [(src, sig)] } ∧
    (vlist ≠ [] → node.votes.size ≠ 0) := by
  intro vlist
  obtain ⟨-, -, -, -, -, -, -, hcoll, -, -⟩ := hni
  have key :
      Partition.count (voterPartition st.nodes.length vlist) = vlist.length ∧
      RelayedVoteImplementation.voterIDs vlist ⊆ node.votes.keys ∧
      NodeVotersInvar crypto st data vlist := by
    by_cases hd : data ∈ node.voters
    · have := hcoll data hd
      simp only [vlist, hd, dite_true, Dafny.Map.get_eq_get! _ _ hd]
      exact ⟨this.2.1, this.1, this.2.2⟩
    · simp only [vlist, hd, dite_false]
      refine ⟨?_, ?_, fun i hi => absurd hi (by simp)⟩
      · rw [voterPartitionCount]; simp [RelayedVoteImplementation.voterIDs]
      · intro x hx; simp [RelayedVoteImplementation.voterIDs] at hx
  obtain ⟨hcnt, hsub, hvinv⟩ := key
  have hsrcv : src ∉ RelayedVoteImplementation.voterIDs vlist := fun hm =>
    hsrc ((Dafny.Map.mem_keys _ _).1 (hsub hm))
  refine ⟨?_, ?_, ?_⟩
  · rw [increment_voterPartition _ vlist src sig hsrcv hsl, hcnt]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < vlist.length
    · have := (hvinv i hil).1
      simp only at this ⊢
      rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil]
      rw [getElem!_pos vlist i hil] at this
      exact this
    · simp only
      rw [getElem!_pos _ i (by simp; omega),
          List.getElem_append_right (by omega)]
      simpa [show i - vlist.length = 0 by omega] using hver
  · intro hne
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hmem : x.1 ∈ RelayedVoteImplementation.voterIDs vlist := by
      simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
      exact ⟨0, by rw [hx]; simp, by rw [hx]; simp⟩
    have := hsub hmem
    rw [Dafny.Map.size_eq_card_keys]
    exact Finset.card_ne_zero.2 ⟨_, this⟩

theorem qySeqHonest {T : Type} (l : List (Option T)) :
    AbstractRelayedVote.seqHonest l = EnumeratedNetwork.honestNodes l := rfl

theorem qyVerifyAppend {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (id : Nat) (node : SNode) (data : Runtime.Message) (src : NodeID)
    (sig : Signature) (val : ViewValue)
    (hni : NodeInvar crypto addr codec st id node) (hsrc : src ∉ node.votes)
    (hsl : src < st.nodes.length)
    (hver : EnumeratedNetwork.verify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      src data sig () = true) (hsm : Quorum.supermajority st.nodes.length
      ((if hd : data ∈ node.voters then node.voters.get data hd else []).length
        + 1) = true) (hd : codec.dec data = some (.rawVote val)) :
    RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      st.nodes.length
      { votedata := data,
        voters := (if hd : data ∈ node.voters then node.voters.get data hd
          else []) ++ [(src, sig)] } () = some val := by
  obtain ⟨-, -, -, -, -, -, -, hcoll, -, -⟩ := hni
  by_cases hdm : data ∈ node.voters
  · obtain ⟨hsub, hcnt, hvinv⟩ := hcoll data hdm
    simp only [hdm, dite_true] at hsm ⊢
    rw [Dafny.Map.get_eq_get! _ _ hdm] at hsm ⊢
    refine ndDVerifyAppend codec _ _ data _ src _ val hcnt ?_ ?_ hsl hver hsm hd
    · intro hm'
      exact hsrc ((Dafny.Map.mem_keys _ _).1 (hsub hm'))
    · intro i hi
      exact ⟨(hvinv i hi).1, (hvinv i hi).2⟩
  · simp only [hdm, dite_false] at hsm ⊢
    refine ndDVerifyAppend codec _ _ data [] src _ val ?_ (by simp [
      RelayedVoteImplementation.voterIDs]) (by simp) hsl hver hsm hd
    rw [voterPartitionCount]
    simp [RelayedVoteImplementation.voterIDs]

theorem qySendableOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (h1 : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hctx : CtxOk codec st) (hnret : ¬ RetiredOf codec st id node)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto
                     (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    AbstractRelayedVote.NowSendableMessageOk (validator crypto codec)
      codec ast.nodes ast.extra.params ast.extra.priv id evt
        (RelayedVoteImplementation.checkSendableMessage codec node input) := by
  intro ast input pfcheck
  have hsp : SendProofInvar st.nodes := hctx.1
  have hsv : SignedVotesInvar codec st := hctx.2.1
  have hso : sendOf codec st id node = node.send := by
    cases hs : node.send with
    | some v => simp [sendOf, hs]
    | none =>
      unfold sendOf
      rw [ite_eq_right (by rw [hs]; simp)]
      cases hc : chooseVote codec (signedBy st id) id with
      | none => rfl
      | some w => exact absurd ⟨by simp [hs], by simp [hc]⟩ hnret
  have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [hpn] at hni
  have hni' := hni
  have hlead := qyLeaderIff crypto (addr := addr) codec st id node hni
  have hcfl := qyCertFromLeaderIff crypto st id node hlead
    (stepsLeaderEq crypto codec st id node hni)
  obtain ⟨hpar, hsize, -, hvp0, -, -, -, -, hcv, -⟩ := hni'
  have hview : node.params.view = (interpretParams st.nodes).view := by
    rw [← hpar]
  obtain ⟨hl, ha⟩ := qyInterpAt codec cparams st id node hid hn
  have hlen : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, stepsInterpLen]
  have hpriv :
      ast.extra.priv = { nodes := st.nodes, signed := st.sched.signed } := rfl
  have hparams : ast.extra.params = interpretParams st.nodes := rfl
  rw [AbstractRelayedVote.nowSendableMessageOkAt_old]
  rw [ha]
  simp only [hlen, hpriv, hparams, Option.isSome_some, Option.get!_some,
    true_and, interpretNodeHelper, hso]
  set send := AbstractRelayedVote.computeSend ast.nodes with hsend
  cases evt with
  | message msg sigs =>
    cases hm : codec.dec msg with
    | none =>
      simp [RelayedVoteImplementation.checkSendableMessage, input, hm,
        AbstractRelayedVote.AcceptCertificateHelper,
        AbstractRelayedVote.AcceptVoteHelper,
        AbstractRelayedVote.AcceptRelayedCertificateHelper,
        AbstractRelayedVote.AcceptCertificateMessageHelper]
    | some m =>
      cases m with
      | rawVote =>
        simp [RelayedVoteImplementation.checkSendableMessage, input, hm,
          AbstractRelayedVote.AcceptCertificateHelper,
          AbstractRelayedVote.AcceptVoteHelper,
          AbstractRelayedVote.AcceptRelayedCertificateHelper,
          AbstractRelayedVote.AcceptCertificateMessageHelper, validator,
          decodeVoteAnyway, decodeCertAnyway]
      | retry =>
        simp [RelayedVoteImplementation.checkSendableMessage, input, hm,
          AbstractRelayedVote.AcceptCertificateHelper,
          AbstractRelayedVote.AcceptVoteHelper,
          AbstractRelayedVote.AcceptRelayedCertificateHelper,
          AbstractRelayedVote.AcceptCertificateMessageHelper, validator,
          decodeVoteAnyway, decodeCertAnyway]
      | certificate votedata voters proof =>
        have hdc : decodeCertAnyway codec msg sigs =
            some (votedata, voters, proof) := by
          simp [decodeCertAnyway, hm]
        have hdv : decodeVoteAnyway crypto codec msg sigs = none := by
          simp [decodeVoteAnyway, hm]
        have hgs : ∀ val, RelayedVoteImplementation.verifyCertificate codec
            (EnumeratedNetwork.verify crypto
                (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed) st.nodes.length
            { votedata := votedata, voters := voters } () = some val →
            send = some val := fun val hv =>
          verifiedCertificate_global_send crypto (addr := addr) codec cparams st _ val h1
            hinv hsv hv
        simp only [RelayedVoteImplementation.checkSendableMessage, input, hm,
          RelayedVoteImplementation.processNewCertificate,
          AbstractRelayedVote.AcceptCertificateHelper,
          AbstractRelayedVote.AcceptVoteHelper,
          AbstractRelayedVote.AcceptRelayedCertificateHelper,
          AbstractRelayedVote.AcceptCertificateMessageHelper,
          AbstractRelayedVote.messageProof, validator, hdc, hdv,
          privateCheckCertificate, hsize, ne_eq, not_true_eq_false,
          Option.isSome_some, Option.isSome_none, Option.get!_some,
          Bool.false_eq_true, false_and, true_and, ↓reduceIte,
          qySeqHonest]
        cases hc : node.cert with
        | some c => simp
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            Option.isNone_none, true_and]
          cases hV : RelayedVoteImplementation.verifyCertificate codec
              (EnumeratedNetwork.verify crypto
                  (EnumeratedNetwork.honestNodes st.nodes)
                st.sched.signed) st.nodes.length
              { votedata := votedata, voters := voters } () with
          | none => simp
          | some val =>
            have hs := hgs val hV
            simp only [hs, Option.isSome_some, Option.get!_some, true_and]
            have hc := hcfl msg sigs
            cases hX : RelayedVoteImplementation.certificateFromLeader node
                  (EnumeratedNetwork.verify crypto
                    (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed) msg sigs <;>
              simp only [hX, Bool.false_eq_true, false_iff, true_iff] at hc
            all_goals (
              cases hvp : node.vproof with
              | some vp => simp [hview, hid, hV, RuntimeLibrary.futureTrue, hX, hc]
              | none =>
                cases proof with
                | none => simp [hX, hc]
                | some pf =>
                  cases hpf : pfcheck pf () <;>
                    cases hL : RelayedVoteImplementation.isLeader node <;>
                    (simp [hview, hid, hpf, hV, hX, hL, ← hlead] at hc ⊢) <;>
                    (try exact hc))
      | vote src data proof =>
        have hdc : decodeCertAnyway codec msg sigs = none := by
          simp [decodeCertAnyway, hm]
        have hcs : RelayedVoteImplementation.checkSendableMessage codec node
            input pfcheck = RelayedVoteImplementation.checkSendableVote codec
              node input pfcheck := by
          simp [RelayedVoteImplementation.checkSendableMessage, input, hm]
        rw [hcs]
        simp only [AbstractRelayedVote.AcceptRelayedCertificateHelper,
          AbstractRelayedVote.AcceptCertificateMessageHelper, validator, hdc,
          Option.isSome_none, Bool.false_eq_true, false_and, and_false,
          or_false]
        set vlist :=
          (if hd : data ∈ node.voters then node.voters.get data hd else [])
          with hvlist
        set verify := EnumeratedNetwork.verify crypto
            (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed with hverify
        have fwd : (RelayedVoteImplementation.checkSendableVote codec node
            input pfcheck).isSome = true →
            RelayedVoteImplementation.isLeader node = true ∧
            src ∉ node.votes ∧ src < st.nodes.length ∧ sigs.length = 1 ∧
            ¬ (node.vproof = none ∧ proof = none) ∧
            ∃ val, codec.dec data = some (.rawVote val) ∧
            verify src data sigs[0]! () = true ∧
            (node.vproof = none → pfcheck proof.get! () = true) ∧
            Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
            node.cert = none ∧
            RelayedVoteImplementation.checkSendableVote codec node input
              pfcheck =
              some (val, if node.vproof.isSome then node.vproof.get!.1
                  else proof.get!,
                { view := node.params.view, votedata := data,
                  voters := vlist ++ [(src, sigs[0]!)] }) := by
          intro hc
          have hc' := hc
          simp only [RelayedVoteImplementation.checkSendableVote] at hc'
          have hres : (RelayedVoteImplementation.processNewVote codec node
              input.sys.verify input.evt pfcheck).isSome = true := by
            by_contra hno
            simp [hno] at hc'
          obtain ⟨msg', sigs', src', data', proof', val, hevt, hm', c0, c1, c2,
              c3, c4, hd, hv, hpf, heq⟩ :=
            qyProcessSome codec node input.sys.verify input.evt pfcheck hres
          simp only [input] at hevt
          cases hevt
          rw [hm] at hm'
          cases hm'
          simp only [RelayedVoteImplementation.checkSendableVote, heq] at hc ⊢
          simp only [input, hm, ← hvlist] at hc ⊢
          rw [hsize] at c2
          by_cases hq : (Quorum.supermajority node.params.size
              (vlist ++ [(src, sigs[0]!)]).length && node.cert.isNone) = true
          · simp only [Option.isSome_some, hq, Bool.and_self, ↓reduceIte,
                Option.get!_some]
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hq
            rw [hsize, List.length_append, List.length_singleton] at hq
            exact ⟨c0, c1, c2, c3, c4, val, hd, hv, hpf, hq.1, hq.2, rfl⟩
          · simp [] at hc
            exact absurd (by simp [hc.1, hc.2]) hq
        have cert_of : ∀ (sig : Signature) (val : ViewValue),
            src ∉ node.votes → src < st.nodes.length →
            codec.dec data = some (.rawVote val) →
            verify src data sig () = true →
            Quorum.supermajority st.nodes.length (vlist.length + 1) = true →
            send.isSome = true ∧ val = send.get! := by
          intro sig val c1 c2 hd hv hsm
          obtain ⟨hcnt, hall, -⟩ :=
              qyVlistFacts crypto (addr := addr) codec st id node data src sig hni c1 c2 hv
          have := certificate_matches_global_send crypto (addr := addr) codec cparams st
            { votedata := data, voters := vlist ++ [(src, sig)] } h1 hinv hsv
            (by rw [hcnt]; exact hsm) hall
          simp only [hd, Option.get!_some] at this
          exact ⟨(this ⟨val, rfl⟩).2.2.1, (this ⟨val, rfl⟩).2.2.2⟩
        have vp_of : ∀ (sig : Signature), src ∉ node.votes →
            src < st.nodes.length → verify src data sig () = true →
            Quorum.supermajority st.nodes.length (vlist.length + 1) = true →
            send.isSome = true → node.vproof.isSome = true := by
          intro sig c1 c2 hv hsm hss
          by_contra hnv
          have hnv' : node.vproof = none := by simpa using hnv
          have hz := hvp0 (by simp [hnv'])
          obtain ⟨-, -, hne⟩ :=
              qyVlistFacts crypto (addr := addr) codec st id node data src sig hni c1 c2 hv
          have hvl : vlist = [] := by by_contra h; exact hne h hz
          rw [hvl] at hsm
          simp only [List.length_nil, Quorum.supermajority, decide_eq_true_eq]
            at hsm
          have hid0 : id = 0 := by omega
          simp only [hsend, AbstractRelayedVote.computeSend_eq] at hss
          split_ifs at hss with hc
          · have hf : SeqUtil.find (SpecLibrary.honestMajorities
                (Partition.count (AbstractRelayedVote.seqHonest ast.nodes))
                (AbstractRelayedVote.nodesSends ast.nodes)) = id := by
              rw [hlen] at hc; omega
            rw [hf] at hss
            simp only [ast] at hss
            rw [ha] at hss
            simp only [Option.get!_some, interpretNodeHelper, hso] at hss
            have := hsp id ⟨hid, hsn⟩
            rw [hpn] at this
            exact hnv (this hss)
          · simp at hss
        refine ⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc => ?_⟩
        · obtain ⟨c0, c1, c2, c3, c4, val, hd, hv, hpf, hsm, hcert, heq⟩ :=
            fwd hc
          obtain ⟨hss, hval⟩ := cert_of sigs[0]! val c1 c2 hd hv hsm
          have hvs := vp_of sigs[0]! c1 c2 hv hsm hss
          have hvs' : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
            simp only
                [verify, EnumeratedNetwork.verify, decide_eq_true_eq] at hv
            exact hv.1
          have hdec :=
              qyDecodeEq crypto codec msg sigs src data proof val hm c3 hd hvs'
          refine ⟨hid, ?_⟩
          simp only [AbstractRelayedVote.AcceptCertificateHelper,
            AbstractRelayedVote.AcceptVoteHelper,
            PrivateAccept, PrivateAcceptHelper, voteNewCertificate,
              voteNewCertificateHelper,
            hdec, hm, Option.isSome_some, Option.get!_some, hpn, hsn, hid,
              hcert, hvs, hss, ← hlead, c0]
          have hres : (RelayedVoteImplementation.processNewVote codec node
              (EnumeratedNetwork.verify crypto
                  (EnumeratedNetwork.honestNodes st.nodes)
                st.sched.signed)
              (.message msg sigs) pfcheck).isSome = true := by
            by_contra hno
            simp [RelayedVoteImplementation.checkSendableVote, input, hno] at hc
          have hvn : node.vproof.isNone = false := by simpa using hvs
          have hv' : EnumeratedNetwork.verify crypto
              (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed src data (sigs[0]'(by omega)) () = true := by
            rw [← getElem!_pos sigs 0 (by omega)]; exact hv
          simp [hres, hvn, c1, c2, c3, hv', hsm, hval, qySeqHonest, ← hvlist]
        · obtain ⟨-, hc⟩ := hc
          simp only [AbstractRelayedVote.AcceptCertificateHelper,
            AbstractRelayedVote.AcceptVoteHelper, PrivateAccept,
              PrivateAcceptHelper,
            voteNewCertificate] at hc
          obtain ⟨hss, ⟨-, hdm, ⟨_, _, hacc⟩, hdecs, hsrc, hpfc⟩, hvs, hrecv,
              hnew, hval⟩ := hc
          rw [hpn] at hacc
          obtain ⟨msg', sigs', src', data', proof', val, hevt, hm', c0, c1, c2,
              c3, c4, hd, hv, hpf, heq⟩ := qyProcessSome codec node _ _ pfcheck
                hacc.2
          cases hevt
          rw [hm] at hm'
          cases hm'
          have hvs' : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
            simp only
                [EnumeratedNetwork.verify, decide_eq_true_eq] at hv; exact hv.1
          have hdec :=
              qyDecodeEq crypto codec msg sigs src data proof val hm c3 hd hvs'
          simp only [hdec, Option.get!_some] at hnew
          have hsm : Quorum.supermajority st.nodes.length
              (vlist.length + 1) = true := by
            by_contra hno
            simp only [voteNewCertificateHelper, hpn, ← hvlist, hno] at hnew
            simp at hnew
          have hcert : node.cert = none := by
            cases hcn : node.cert with
            | none => rfl
            | some c => simp [hcn] at hrecv
          simp only [RelayedVoteImplementation.checkSendableVote, input,
            heq, hsize, hcert, List.length_append, List.length_singleton,
            ← hvlist, hsm]
          simp
        · obtain ⟨c0, c1, c2, c3, c4, val, hd, hv, hpf, hsm, hcert, heq⟩ :=
            fwd hc
          obtain ⟨-, hval⟩ := cert_of sigs[0]! val c1 c2 hd hv hsm
          have hvs' : EnumeratedNetwork.ValidSig crypto src data sigs[0]! := by
            simp only
                [verify, EnumeratedNetwork.verify, decide_eq_true_eq] at hv
            exact hv.1
          have hdec :=
              qyDecodeEq crypto codec msg sigs src data proof val hm c3 hd hvs'
          have hver := qyVerifyAppend crypto (addr := addr) codec st id node data src sigs[0]!
            val hni c1 c2 hv hsm hd
          rw [heq]
          simp only [Option.get!_some, AbstractRelayedVote.messageProof, hdec,
            Option.isSome_some, ↓reduceIte, hview, true_and]
          refine ⟨hval, ?_⟩
          simp only [privateCheckCertificate, ne_eq, not_true_eq_false,
            ↓reduceIte, qySeqHonest]
          rw [hver, hval]
  | _ => simp [RelayedVoteImplementation.checkSendableMessage]

theorem qyNextNode {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (tr : RelayedNetwork.Transition Nonce) (id : Nat)
    (h1 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr
          (RelayedVoteImplementation.handle codec) st tr
    Invar crypto addr codec cparams st' ∧ id < st'.nodes.length ∧
      st'.nodes[id]! = some st'.nodes[id]!.get! ∧
      EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes
          st.nodes := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hs : st'.nodes[id]!.isSome = st.nodes[id]!.isSome :=
      next_is_some crypto (addr := addr) codec st tr id
  refine ⟨reachable_invar crypto (addr := addr) codec cparams st tr h1 h3, by
    rw [hlen]; exact h4.1, ?_, (next_honest crypto (addr := addr) codec st tr).1⟩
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
      (Partition.count (AbstractRelayedVote.seqHonest nodes)) = true)
    (hv : Quorum.supermajority nodes.length
      (RelayedVoteImplementation.voterIDs voters).card = true)
    (hids : RelayedVoteImplementation.checkCertificateVoterIDs nodes.length
        voters = true) :
    ∃ j, j < voters.length ∧ voters[j]!.1 < nodes.length ∧
      nodes[voters[j]!.1]!.isSome = true := by
  have hb := voterIDs_bound nodes.length voters hids
  have hl : (AbstractRelayedVote.seqHonest nodes).length =
      (voterPartition nodes.length voters).length := by
    simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
        voterPartition]
  simp only [Quorum.supermajority, decide_eq_true_eq] at hh hv
  obtain ⟨i, hi, ha, hb'⟩ := qyCountIntersect _ _ hl (by
    have : (AbstractRelayedVote.seqHonest nodes).length = nodes.length := by
      simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes]
    omega)
  have hil : i < nodes.length := by
    simpa [AbstractRelayedVote.seqHonest,
        EnumeratedNetwork.honestNodes] using hi
  rw [stepsVoterPartitionAt _ _ _ hil] at hb'
  rw [stepsSeqHonestAt _ _ hil] at ha
  simp only [decide_eq_true_eq, RelayedVoteImplementation.voterIDs,
      Dafny.Set.mem_ofFn] at hb'
  obtain ⟨j, hj, hji⟩ := hb'
  exact ⟨j, hj, by rw [hji]; exact hil, by rw [hji]; exact ha⟩

theorem qyVerifyCertificateSome
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (verify : Verifier) (n : Nat) (cert : RelayedVoteImplementation.Certificate)
    (h : (RelayedVoteImplementation.verifyCertificate codec verify n cert
        ()).isSome = true) : Quorum.supermajority n
      (RelayedVoteImplementation.voterIDs cert.voters).card = true ∧
    RelayedVoteImplementation.checkCertificateVoterIDs n cert.voters = true ∧
    (∀ i, i < cert.voters.length → verify cert.voters[i]!.1 cert.votedata
      cert.voters[i]!.2 () = true) := by
  simp only [RelayedVoteImplementation.verifyCertificate] at h
  by_cases c1 : Quorum.supermajority n
      (RelayedVoteImplementation.voterIDs cert.voters).card = true
  swap; · simp [c1, RuntimeLibrary.futureNone] at h
  by_cases c2 :
      RelayedVoteImplementation.checkCertificateVoterIDs n cert.voters = true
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
            (RelayedVoteImplementation.asyncVerifyCertificateSigs codec verify
            cert).length := by
          simpa [RelayedVoteImplementation.asyncVerifyCertificateSigs] using hi
        have := hall i hi'
        have he : (RelayedVoteImplementation.asyncVerifyCertificateSigs codec
            verify cert)[i] =
            verify cert.voters[i].1 cert.votedata cert.voters[i].2 := by
          simp [RelayedVoteImplementation.asyncVerifyCertificateSigs]
        rw [he] at this
        rw [getElem!_pos _ i hi]
        exact this
      · simp [RuntimeLibrary.futureNone] at h
    | _ => simp [RuntimeLibrary.futureNone]

theorem qyInterfaceKeyed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (sign : Signer LazySignature) (evt : Event)
    (hdir : node.params.dir.dir = (crypto.directory addr))
    (hsz : node.params.size = honest.length)
    (hl : RelayedVoteImplementation.leader node < node.params.size) :
    RelayedVoteImplementation.interface codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verifyKey crypto honest signed,
                   hash := crypto.hash },
          evt := evt } =
      RelayedVoteImplementation.interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed,
                   hash := crypto.hash },
          evt := evt } := by
  simp only [RelayedVoteImplementation.interface, ProgramQuery.Input.atNodes,
    ProgramQuery.Cryptography.atNodes]
  rw [EnumeratedNetwork.verifier_verifyKey crypto _ _ _ hdir.symm hsz]
  exact interfaceHelper_nodeVerify crypto codec node _ _ sign evt hsz.le hl

theorem reachable_query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : NodeID) (evt : Event)
    (h1 : ParamsFull cparams) (h2 : Codec.Invertible codec)
    (h3 : ProofBuilder.Params.DirectoryAt RelayedVoteAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (h4 : LeaderNamed cparams) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      (refinement crypto addr).refst
      (refinement crypto addr).refn RelayedVoteImplementation.program
      (AbstractRelayedVote.QueryValid (validator crypto codec) codec)
        RelayedVoteImplementation.interface st id evt := by
  intro hinit
  obtain ⟨⟨hsched, hnodes⟩, hid, hsn⟩ := hinit
  have hinv :=
      ((reachable_state crypto (addr := addr) codec cparams st h2 h1 h3 h4).2
        ⟨hsched, hnodes⟩).1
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
  have hch : ∀ i, chooseVote codec (signedBy st i) i = none := by
    intro i; simp [chooseVote, signedBy, hsignedE]
  have hctx : CtxOk codec st := ⟨hsp,
    fun e1 e2 ⟨h, _⟩ => by rw [hsignedE] at h; simp at h,
    fun i _ hr => by have := hr.2; rw [hch] at this; simp at this⟩
  have hnr : ¬ RetiredOf codec st id st.nodes[id]!.get! := fun hr => by
    have := hr.2; rw [hch] at this; simp at this
  simp only [hget, EnumeratedNetwork.procedures]
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [qyInterfaceKeyed crypto (addr := addr) codec _ _ _ _ _ (nodeInvar_dir hni)
    (by rw [hni.2.1]; simp [EnumeratedNetwork.honestNodes]) (nodeInvar_leader hni)]
  apply qyValid crypto (addr := addr) codec cparams st id _ evt _ h2 hinv hid hn
  · intro _
    exact qySendableOk crypto (addr := addr) codec cparams st id _ evt _ h2 hinv
        hctx hnr hid hn
  · intro cert hc
    exfalso
    simp only [RelayedVoteImplementation.checkCertificate,
      RelayedVoteImplementation.checkCertificateHelper] at hc
    split_ifs at hc
    · simp [RuntimeLibrary.futureNone] at hc
    obtain ⟨hsm, hids, hall⟩ := qyVerifyCertificateSome codec _ _ _ hc
    have hsize := (hinv.1 id ⟨hid, hsn⟩).2.1
    simp only at hsm hids hall
    rw [hsize] at hsm hids
    obtain ⟨j, hj, hjl, hjs⟩ :=
        qyHonestVoter st.nodes cert.voters hinv.2.2.2.1 hsm hids
    have := hall j hj
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at this
    have hmem := this.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hjl, by
      rw [← qySeqHonest, stepsSeqHonestAt _ _ hjl]; exact hjs⟩
    rw [hsignedE] at hmem
    simp at hmem
  · rw [AbstractRelayedVote.checkCertificateCorrect_iff]
    intro i ⟨hil, his, hrec⟩
    exfalso
    have hil' : i < st.nodes.length := by
      simpa [ProofBuilder.interpretStateExtra, stepsInterpLen] using hil
    have hsi : st.nodes[i]!.isSome = true := by
      have := (interp_nodesAt codec cparams st i).1
      simp only [ProofBuilder.interpretStateExtra] at his
      rwa [this] at his
    have hni : st.nodes[i]! = some st.nodes[i]!.get! := by
      cases hc : st.nodes[i]! with
      | none => rw [hc] at hsi; simp at hsi
      | some n => rfl
    obtain ⟨-, ha⟩ := qyInterpAt codec cparams st i _ hil' hni
    simp only [ProofBuilder.interpretStateExtra] at hrec ha
    rw [ha] at hrec
    simp only [Option.get!_some, interpretNodeHelper, (hinitAt i hsi).2,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrec

theorem all_checkCertificateVoterIDs (size : NodeID)
    (voters : List (NodeID × Signature))
    (h : ∀ i : Nat, i < voters.length → voters[i]!.1 < size) :
    RelayedVoteImplementation.checkCertificateVoterIDs size voters = true :=
  (checkCertificateVoterIDsIff size voters).2 h

theorem voterPartition_i_ds_bound (size : NodeID)
    (voters : List (NodeID × Signature)) :
    Partition.count (voterPartition size voters) ≤
      (RelayedVoteImplementation.voterIDs voters).card := by
  rw [voterPartitionCount]
  apply Finset.card_le_card
  intro x hx
  exact (Finset.mem_filter.1 hx).2

theorem reachable_query_next_sendable_message {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h5 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let input : NodeRuntime.QueryInput LazySignature :=
          { sys := { sign := EnumeratedNetwork.sign,
                     verify := EnumeratedNetwork.verify crypto honest
                       st.sched.signed, hash := crypto.hash },
            evt := evt }
      let qy := RelayedVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input

      AbstractRelayedVote.QueryValid ((validator crypto) codec)
          codec ast id evt qy)
    (h6 : CtxOk codec
        (EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.handle codec) st
        tr))
    (h7 :
      let st' :=
        EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.handle codec) st
        tr
      id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
        ¬ RetiredOf codec st' id st'.nodes[id]!.get!) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    let input' : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := EnumeratedNetwork.sign,
                   verify := EnumeratedNetwork.verify crypto honest
                     st'.sched.signed, hash := crypto.hash },
          evt := evt }
    let qy' := RelayedVoteImplementation.interfaceHelper codec
        st'.nodes[id]!.get! input'

    AbstractRelayedVote.NowSendableMessageOk (validator crypto codec)
      codec ast'.nodes ast'.extra.params ast'.extra.priv id evt
        qy'.nowSendableMessage := by
  intro honest st' ast' input' qy'
  obtain ⟨hinv', hl', hn', hh⟩ :=
      qyNextNode crypto (addr := addr) codec cparams st tr id h2 h3 h4
  replace hh : EnumeratedNetwork.honestNodes st'.nodes = honest := hh
  replace hinv' : Invar crypto addr codec cparams st' := hinv'
  replace hl' : id < st'.nodes.length := hl'
  replace hn' : st'.nodes[id]! = some st'.nodes[id]!.get! := hn'
  have := qySendableOk crypto (addr := addr) codec cparams st' id st'.nodes[id]!.get! evt
    EnumeratedNetwork.sign h2 hinv' h6 h7.2.2 hl' hn'
  rw [hh] at this
  simpa [qy', input', RelayedVoteImplementation.interfaceHelper] using this

theorem reachable_query_next_enter_view {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h5 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let input : NodeRuntime.QueryInput LazySignature :=
          { sys := { sign := EnumeratedNetwork.sign,
                     verify := EnumeratedNetwork.verify crypto honest
                       st.sched.signed, hash := crypto.hash },
            evt := evt }
      let qy := RelayedVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input

      AbstractRelayedVote.QueryValid ((validator crypto) codec) codec
          ast id evt qy) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    let input' : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := EnumeratedNetwork.sign,
                   verify := EnumeratedNetwork.verify crypto honest
                     st'.sched.signed, hash := crypto.hash },
          evt := evt }
    let qy' := RelayedVoteImplementation.interfaceHelper codec
        st'.nodes[id]!.get! input'

    AbstractRelayedVote.NowEnterViewOk (validator crypto codec)
      codec ast'.nodes ast'.extra.params ast'.extra.priv id evt
        qy'.nowEnterView := by
  intro honest st' ast' input' qy'
  obtain ⟨hinv', hl', hn', hh⟩ :=
      qyNextNode crypto (addr := addr) codec cparams st tr id h2 h3 h4
  replace hh : EnumeratedNetwork.honestNodes st'.nodes = honest := hh
  replace hinv' : Invar crypto addr codec cparams st' := hinv'
  replace hl' : id < st'.nodes.length := hl'
  replace hn' : st'.nodes[id]! = some st'.nodes[id]!.get! := hn'
  have hsn : st'.nodes[id]!.isSome = true := by rw [hn']; rfl
  have hni := hinv'.1 id ⟨hl', hsn⟩
  have := qyEnterViewOk crypto (addr := addr) codec cparams st' id st'.nodes[id]!.get! evt
    EnumeratedNetwork.sign hl' hn' hni
  rw [hh] at this
  simpa [qy', input', RelayedVoteImplementation.interfaceHelper] using this

theorem reachable_query_next_checkCertificateCorrect {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) (h3 : Invar crypto addr codec cparams st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h5 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let input : NodeRuntime.QueryInput LazySignature :=
          { sys := { sign := EnumeratedNetwork.sign,
                     verify := EnumeratedNetwork.verify crypto honest
                       st.sched.signed, hash := crypto.hash },
            evt := evt }
      let qy := RelayedVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input

      AbstractRelayedVote.QueryValid ((validator crypto) codec) codec
          ast id evt qy) :
    let _honest := EnumeratedNetwork.honestNodes st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr
            (RelayedVoteImplementation.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    let certx := privateCheckCertificate crypto codec

    AbstractRelayedVote.CheckCertificateCorrect certx ast' := by
  intro honest st' ast' certx
  rw [AbstractRelayedVote.checkCertificateCorrect_iff]
  intro qid ⟨hql, hqs, hqr⟩
  have hinv' : Invar crypto addr codec cparams st' :=
    reachable_invar crypto (addr := addr) codec cparams st tr h2 h3
  have hql' : qid < st'.nodes.length := by
    simpa [ast', ProofBuilder.interpretStateExtra, stepsInterpLen] using hql
  have hqs' : st'.nodes[qid]!.isSome = true := by
    have := (interp_nodesAt codec cparams st' qid).1
    simp only [ast', ProofBuilder.interpretStateExtra] at hqs
    rwa [this] at hqs
  have hn' : st'.nodes[qid]! = some st'.nodes[qid]!.get! := by
    cases hc : st'.nodes[qid]! with
    | none => rw [hc] at hqs'; simp at hqs'
    | some n => rfl
  have hcert := (hinv'.1 qid ⟨hql', hqs'⟩).2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, ha'⟩ := qyInterpAt codec cparams st' qid _ hql' hn'
  simp only [ast'] at hqr ⊢
  rw [ha'] at hqr ⊢
  generalize hN : st'.nodes[qid]!.get! = n' at hqr hcert ⊢
  simp only [Option.get!_some, interpretNodeHelper] at hqr ⊢
  have hc' : n'.cert.isSome = true := by
    cases hcc : n'.cert with
    | none => simp [hcc] at hqr
    | some c => rfl
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc'
  have hv := hcert hc'
  simp only [hc, Option.get!_some] at hv
  simp only [hc, Option.isSome_some, ↓reduceIte, Option.get!_some, certx,
    ProofBuilder.interpretStateExtra, interpretExtra, interpretPrivate,
    privateCheckCertificate, ne_eq, not_true_eq_false]
  exact hv

theorem qySecure {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : Nat) (node : SNode) (evt : Event)
    (sign : Signer LazySignature)
    (h1 : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (hid : id < st.nodes.length) (hn : st.nodes[id]! = some node) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.verify crypto
                     (EnumeratedNetwork.honestNodes st.nodes)
                   st.sched.signed, hash := crypto.hash },
        evt := evt }
    AbstractRelayedVote.CheckCertificateSecure ast.extra
      (RelayedVoteImplementation.checkCertificate codec node input)
      (AbstractRelayedVote.computeSend ast.nodes) := by
  intro ast input cert hc
  have hsn : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have hpn : st.nodes[id]!.get! = node := by rw [hn]; rfl
  have hni := hinv.1 id ⟨hid, hsn⟩
  rw [hpn] at hni
  obtain ⟨hpar, hsize, -⟩ := hni
  have hview : node.params.view = (interpretParams st.nodes).view := by
    rw [← hpar]
  simp only [RelayedVoteImplementation.checkCertificate,
    RelayedVoteImplementation.checkCertificateHelper] at hc ⊢
  by_cases hv : cert.view ≠ node.params.view
  · simp [hv, RuntimeLibrary.futureNone] at hc
  simp only [hv, ↓reduceIte] at hc ⊢
  rw [not_not] at hv
  refine ⟨by rw [hv, hview]; rfl, fun hctx => ?_⟩
  have hsv : SignedVotesInvar codec st := (of_decide_eq_true hctx).2.1
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hc
  simp only [input, hsize] at hval ⊢
  rw [hval]
  exact (verifiedCertificate_global_send crypto (addr := addr) codec cparams st _ val h1 hinv
    hsv hval).symm

theorem reachable_query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec cparams
      (refinement crypto addr).refst (refinement crypto addr).refn
        (refinement crypto addr).reftr
        (refinement crypto addr).Invar RelayedVoteImplementation.program
        (AbstractRelayedVote.QueryValid (validator crypto codec) codec)
      RelayedVoteImplementation.interface (fun _ _ => True) st tr id evt := by
  intro ⟨hinv, hid, hsn, _⟩ hq
  have e : RelayedVoteImplementation.program.handle codec =
      RelayedVoteImplementation.handle (Env := Buffer)
        (LazySig := LazySignature) codec := rfl
  simp only [e, refinement] at hq ⊢
  have hpn :
      st.nodes[id]!.get hsn = st.nodes[id]!.get! := by rw [Option.get_eq_get!]
  obtain ⟨hinv', hl', hn', hh⟩ :=
      qyNextNode crypto (addr := addr) codec cparams st tr id h2 hinv ⟨hid, hsn⟩
  set st' := EnumeratedNetwork.nextState crypto addr
      (RelayedVoteImplementation.handle codec)
      st tr with hst'
  rw [hn']
  simp only [hpn, EnumeratedNetwork.procedures] at hq ⊢
  have hni := hinv.1 id ⟨hid, hsn⟩
  have hni' := hinv'.1 id ⟨hl', by rw [hn']; rfl⟩
  rw [qyInterfaceKeyed crypto (addr := addr) codec _ _ _ _ _ (nodeInvar_dir hni)
    (by rw [hni.2.1]; simp [EnumeratedNetwork.honestNodes]) (nodeInvar_leader hni)] at hq
  rw [qyInterfaceKeyed crypto (addr := addr) codec _ _ _ _ _ (nodeInvar_dir hni')
    (by rw [hni'.2.1, ← hh]; simp [EnumeratedNetwork.honestNodes])
    (nodeInvar_leader hni')]
  rw [← hh]
  apply qyValid crypto (addr := addr) codec cparams st' id _ evt _ h2 hinv' hl' hn'
  · intro ⟨hctx, hnret⟩
    have h6 : CtxOk codec st' := of_decide_eq_true hctx
    obtain ⟨hl0, ha0⟩ := qyInterpAt codec cparams st' id _ hl' hn'
    have hnr : ¬ RetiredOf codec st' id st'.nodes[id]!.get! := by
      intro hro
      apply hnret
      refine ⟨hl0, by rw [ha0]; rfl, ?_⟩
      rw [ha0]
      simp only [Option.get!_some, interpretNodeHelper]
      exact decide_eq_true hro
    have h7 : id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
        ¬ RetiredOf codec st' id st'.nodes[id]!.get! :=
          ⟨hl', by rw [hn']; rfl, hnr⟩
    have := reachable_query_next_sendable_message crypto (addr := addr) codec cparams st tr
      id evt h1 h2 hinv
      ⟨hid, hsn⟩ hq h6 h7
    simpa [hh, RelayedVoteImplementation.interfaceHelper] using this
  · exact qySecure crypto (addr := addr) codec cparams st' id _ evt _ h2 hinv' hl' hn'
  · exact reachable_query_next_checkCertificateCorrect crypto (addr := addr) codec cparams st
      tr id evt h1 h2 hinv ⟨hid, hsn⟩ hq

theorem unsealEqv_eq {u u' : PreprepareAPI.UnsealQ}
    (h : AbstractRelayedVote.UnsealEquivalence u u') : u = u' := by
  funext p; ext x : 2; cases x; exact h p

theorem checkEqv_eq {c c' : RelayedVoteAPI.CheckViewProofQ}
    (h : AbstractRelayedVote.CheckViewProofEquivalence c c') : c = c' := by
  funext p; ext x; cases x; exact h p

def ImplParamsOk (dir : Runtime.Directory)
    (params : List (Option RelayedVoteAPI.Parameters)) : Prop :=
  RelayedVoteImplementation.implParamsOkAt dir params ∧ LeaderNamed params

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    :
    ProofBuilder.Params.Agree
      (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters) cparams ∧
      Codec.Invertible codec → ImplParamsOk (crypto.directory addr) cparams →
      AbstractRelayedVote.Reachable (validator crypto) crypto addr codec cparams
        (refinement crypto addr) RelayedVoteImplementation.program
          RelayedVoteImplementation.interface := by
  rintro ⟨hag, hcodec⟩ ⟨⟨hI, hdir⟩, hlead⟩
  have hok := ParamsFull.of_agree hag hI
  have hrefl : ∀ u :
      PreprepareAPI.UnsealQ, AbstractRelayedVote.UnsealEquivalence u u :=
    fun _ _ => rfl
  have hcrefl : ∀ c : RelayedVoteAPI.CheckViewProofQ,
      AbstractRelayedVote.CheckViewProofEquivalence c c := fun _ _ => rfl
  have heqv : ∀ qy qy', AbstractRelayedVote.QueryEquivalence qy qy' ↔
      (qy.getCertificate () = qy'.getCertificate () ∧
        qy.getViewProof () = qy'.getViewProof () ∧
        (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ()) ∧
        qy.nowSendableMessage = qy'.nowSendableMessage ∧
        qy.nowEnterView = qy'.nowEnterView ∧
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
  refine ⟨Orders.nat_spec, ⟨?_, ?_⟩, ?_, programHandleValid crypto codec, ?_,
      ?_, ?_, ?_, ?_⟩
  · intro qy qy'
    simp only [AbstractRelayedVote.spec]
    rw [heqv, heqv]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1.symm, h2.symm, fun c => (h3 c).symm, h4.symm, h5.symm, h6.symm⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1.symm, h2.symm, fun c => (h3 c).symm, h4.symm, h5.symm, h6.symm⟩
  · rintro qy qy' qy'' ⟨ha, hb⟩
    simp only [AbstractRelayedVote.spec] at ha hb ⊢
    rw [heqv] at ha hb ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hb
    exact ⟨h1.trans g1, h2.trans g2, fun c => (h3 c).trans (g3 c),
      h4.trans g4, h5.trans g5, h6.trans g6⟩
  · intro ast id evt qy qy' hq
    simp only [AbstractRelayedVote.spec] at hq
    rw [heqv] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have hc : qy.checkCertificate = qy'.checkCertificate := by
      funext c; ext x : 2; cases x; exact h3 c
    simp only [AbstractRelayedVote.spec, AbstractRelayedVote.QueryValid,
      AbstractRelayedVote.QueryValidHelper, h1, h2, h4, h5, h6, hc]
  · intro st
    exact reachable_state crypto (addr := addr) codec cparams st hcodec hok hdir hlead
  · intro st id evt
    exact reachable_query_init crypto (addr := addr) codec cparams st id evt hok hcodec hdir
      hlead
  · intro st tr ⟨hinv, _⟩
    exact ⟨reachable_invar crypto (addr := addr) codec cparams st tr hcodec hinv,
      reachable_extra_next crypto (addr := addr) codec cparams st tr hcodec hinv
        hinv.2.2.2.2.1,
      reachable_node_next crypto (addr := addr) codec cparams st tr hcodec hinv⟩
  · intro st tr id evt
    exact reachable_query_next crypto (addr := addr) codec cparams st tr id evt hok hcodec
  · intro atask st tr
    exact reachable_task crypto (addr := addr) codec cparams atask st tr hcodec

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf (RelayedVoteImplementation.Node LazySignature)
        Nonce Nat (AbstractRelayedVote.sig
        (Codec.Bytes RelayedVoteImplementation.Message →
        AbstractRelayedVote.PrivateCall Private) Private
          RelayedVoteImplementation.Message) :=
  { prog := RelayedVoteImplementation.leaf,
    spec := AbstractRelayedVote.proofSpec,
    priv := validator,
    rte := refinement,
    ImplParamsOk := ImplParamsOk }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  · intro codec params input hT
    rcases input with ⟨sys, env, ctx, evt⟩
    cases evt with
    | timeout time =>
      show RelayedVoteImplementation.handleHelper codec _ _ = _
      simp only [RelayedVoteImplementation.handleHelper]
      split <;> rfl
    | _ => exact hT.elim
  · intro params node hE
    simpa [ProofBuilder.networkProgram, proof, RelayedVoteImplementation.leaf,
      RelayedVoteImplementation.empty] using hE
  · intro crypto addr codec params hI hpc
    exact reachable crypto (addr := addr) codec params hpc hI

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom
      (fun dir params => ProofBuilder.Params.UI dir params ∧
        LeaderNamed params)
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h =>
    ⟨RelayedVoteImplementation.implParamsOk_of_ui h.1, h.2⟩⟩

end RelayedRemoveNetwork
