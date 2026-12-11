import Framework.Link.Reduction
import Lib4H.HSViewChangeVote.Relay
import Framework.Netaux.NetworkSimplificationProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

private theorem initNodes_get_rs {P N : Type} (init : Runtime.Initializer P N)
    (params : List (Option P)) (i : Nat) :
    (EnumeratedNetwork.initNodes init params)[i]! = params[i]!.map init := by
  by_cases h : i < params.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using h),
        getElem!_pos _ i h]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    cases params[i] <;> rfl
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using h),
        getElem!_neg _ i h]
    rfl

def ParamsFull (params : List (Option HSViewChangeVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.ParamsOkFull
    HSViewChangeVoteAPI.Parameters.size HSViewChangeVoteAPI.Parameters.id
    (fun p q => p.toPublicParameters = q.toPublicParameters) params

theorem ParamsFull.of_agree
    {params : List (Option HSViewChangeVoteAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : HSViewChangeVoteAPI.Parameters => p.toPublicParameters) params)
    (hI : HSViewChangeVoteImplementation.implParamsOk params) :
      ParamsFull params := by
  obtain ⟨pub, hpub⟩ := h
  obtain ⟨hid, hq⟩ := hI
  obtain ⟨i0, p0, h0⟩ := hq.exists
  refine ProofBuilder.Params.ParamsOkFull.of_old
      ⟨⟨i0, h0.lt, h0.isSome, ?_⟩, hq⟩
  rw [honestNode_iff_getElem!.1 h0, Option.get!_some]
  intro i p hp
  exact ⟨(hpub i p hp).trans (hpub i0 p0 h0).symm, (hid i p hp).1,
      (hid i p hp).2⟩

private theorem paramsOk_at_rs
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (h : ParamsFull cparams) :
    ∃ pp : HSViewChangeVoteAPI.Parameters, ∃ id0, id0 < cparams.length ∧
      cparams[id0]!.isSome ∧
      ∀ (i : Nat) (p : HSViewChangeVoteAPI.Parameters), cparams[i]! = some p →
        p.duration0 = pp.duration0 ∧ p.view = pp.view ∧
          p.size = cparams.length ∧ p.id = i := by
  obtain ⟨⟨id0, hlt, hs, hpi⟩, -⟩ := ProofBuilder.Params.ParamsOkFull.old h
  refine ⟨cparams[id0]!.get!, id0, hlt, hs, fun i p hp => ?_⟩
  have hi : i < cparams.length := by
    by_contra hn; rw [getElem!_neg _ i hn] at hp; cases hp
  obtain ⟨hpub, c, d⟩ := hpi.get i ⟨hi, by simp [hp]⟩
  simp only [hp, Option.get!_some] at hpub c d
  have a := congrArg HSViewChangeVoteAPI.PublicParameters.duration0 hpub
  have b := congrArg HSViewChangeVoteAPI.PublicParameters.view hpub
  exact ⟨a, b, c, d⟩

private theorem find_honest_rs {T : Type} (nodes : List (Option T)) (id0 : Nat)
    (h1 : id0 < nodes.length) (h2 : nodes[id0]!.isSome) :
    SeqUtil.find (AbstractHSViewChangeVote.seqHonest nodes) < nodes.length ∧
      nodes[SeqUtil.find (AbstractHSViewChangeVote.seqHonest nodes)]!.isSome := by
  have hl : (AbstractHSViewChangeVote.seqHonest nodes).length = nodes.length := by
    simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes]
  have hspec := SeqUtil.find_spec (AbstractHSViewChangeVote.seqHonest nodes)
  have hlt : SeqUtil.find (AbstractHSViewChangeVote.seqHonest nodes) <
      nodes.length := by
    by_contra hc
    have hlt0 :
        id0 < SeqUtil.find (AbstractHSViewChangeVote.seqHonest nodes) := by omega
    have := SeqUtil.find_at _ id0 hlt0
    simp only [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
        List.getElem_map] at this
    rw [getElem!_pos _ id0 h1] at h2
    simp [h2] at this
  refine ⟨hlt, ?_⟩
  have := hspec.2 (by omega)
  simp only [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map] at this
  rw [getElem!_pos nodes _ hlt]
  simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes] using this

private theorem voterIDs_nil_rs :
    HSViewChangeVoteImplementation.voterIDs [] = ∅ := by
  simp [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.ofFn]

private theorem count_gen_false_rs (n : Nat) :
    Partition.count (Dafny.Seq.gen n (fun _ : Fin n => false)) = 0 := by
  rw [count_eq_card]
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  simp only [Dafny.Seq.length_gen, Finset.mem_range] at hx
  rw [Dafny.Seq.getElem!_gen _ _ x hx]
  simp

private theorem empty_map_rs {V : Type} :
    (Dafny.Map.empty : Dafny.Map NodeID V).size = 0 ∧
      (Dafny.Map.empty : Dafny.Map NodeID V).keys = ∅ := by
  simp [Dafny.Map.empty, Dafny.Map.size, Dafny.Map.keys]
  rfl

private theorem interpretNodes_get_rs
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : Nat) (h : id < st.nodes.length) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[id]! =
      (match st.nodes[id]! with
       | none => none
       | some n => some (interpretNode codec cparams st id n)) := by
  rw [getElem!_pos _ id (by simp [ProofBuilder.interpretNodes]; exact h),
    getElem!_pos _ id h]
  simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
  cases st.nodes[id] <;> rfl

private theorem privateViewProofCheckMonotonic_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    AbstractHSViewChangeVote.PrivateViewProofCheckMonotonic
      (validator crypto codec).vcertx := by
  intro e e' priv vproof hm hs
  have key : ∀ cert, ExtractPrepareCertificateAllVotersOk crypto priv e cert →
      ExtractPrepareCertificateAllVotersOk crypto priv e' cert := by
    intro cert h idx hidx
    obtain ⟨a, b, c⟩ := h idx hidx
    refine ⟨a, b, fun hp => ?_⟩
    have := hm _ (c hp)
    rw [this]
    exact c hp
  simp only [validator, extractPrepareCertificate] at hs ⊢
  unfold extractPrepareCertificateHelper at hs ⊢
  dsimp only at hs ⊢
  split_ifs at hs ⊢ <;> simp_all

private theorem initCheckAnswers_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (priv : Private) (pcertx : ValueCertificate → Option ViewValue)
    (vproof : ViewProof) (c : ValueCertificate)
    (h : (validator crypto codec).vcertx priv pcertx vproof = some (some c)) :
    (pcertx c).isSome = true := by
  simp only [validator, extractPrepareCertificate] at h
  unfold extractPrepareCertificateHelper at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4
  obtain ⟨hall, -, -⟩ := h4
  have hv := hall (HSViewChangeVoteImplementation.greatestCertificateIndex
    priv.nodes.length (HSViewChangeVoteImplementation.decodeCertificate codec
      vproof).get!.voters) (by omega)
  simp only [Option.some.injEq] at h
  dsimp only at hv
  rw [h] at hv
  simpa using hv.2.2 rfl

private theorem reachable_state_init_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h2 : ParamsFull cparams)
    (hinit : EnumeratedNetwork.Init HSViewChangeVoteImplementation.init cparams st) :
    Invar crypto codec cparams st ∧
      ProofBuilder.PublicInit (S := AbstractHSViewChangeVote.sig
          (Codec.Bytes HSViewChangeVoteImplementation.Message →
            AbstractHSViewChangeVote.PrivateCall Private) Private
          HSViewChangeVoteImplementation.Message) cparams
        (AbstractHSViewChangeVote.Init (validator crypto))
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st) := by
  obtain ⟨⟨ht, hsig, hpend, hdon⟩, hn⟩ := hinit
  obtain ⟨pp, id0, hid0, hs0, hP⟩ := paramsOk_at_rs cparams h2
  have hlen : st.nodes.length = cparams.length := by
    rw [hn]; simp [EnumeratedNetwork.initNodes]
  have hget : ∀ i : Nat, st.nodes[i]! =
      Option.map HSViewChangeVoteImplementation.init
        (cparams[i]! : Option HSViewChangeVoteAPI.Parameters) := by
    intro i; rw [hn]; exact initNodes_get_rs _ _ i
  have hdonet : ∀ i, i ∉ st.sched.donet := by
    intro i hi
    have : st.sched.donet.keys = ∅ := Finset.card_eq_zero.1 hdon
    rw [← Dafny.Map.mem_keys, this] at hi
    simp at hi
  have hsigE : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsig
  have hpendE : st.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpend
  have hSH : AbstractHSViewChangeVote.seqHonest st.nodes =
      EnumeratedNetwork.honestNodes cparams := by
    apply List.ext_getElem
    · simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes, hlen]
    · intro i h1 h2
      simp only [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
          List.getElem_map]
      have := hget i
      rw [getElem!_pos _ i
        (by simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes]
             using h1),
        getElem!_pos _ i (by simpa [EnumeratedNetwork.honestNodes] using h2)] at this
      rw [this, Option.isSome_map]
  have hnode : ∀ i : Nat, st.nodes[i]!.isSome → ∃ p, cparams[i]! = some p ∧
      st.nodes[i]! = some (HSViewChangeVoteImplementation.init p) := by
    intro i hi
    rw [hget i] at hi ⊢
    cases hc : cparams[i]! with
    | none => simp [hc] at hi
    | some p => exact ⟨p, rfl, rfl⟩
  have hF :=
      find_honest_rs st.nodes id0 (by omega) (by rw [hget]; simpa using hs0)
  have hIP : interpretParams st.nodes =
      { duration0 := pp.duration0, view := pp.view } := by
    unfold interpretParams
    simp only
    simp only [hF, and_self, ↓reduceIte]
    obtain ⟨p, hp, hnp⟩ := hnode _ hF.2
    obtain ⟨a, b, -⟩ := hP _ p hp
    simp [hnp, HSViewChangeVoteImplementation.init,
        HSViewChangeVoteAPI.PublicParameters.ext_iff, a, b]
  have hinv : Invar crypto codec cparams st := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id ⟨hid, hs⟩
      obtain ⟨p, hp, hnp⟩ := hnode id hs
      obtain ⟨a, b, c, d⟩ := hP id p hp
      rw [hnp]
      simp [NodeInvar, HSViewChangeVoteImplementation.init, hIP, a, b, c,
        d, hlen, hdonet,
        NodeNoSupermajority, Quorum.supermajority, Quorum.superminority, hsigE,
        NodeVotersCollectionInvar, NodeVotersInvar, voterPartition,
          voterIDs_nil_rs,
        count_gen_false_rs, empty_map_rs]
    · rintro env ⟨h, -⟩
      simp [hsigE] at h
    · intro evt h
      simp [hpendE] at h
    · show Quorum.supermajority st.nodes.length _ = true
      rw [hSH, hlen, EnumeratedNetwork.honestNodes_spec cparams]
      exact h2.2
  have hsuper := hinv.2.2.2
  have hlenA :
      (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
      st.nodes.length := by simp [ProofBuilder.interpretNodes]
  have hA : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      ∃ p, cparams[i]! = some p ∧
        (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! = some
            (interpretNode codec cparams st i
              (HSViewChangeVoteImplementation.init p)) := by
    intro i hi hs
    obtain ⟨p, hp, hnp⟩ := hnode i hs
    refine ⟨p, hp, ?_⟩
    rw [interpretNodes_get_rs codec cparams st i hi, hnp]
  have hAn : ∀ i : Nat,
      (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.isSome =
      st.nodes[i]!.isSome := by
    intro i
    by_cases hi : i < st.nodes.length
    · rw [interpretNodes_get_rs codec cparams st i hi]
      cases st.nodes[i]! <;> rfl
    · rw [getElem!_neg _ i (by omega), getElem!_neg _ i hi]; rfl
  refine ⟨hinv, ?_, ?_⟩
  · intro i p hp
    obtain ⟨a, b, -, -⟩ := hP i p (honestNode_iff_getElem!.1 hp)
    show p.toPublicParameters = interpretParams st.nodes
    rw [hIP]
    exact HSViewChangeVoteAPI.PublicParameters.ext a b
  simp only [AbstractHSViewChangeVote.Init, AbstractHSViewChangeVote.initNodes_iff,
    AbstractHSViewChangeVote.existsHonest_iff, ProofBuilder.interpretStateExtra]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro id ⟨hid, hs⟩
    rw [hAn] at hs
    obtain ⟨p, -, hp⟩ := hA id (by omega) hs
    simp [hp, interpretNode, HSViewChangeVoteImplementation.init, hdonet]
  · refine ⟨id0, by omega, ?_⟩
    rw [hAn, hget]; simpa using hs0
  · simp only [interpretExtra, interpretPrepareCertificates]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨id, hid, hx⟩ := hx
    revert hx
    simp only [Finset.mem_filter, Finset.mem_range] at hid
    obtain ⟨p, -, hnp⟩ := hnode id hid.2.2
    simp [hnp, HSViewChangeVoteImplementation.init, empty_map_rs.2]
  · simp only [interpretExtra, decide_eq_true_eq]
    rintro src dest ⟨-, hss, -, -, hsend, -⟩
    obtain ⟨p, -, hnp⟩ := hnode src hss
    simp [hnp, HSViewChangeVoteImplementation.init] at hsend
  · have hNS : AbstractHSViewChangeVote.nodesSent
        (ProofBuilder.interpretNodes interpretNode codec cparams st) =
        Dafny.Seq.gen _
          (fun _ : Fin (ProofBuilder.interpretNodes interpretNode codec
          cparams st).length => false) := by
      apply List.ext_getElem
      · simp [AbstractHSViewChangeVote.nodesSent]
      · intro i h1 h2
        have hi : i < st.nodes.length := by
          simpa [AbstractHSViewChangeVote.nodesSent, hlenA] using h1
        simp only [AbstractHSViewChangeVote.nodesSent, Dafny.Seq.getElem_gen,
            Fin.getElem_fin]
        have hn' :
            (ProofBuilder.interpretNodes interpretNode codec cparams st)[i] =
            (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! :=
          (getElem!_pos _ i (by omega)).symm
        rw [hn']
        by_cases hs : st.nodes[i]!.isSome
        · obtain ⟨p, -, hp⟩ := hA i hi hs
          simp [hp, interpretNode, HSViewChangeVoteImplementation.init]
        · have := hAn i
          rw [Bool.not_eq_true] at hs
          rw [hs] at this
          have hnone :
              (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! =
              none := by
            cases hx : (ProofBuilder.interpretNodes interpretNode codec
                cparams st)[i]! with
            | none => rfl
            | some _ => rw [hx] at this; cases this
          simp [hnone]
    have hne : AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretNodes interpretNode codec cparams st) ≠
        AbstractHSViewChangeVote.nodesSent
        (ProofBuilder.interpretNodes interpretNode codec cparams st) := by
      intro heq
      have h0 : id0 < (AbstractHSViewChangeVote.seqHonest
          (ProofBuilder.interpretNodes interpretNode codec cparams
              st)).length := by
        simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes, hlenA];
            omega
      have := congrArg (fun l => l[id0]!) heq
      rw [hNS, getElem!_pos _ id0 h0, getElem!_pos _ id0 (by simp; omega)]
          at this
      simp only [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
        Dafny.Seq.getElem_gen, List.getElem_map] at this
      have hn' :
          (ProofBuilder.interpretNodes interpretNode codec cparams st)[id0] =
          (ProofBuilder.interpretNodes interpretNode codec cparams st)[id0]! :=
        (getElem!_pos _ id0 (by omega)).symm
      rw [hn', hAn, hget, Option.isSome_map, hs0] at this
      simp at this
    have hmaj : ¬ AbstractHSViewChangeVote.MajoritySent
        (ProofBuilder.interpretNodes interpretNode codec cparams st) := by
      simp [AbstractHSViewChangeVote.MajoritySent, hNS, count_gen_false_rs,
          Quorum.majority]
    simp only [interpretExtra, interpretDeadline, computeDeadline]
    simp [hne, hmaj]
  · intro codec0 pcertx vproof
    exact init_no_view_certificate crypto codec0 st pcertx vproof hsig hsuper
  · intro codec0
    exact privateViewProofCheckMonotonic_rs crypto codec0
  · refine ⟨fun codec0 priv pcertx vproof c h =>
      initCheckAnswers_rs crypto codec0 priv pcertx vproof c h, ?_⟩
    exact interpretEntryreach_init codec st (Finset.card_eq_zero.mp hpend)

private theorem reachable_state_tick_rs
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) : EnumeratedNetwork.TickOk st.sched st.nodes.length →
    AbstractHSViewChangeVote.TickOk
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st) := by
  intro ⟨hmdc, htd⟩
  refine ⟨⟨?_, ?_⟩, entryreachOk_interpret codec st hmdc⟩
  · exact interpretDeadline_not_past codec cparams st
  · intro hs id
    rw [AbstractHSViewChangeVote.nodeTickOk_iff]
    intro ⟨hid, hsome⟩
    simp only [ProofBuilder.interpretStateExtra] at hs hid hsome ⊢
    have hid' :
        id < st.nodes.length := by simpa [ProofBuilder.interpretNodes] using hid
    rw [interpretNodes_get_rs codec cparams st id hid'] at hsome ⊢
    obtain ⟨hm, ht⟩ := htd id ⟨hs, hid'⟩
    cases hn : st.nodes[id]! with
    | none => simp [hn] at hsome
    | some n => simp [interpretNode, hm, ht]

theorem reachable_state {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : ParamsFull cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      interpretExtra interpretNode
      (Invar crypto) HSViewChangeVoteImplementation.program
        AbstractHSViewChangeVote.TickOk
      (ProofBuilder.PublicInit (S := AbstractHSViewChangeVote.sig
          (Codec.Bytes HSViewChangeVoteImplementation.Message →
            AbstractHSViewChangeVote.PrivateCall Private) Private
          HSViewChangeVoteImplementation.Message) cparams
        (AbstractHSViewChangeVote.Init (validator crypto))) st :=
  ⟨fun h => reachable_state_tick_rs codec cparams st h.2,
    fun h => reachable_state_init_rs crypto codec cparams st h2 h⟩

private abbrev VNodeRS :=
    HSViewChangeVoteImplementation.Node LazySignature

private def durRS (n : VNodeRS) (failures : Nat) : Nat :=
  ProtocolDefinitions.duration n.params.duration0 n.params.size failures

private theorem durRS_ge (n : VNodeRS) (failures : Nat) :
    n.params.duration0 ≤ durRS n failures := by
  have h0 : ProtocolDefinitions.duration n.params.duration0 n.params.size 0 =
      n.params.duration0 := by
    rw [ProtocolDefinitions.duration]; simp
  have := ProtocolDefinitions.duration_grows n.params.duration0 n.params.size 0
    failures (Nat.zero_le _)
  rw [h0] at this; exact this

private def bcastRS (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (dir : Runtime.Directory) (size id : Nat)
    (p0 : Option (ValueCertificate × ViewValue)) (proof : ViewProof) : Buffer :=
  Dafny.Set.ofFn size (fun d => EnumeratedNetwork.Transmission.mk
    (EnumeratedNetwork.rankAddress dir d) (codec.enc
        (HSViewChangeVoteImplementation.Message.vote id
        (codec.enc (rawVote p0)) proof))
    [codec.enc (rawVote p0)])

private def relayRS (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (dir : Runtime.Directory) (size : Nat) (proof : ViewProof) : Buffer :=
  Dafny.Set.ofFn size (fun d => EnumeratedNetwork.Transmission.mk
    (EnumeratedNetwork.rankAddress dir d) (codec.enc
        (HSViewChangeVoteImplementation.Message.entry proof)) [])

private def pc0RS (ctx : HSViewChangeVoteAPI.Context) (vproof : Option
      (ViewProof × ViewValue × Option ValueCertificate)) : Option
      (ValueCertificate × ViewValue) :=
  if (ctx.getPrepareCertificate ()).isSome then some (ctx.getPrepareCertificate
                                                 ()).get!
  else if vproof.get!.2.2.isSome then some (vproof.get!.2.2.get!,
                                                 vproof.get!.2.1) else none

private def vSealRS (ctx : HSViewChangeVoteAPI.Context) : ViewValue ×
      Option ValueCertificate :=
  match ctx.interrupt () with
  | .wake _ val ocert => (val, ocert)
  | .noop => (none, none)

private inductive HStepRS {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (c : Time)
    (ctx : HSViewChangeVoteAPI.Context)
    (n : VNodeRS) : Event → VNodeRS → Buffer → Prop
  | same (evt : Event) (h : ∀ t, evt ≠ .timeout t) :
      HStepRS crypto addr codec honest signed c ctx n evt n ∅
  | tidle (etime : Time) (h1 : n.vproof = none) :
      HStepRS crypto addr codec honest signed c ctx n (.timeout etime) n ∅
  | wake (proof val ocert) (h1 : n.vproof = none)
      (h2 : ctx.interrupt () = .wake proof val ocert) :
      HStepRS crypto addr codec honest signed c ctx n .interrupt
        { n with vproof := some (proof, val, ocert), time := if c > n.time then c else n.time,
                 start := if c > n.time then c else n.time,
                 sent := if c > n.time then c else n.time }
        (relayRS codec (crypto.directory addr) n.params.size proof)
  | tsend (etime : Time) (h1 : n.vproof.isSome) (h2 : n.send = none)
      (h3 : n.start + durRS n (ctx.failures ()) <
        (if etime > n.time then etime else n.time))
      (h4 : ctx.left () = false) :
      HStepRS crypto addr codec honest signed c ctx n (.timeout etime)
        { n with time := if etime > n.time then etime else n.time,
                 sent := if etime > n.time then etime else n.time,
                 send := some (pc0RS ctx n.vproof) }
        (bcastRS codec (crypto.directory addr) n.params.size n.params.id (pc0RS ctx n.vproof)
            n.vproof.get!.1)
  | tresend (etime : Time) (h1 : n.vproof.isSome) (h2 : n.send.isSome)
      (h3 : n.sent + durRS n (ctx.failures ()) <
        (if etime > n.time then etime else n.time))
      (h4 : ctx.left () = false) :
      HStepRS crypto addr codec honest signed c ctx n (.timeout etime)
        { n with time := if etime > n.time then etime else n.time,
                 sent := if etime > n.time then etime else n.time }
        (bcastRS codec (crypto.directory addr) n.params.size n.params.id n.send.get! n.vproof.get!.1)
  | tquiet (etime : Time) (h1 : n.vproof.isSome)
      (h2 : ¬ (ctx.left () = false ∧ n.send = none ∧
          n.start + durRS n (ctx.failures ()) <
          (if etime > n.time then etime else n.time)))
      (h3 : ¬ (ctx.left () = false ∧ n.send.isSome ∧
          n.sent + durRS n (ctx.failures ()) <
          (if etime > n.time then etime else n.time))) :
      HStepRS crypto addr codec honest signed c ctx n (.timeout etime)
        { n with time := if etime > n.time then etime else n.time } ∅
  | enter (emsg esigs src raw proof pcert)
      (hd : codec.dec emsg = some (.vote src raw proof)) (hv : src ∉ n.votes)
      (hs : src < n.params.size) (hl : esigs.length = 1)
      (hr : codec.dec raw = some (.rawVote pcert))
      (hver : EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () = true)
      (h3 : n.vproof.isSome ∨ ctx.checkViewProof proof () = true)
      (hp : pcert.isSome ∧ ctx.checkPrepareCertificate pcert.get! () = none) :
      HStepRS crypto addr codec honest signed c ctx n (.message emsg esigs)
        { n with vproof := if n.vproof.isSome then n.vproof else some (proof,
                                                                  vSealRS ctx),
                 time := if n.vproof.isNone ∧ c > n.time then c else n.time,
                 start := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.start,
                 sent := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.sent }
        (if n.vproof.isNone then
          relayRS codec (crypto.directory addr) n.params.size proof else ∅)
  | vote (emsg esigs src raw proof pcert)
      (hd : codec.dec emsg = some (.vote src raw proof)) (hv : src ∉ n.votes)
      (hs : src < n.params.size) (hl : esigs.length = 1)
      (hr : codec.dec raw = some (.rawVote pcert))
      (hver : EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () = true)
      (h3 : n.vproof.isSome ∨ ctx.checkViewProof proof () = true)
      (hp : ¬ (pcert.isSome ∧ ctx.checkPrepareCertificate pcert.get! () = none))
      (hn : ¬ (Quorum.superminority n.params.size (n.voters.length + 1) ∧
          n.send = none)) :
      HStepRS crypto addr codec honest signed c ctx n (.message emsg esigs)
        { n with vproof := if n.vproof.isSome then n.vproof else some (proof,
                                                                  vSealRS ctx),
                 time := if n.vproof.isNone ∧ c > n.time then c else n.time,
                 start := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.start,
                 sent := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.sent,
                 votes := n.votes.insert src
                   ({ raw := raw, pcert := pcert, sig := esigs[0]! },
                   if pcert.isSome then
                     (ctx.checkPrepareCertificate pcert.get! ()).get! else
                      none),
                 voters := n.voters ++
                     [(src, { raw := raw, pcert := pcert, sig := esigs[0]! })],
                 cert :=
                     if Quorum.supermajority n.params.size
                     (n.voters.length + 1) ∧ n.cert = none then
                   some { voters := n.voters ++
                     [(src, { raw := raw, pcert := pcert, sig := esigs[0]! })] }
                   else n.cert }
        (if n.vproof.isNone then
          relayRS codec (crypto.directory addr) n.params.size proof else ∅)
  | votesend (emsg esigs src raw proof pcert)
      (hd : codec.dec emsg = some (.vote src raw proof)) (hv : src ∉ n.votes)
      (hs : src < n.params.size) (hl : esigs.length = 1)
      (hr : codec.dec raw = some (.rawVote pcert))
      (hver : EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () = true)
      (h3 : n.vproof.isSome ∨ ctx.checkViewProof proof () = true)
      (hp : ¬ (pcert.isSome ∧ ctx.checkPrepareCertificate pcert.get! () = none))
      (hn : Quorum.superminority n.params.size (n.voters.length + 1) ∧
          n.send = none) :
      HStepRS crypto addr codec honest signed c ctx n (.message emsg esigs)
        { n with vproof := if n.vproof.isSome then n.vproof else some (proof,
                                                                  vSealRS ctx),
                 time := if n.vproof.isNone ∧ c > n.time then c else n.time,
                 start := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.start,
                 sent := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.sent,
                 votes := n.votes.insert src
                   ({ raw := raw, pcert := pcert, sig := esigs[0]! },
                   if pcert.isSome then
                     (ctx.checkPrepareCertificate pcert.get! ()).get! else
                      none),
                 voters := n.voters ++
                     [(src, { raw := raw, pcert := pcert, sig := esigs[0]! })],
                 cert :=
                     if Quorum.supermajority n.params.size
                     (n.voters.length + 1) ∧ n.cert = none then
                   some { voters := n.voters ++
                     [(src, { raw := raw, pcert := pcert, sig := esigs[0]! })] }
                   else n.cert,
                 send := some (pc0RS ctx
                   (if n.vproof.isSome then
                       n.vproof else some (proof, vSealRS ctx))) }
        ((if n.vproof.isNone then
          relayRS codec (crypto.directory addr) n.params.size proof else ∅) ∪
         bcastRS codec (crypto.directory addr) n.params.size n.params.id (pc0RS ctx
              (if n.vproof.isSome then n.vproof else some (proof, vSealRS ctx)))
          (if n.vproof.isSome then
              n.vproof else some (proof, vSealRS ctx)).get!.1)
  | entry (emsg esigs proof)
      (hd : codec.dec emsg = some (.entry proof)) (h1 : n.vproof = none)
      (h3 : ctx.checkViewProof proof () = true) :
      HStepRS crypto addr codec honest signed c ctx n (.message emsg esigs)
        { n with vproof := some (proof, vSealRS ctx),
                 time := if c > n.time then c else n.time,
                 start := if c > n.time then c else n.time,
                 sent := if c > n.time then c else n.time }
        (relayRS codec (crypto.directory addr) n.params.size proof)

private theorem h_stepOf_handle_interrupt_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (c : Time)
    (ctx : HSViewChangeVoteAPI.Context)
    (n : VNodeRS)  : HStepRS crypto addr codec honest signed c ctx n .interrupt
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx := ctx,
          evt := .interrupt }).1
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx := ctx,
          evt := .interrupt }).2 := by
  unfold HSViewChangeVoteImplementation.handleHelper
  simp only
  cases hi : ctx.interrupt () with
  | noop => exact .same _ (fun _ h => by cases h)
  | wake proof val ocert =>
    cases hv : n.vproof with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      have := HStepRS.wake (addr := addr) (crypto := crypto) (codec := codec)
        (honest := honest) (signed := signed) (c := c) (ctx := ctx)
        proof val ocert hv hi
      convert this using 2
      all_goals simp [relayRS, HSViewChangeVoteImplementation.relayEntry,
        idProcedures, transmitAll_id, EnumeratedNetwork.clock, hv]
    | some _ => simpa using HStepRS.same _ (fun _ h => by cases h)

private theorem h_stepOf_handle_timeout_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (c : Time)
    (ctx : HSViewChangeVoteAPI.Context) (n : VNodeRS) (etime : Time) :
    HStepRS crypto addr codec honest signed c ctx n (.timeout etime)
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx := ctx,
          evt := .timeout etime }).1
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx := ctx,
          evt := .timeout etime }).2 := by
  unfold HSViewChangeVoteImplementation.handleHelper
  simp only
  cases hv : n.vproof with
  | none => simpa using HStepRS.tidle etime hv
  | some vp =>
    have h1 : n.vproof.isSome := by simp [hv]
    simp only [Option.isSome_some, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    by_cases c1 : (!ctx.left () && n.send.isNone &&
        ProtocolDefinitions.expired n.params.duration0 n.params.size
        (ctx.failures ()) n.start
        (if etime > n.time then etime else n.time)) = true
    · simp only [c1, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none,
        ProtocolDefinitions.expired, decide_eq_true_eq] at c1
      have :=
        HStepRS.tsend (addr := addr) (crypto := crypto) (codec := codec) (honest := honest)
        (signed := signed) (c := c) (ctx := ctx) etime h1 c1.1.2 c1.2 c1.1.1
      convert this using 2
      all_goals simp
        [pc0RS, hv, bcastRS, idProcedures,
        transmitAll_id, rawVote, unwrapCert, EnumeratedNetwork.sign]
      all_goals (split_ifs <;> first | rfl | simp_all)
    · simp only [c1, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none,
        ProtocolDefinitions.expired, decide_eq_true_eq, and_assoc] at c1
      by_cases c2 :
          (!ctx.left () && n.send.isSome &&
            ProtocolDefinitions.expired n.params.duration0
          n.params.size (ctx.failures ()) n.sent
            (if etime > n.time then etime else n.time)) = true
      · simp only [c2, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true',
          ProtocolDefinitions.expired, decide_eq_true_eq] at c2
        have :=
          HStepRS.tresend (addr := addr) (crypto := crypto) (codec := codec) (honest := honest)
          (signed := signed) (c := c) (ctx := ctx) etime h1 c2.1.2 c2.2
            c2.1.1
        convert this using 2
        all_goals simp
          [hv, bcastRS, idProcedures, transmitAll_id, rawVote,
          unwrapCert, EnumeratedNetwork.sign]
      · simp only [c2, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true',
          ProtocolDefinitions.expired, decide_eq_true_eq, and_assoc] at c2
        have :=
          HStepRS.tquiet (addr := addr) (crypto := crypto) (codec := codec) (honest := honest)
          (signed := signed) (c := c) (ctx := ctx) etime h1 c1 c2
        convert this using 2
        all_goals simp [hv]

private theorem h_stepOf_handle_message_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (c : Time)
    (ctx : HSViewChangeVoteAPI.Context)
    (n : VNodeRS) (emsg : Runtime.Message) (esigs : List Signature) :
    HStepRS crypto addr codec honest signed c ctx n (.message emsg esigs)
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx := ctx,
          evt := .message emsg esigs }).1
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx := ctx,
          evt := .message emsg esigs }).2 := by
  unfold HSViewChangeVoteImplementation.handleHelper
  simp only
  rcases hd : codec.dec emsg with _ | ⟨pcert0 | ⟨src, raw, proof⟩ | proof⟩
  · exact .same _ (fun _ h => by cases h)
  · exact .same _ (fun _ h => by cases h)
  · simp only
    by_cases c1 : src ∈ n.votes
    · simp only [c1, ↓reduceIte]; exact .same _ (fun _ h => by cases h)
    by_cases c2 : src ≥ n.params.size
    · simp only [c1, c2, ↓reduceIte]; exact .same _ (fun _ h => by cases h)
    by_cases c3 : esigs.length ≠ 1
    · simp only [c1, c2, ne_eq, c3, not_false_eq_true, ↓reduceIte]
      exact .same _ (fun _ h => by cases h)
    have c3' : esigs.length = 1 := by omega
    simp only [c1, c2, c3', ne_eq, not_true_eq_false, ↓reduceIte]
    rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
    · exact .same _ (fun _ h => by cases h)
    · simp only
      by_cases c4 : ((idProcedures crypto addr honest signed c).verify src raw
          esigs[0]! () &&
          (if n.vproof.isSome = true then RuntimeLibrary.futureTrue
            else ctx.checkViewProof proof) ()) = true
      · simp only [c4, ↓reduceIte]
        rw [Bool.and_eq_true] at c4
        have hver : EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () =
            true := c4.1
        have h3 : n.vproof.isSome ∨ ctx.checkViewProof proof () = true := by
          by_cases hvs : n.vproof.isSome = true
          · exact Or.inl hvs
          · right; have := c4.2; simpa [hvs] using this
        have hs : src < n.params.size := by unfold NodeID at *; omega
        by_cases c5 : pcert.isSome ∧
            ctx.checkPrepareCertificate pcert.get! () = none
        · have c5' : (!(!pcert.isSome ||
              ((if pcert.isSome = true then ctx.checkPrepareCertificate
                                             pcert.get!
                else RuntimeLibrary.futureNone) ()).isSome)) = true := by
            simp [c5.1, c5.2]
          simp only [c5', ↓reduceIte]
          have :=
            HStepRS.enter (addr := addr) (crypto := crypto) (codec := codec) (honest := honest)
            (signed := signed) (c := c) (ctx := ctx) (n := n) emsg esigs src
              raw proof pcert
            hd c1 hs c3' hr hver h3 c5
          convert this using 2
          all_goals (simp only [vSealRS, idProcedures, EnumeratedNetwork.clock,
              HSViewChangeVoteImplementation.enterBy,
              HSViewChangeVoteImplementation.relayEntry, relayRS, transmitAll_id,
            Bool.and_eq_true]; try (split <;> rfl))
          all_goals (split_ifs <;> first | rfl | simp_all)
        · have c5' : (!(!pcert.isSome ||
              ((if pcert.isSome = true then ctx.checkPrepareCertificate
                                             pcert.get!
                else RuntimeLibrary.futureNone) ()).isSome)) = false := by
            cases hpc : pcert.isSome
            · simp
            · have : ¬ ctx.checkPrepareCertificate pcert.get! () = none :=
                  fun h => c5 ⟨hpc, h⟩
              simpa [Option.isSome_iff_ne_none] using this
          simp only [c5', Bool.false_eq_true, ↓reduceIte]
          by_cases c6 :
              Quorum.superminority n.params.size (n.voters.length + 1) ∧
              n.send = none
          · have c6' : (Quorum.superminority n.params.size
                (n.voters ++
                  [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
                  HSViewChangeVoteImplementation.Record))]).length &&
                n.send.isNone) = true := by
              simp [c6.1, c6.2]
            simp only [c6', ↓reduceIte]
            have := HStepRS.votesend (addr := addr) (crypto := crypto) (codec := codec)
              (honest := honest)
              (signed := signed) (c := c) (ctx := ctx) (n := n) emsg esigs src
                raw proof pcert
              hd c1 hs c3' hr hver h3 c5 c6
            convert this using 2
            all_goals
              (try simp only [vSealRS, idProcedures, EnumeratedNetwork.clock,
              HSViewChangeVoteImplementation.enterBy,
              HSViewChangeVoteImplementation.relayEntry, relayRS, transmitAll_id,
                pc0RS, bcastRS,
              transmitAll_id, EnumeratedNetwork.sign, rawVote, unwrapCert,
                        List.length_append,
              List.length_singleton, Finset.empty_union]; try (split <;> rfl))
            all_goals (split_ifs <;> first | rfl | simp_all)
            all_goals (cases hi : ctx.interrupt () <;> simp_all)
          · have c6': (Quorum.superminority n.params.size
                (n.voters ++
                  [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
                  HSViewChangeVoteImplementation.Record))]).length &&
                n.send.isNone) = false := by
              simpa [Option.isNone_iff_eq_none, ← Option.ne_none_iff_isSome]
                  using c6
            simp only [c6', Bool.false_eq_true, ↓reduceIte]
            have := HStepRS.vote (addr := addr) (crypto := crypto) (codec := codec)
              (honest := honest)
              (signed := signed) (c := c) (ctx := ctx) (n := n) emsg esigs src
                raw proof pcert
              hd c1 hs c3' hr hver h3 c5 c6
            convert this using 2
            all_goals
              (try simp only [vSealRS, idProcedures, EnumeratedNetwork.clock,
              HSViewChangeVoteImplementation.enterBy,
              HSViewChangeVoteImplementation.relayEntry, relayRS, transmitAll_id,
              List.length_append, List.length_singleton]; try (split <;> rfl))
            all_goals (split_ifs <;> first | rfl | simp_all)
      · simp only [c4, Bool.false_eq_true, ↓reduceIte]; exact .same _
            (fun _ h => by cases h)
    · exact .same _ (fun _ h => by cases h)
    · exact .same _ (fun _ h => by cases h)
  · simp only
    by_cases c1 : n.vproof = none
    · have c1' : n.vproof.isNone = true := by simp [c1]
      by_cases c2 : ctx.checkViewProof proof () = true
      · simp only [c1', c2, ↓reduceIte]
        have := HStepRS.entry (addr := addr) (crypto := crypto) (codec := codec)
          (honest := honest) (signed := signed) (c := c) (ctx := ctx) (n := n)
          emsg esigs proof hd c1 c2
        convert this using 2
        all_goals simp [vSealRS, idProcedures, EnumeratedNetwork.clock,
          HSViewChangeVoteImplementation.enterBy,
          HSViewChangeVoteImplementation.relayEntry, relayRS, transmitAll_id, c1]
        all_goals (cases ctx.interrupt () <;> rfl)
      · simp only [c1', c2, Bool.false_eq_true, ↓reduceIte]
        exact .same _ (fun _ h => by cases h)
    · have c1' : n.vproof.isNone = false := by
        cases h : n.vproof <;> simp_all
      simp only [c1', Bool.false_eq_true, ↓reduceIte]
      exact .same _ (fun _ h => by cases h)

private theorem h_stepOf_handle_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (c : Time)
    (ctx : HSViewChangeVoteAPI.Context) (n : VNodeRS) (evt : Event) :
    HStepRS crypto addr codec honest signed c ctx n evt
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx :=
            ctx, evt := evt }).1
      (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr honest signed c, env := ∅, ctx :=
            ctx, evt := evt }).2 := by
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · exact h_stepOf_handle_interrupt_rs crypto (addr := addr) codec honest signed c ctx n
  · exact h_stepOf_handle_timeout_rs crypto (addr := addr) codec honest signed c ctx n etime
  · exact h_stepOf_handle_message_rs crypto (addr := addr) codec honest signed c
        ctx n emsg esigs

private theorem ns_local_ok_rs {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (dest : Nat) (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n)
    (ht : match l with | .timeout time => time ≤ st.sched.time | _ => True) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) (handle n
            { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                st.sched.signed
                (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
              env := ∅, ctx := ctx,
              evt :=
                EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).2 dest,
        nodes := st.nodes.set dest (some (handle n
            { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                st.sched.signed
                (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
              env := ∅, ctx := ctx,
              evt := EnumeratedNetwork.transitionEvent crypto
                (.local_ dest ctx l) }).1) } := by
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          Context Nonce) := by
    refine ⟨hd, by simp [hn], ht⟩
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (not_not.mpr hok)]
  simp only
  have : st.nodes[dest]!.get (of_not_not (not_not.mpr hok)).2.1 =
      n := by simp [hn]
  rw [this]

private theorem ns_local_not_ok_rs {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (dest : Nat) (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : ¬ EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          Context Nonce)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { st with sched := EnumeratedNetwork.schedHandle st.sched
                 (.local_ dest ctx l) } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_left h]
  rcases l with _ | _ | _
  · simp [EnumeratedNetwork.schedHandle]
  · rfl
  · rfl

private theorem step_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    (let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
     st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed ∧
     ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
       (i ∈ st'.sched.donet ↔ i ∈ st.sched.donet) ∧
       st'.sched.donet.get! i = st.sched.donet.get! i) ∨
    (∃ dest ctx l n n' buf, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]! = some n ∧
      (match l with | .timeout time => time ≤ st.sched.time | _ => True) ∧
      (NodesAtDir crypto addr st →
        HStepRS crypto addr codec (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) ctx n
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) n' buf) ∧
      EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr =
        { sched := EnumeratedNetwork.schedTransmit crypto
            addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) buf dest,
          nodes := st.nodes.set dest (some n') }) := by
  rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
  · left
    rcases g with _ | _ | _
    · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk]
    · by_cases h : EnumeratedNetwork.TickOk st.sched st.nodes.length <;>
        simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, h]
    · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk]
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            HSViewChangeNetwork.Transition Nonce)
    · right
      obtain ⟨hd, hs, ht⟩ := hok
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨dest, ctx, l, n, ?n', ?buf, rfl, hd, hn, ht, ?hs, ?he⟩
      case he => rw [ns_local_ok_rs crypto (addr := addr) _ st dest ctx l n hd hn ht]
      case hs =>
        intro hD
        simp only [HSViewChangeVoteImplementation.program,
          handle_procedures_at crypto (addr := addr) codec st hD dest n hn]
        exact h_stepOf_handle_rs crypto (addr := addr) codec _ _ _ ctx n _
    · left
      rw [ns_local_not_ok_rs crypto (addr := addr) _ st dest ctx l hok]
      refine ⟨rfl, ?_, ?_⟩
      · unfold EnumeratedNetwork.schedHandle; split <;> (try split) <;>
            (try split) <;> rfl
      · intro i hi hs
        rcases l with _ | t | _
        · simp [EnumeratedNetwork.schedHandle]
        · simp only [EnumeratedNetwork.schedHandle]
          by_cases hid : i = dest
          · subst hid
            have ht : ¬ t ≤ st.sched.time := fun ht => hok ⟨hi, hs, ht⟩
            simp [ht]
          · have hne : i ≠ dest := hid
            split_ifs <;> simp
                [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne, hne]
        · simp [EnumeratedNetwork.schedHandle]

private theorem schedTransmit_signed_rs {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (buf : Buffer) (src : Nat) : (EnumeratedNetwork.schedTransmit crypto addr sched buf src).signed =
      sched.signed ∪ EnumeratedNetwork.sealMessages buf src ∧
      (EnumeratedNetwork.schedTransmit crypto addr sched buf src).donet = sched.donet := by
  unfold EnumeratedNetwork.schedTransmit; split <;> simp

private theorem schedHandle_signed_rs {Argument Nonce : Type}
    (sched : EnumeratedNetwork.Schedule) (tr : EnumeratedNetwork.Transition Argument Nonce) :
    (EnumeratedNetwork.schedHandle sched tr).signed = sched.signed := by
  unfold EnumeratedNetwork.schedHandle; split <;> (try split) <;> (try split) <;> rfl

private theorem step_signed_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    st.sched.signed ⊆ (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).sched.signed := by
  rcases step_rs crypto (addr := addr) codec st
      tr with ⟨-, h, -⟩ | ⟨dest, ctx, l, n, n', buf, -, -, -, -, -, he⟩
  · rw [h]
  · rw [he]
    simp only [(schedTransmit_signed_rs _ _ _ _).1, schedHandle_signed_rs]
    exact Finset.subset_union_left

private theorem step_length_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes.length =
      st.nodes.length := by
  have := congrArg List.length (ProofBuilder.nextState_map_isSome crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr)
  simpa using this

private theorem step_is_some_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (i : Nat) : (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      tr).nodes[i]!.isSome = st.nodes[i]!.isSome := by
  have hm := ProofBuilder.nextState_map_isSome crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr
  have hl := step_length_rs (addr := addr) crypto codec st tr
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi]
    have := congrArg (fun l => l[i]?) hm
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi]
        at this
    simpa using this
  · rw [getElem!_neg _ i (by omega), getElem!_neg _ i hi]

private theorem step_honest_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    EnumeratedNetwork.honestNodes (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      EnumeratedNetwork.honestNodes st.nodes := by
  have hl := step_length_rs (addr := addr) crypto codec st tr
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, hl]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa [EnumeratedNetwork.honestNodes] using h2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    have := step_is_some_rs (addr := addr) crypto codec st tr i
    rwa [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at this

private theorem step_seqHonest_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    AbstractHSViewChangeVote.seqHonest (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      AbstractHSViewChangeVote.seqHonest st.nodes :=
  step_honest_rs crypto (addr := addr) codec st tr

private theorem verify_mono_rs {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed signed' : Finset EnumeratedNetwork.Envelope)
    (hs : signed ⊆ signed') (a : NodeID) (b : Runtime.Message) (c : Signature)
    (h : EnumeratedNetwork.verify crypto honest signed a b c () = true) :
    EnumeratedNetwork.verify crypto honest signed' a b c () = true := by
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, fun hh => hs (h.2 hh)⟩

private theorem nodeVotersInvar_mono_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st st' : HSViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (hh : EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes)
    (hs : st.sched.signed ⊆ st'.sched.signed)
    (hl : st'.nodes.length = st.nodes.length)
    (h : NodeVotersInvar crypto codec st votes voters) :
    NodeVotersInvar crypto codec st' votes voters := by
  intro i hi
  obtain ⟨a, b, c, d⟩ := h i hi
  refine ⟨?_, by rw [hl]; exact b, c, d⟩
  rw [hh]
  exact verify_mono_rs crypto _ _ _ hs _ _ _ a

private theorem append_get_rs {α : Type} [Inhabited α] (xs : List α)
    (x : α) (i : Nat) : (xs ++ [x])[i]! =
      if i <
      xs.length then xs[i]! else if i = xs.length then x else default := by
  by_cases h1 : i < xs.length
  · rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i h1]
    simp [List.getElem_append_left h1, h1]
  · by_cases h2 : i = xs.length
    · subst h2
      rw [getElem!_pos _ _ (by simp)]
      simp
    · rw [getElem!_neg _ i (by simp; omega)]
      simp [h1, h2]

private theorem voterIDs_append_rs
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (src : NodeID) (rec_ : HSViewChangeVoteImplementation.Record) :
    HSViewChangeVoteImplementation.voterIDs (voters ++ [(src, rec_)]) =
      insert src (HSViewChangeVoteImplementation.voterIDs voters) := by
  ext x
  simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn,
    Finset.mem_insert, List.length_append, List.length_singleton, append_get_rs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h1 : i < voters.length
    · right; exact ⟨i, h1, by simp [h1]⟩
    · left; have : i = voters.length := by omega
      subst this; simp
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨voters.length, by omega, by simp⟩
    · exact ⟨i, by omega, by simp [hi]⟩

private theorem get_insert_ne_rs {K V : Type} [DecidableEq K] [Inhabited V]
    (m : Dafny.Map K V)
    (k x : K) (v : V) (h : x ≠ k) : (m.insert k v).get! x = m.get! x := by
  simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ h]

private theorem new_voter_rs {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (src : NodeID) (raw : Runtime.Message) (pcert : Option ValueCertificate)
    (sig : Signature) (vval : ViewValue)
    (h1 : HSViewChangeVoteImplementation.voterIDs voters = votes.keys)
    (h2 : Partition.count (voterPartition st.nodes.length voters) =
        voters.length) (h3 : NodeVotersInvar crypto codec st votes voters)
    (hv : src ∉ votes) (hs : src < st.nodes.length)
    (hver : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      src raw sig () = true) (hr : codec.dec raw = some (.rawVote pcert))
    (hval : pcert.isNone → vval.isNone) :
    let voters' := voters ++ [(src, { raw := raw, pcert := pcert, sig := sig })]
    let votes' :=
      votes.insert src ({ raw := raw, pcert := pcert, sig := sig }, vval)
    HSViewChangeVoteImplementation.voterIDs voters' = votes'.keys ∧
    Partition.count (voterPartition st.nodes.length voters') = voters'.length ∧
    NodeVotersInvar crypto codec st votes' voters' := by
  intro voters' votes'
  have hlt : ∀ i : Nat, i < voters.length → voters[i]!.1 < st.nodes.length :=
    fun i hi => (h3 i hi).2.1
  have hnot : src ∉ HSViewChangeVoteImplementation.voterIDs voters := by
    rw [h1, Dafny.Map.mem_keys]; exact hv
  have hlt' : ∀ i : Nat, i < voters'.length →
      voters'[i]!.1 < st.nodes.length := by
    intro i hi
    simp only [voters', List.length_append, List.length_singleton] at hi
    simp only [voters', append_get_rs]
    by_cases hi1 : i < voters.length
    · simp only [hi1, ↓reduceIte]; exact hlt i hi1
    · have : i = voters.length := by omega
      simp [this, hs]
  refine ⟨?_, ?_, ?_⟩
  · simp only [voters', votes', voterIDs_append_rs, Dafny.Map.keys_insert, h1]
  · rw [voterPartition_count _ _ hlt', voterIDs_append_rs,
      Finset.card_insert_of_notMem hnot, ← voterPartition_count _ _ hlt, h2]
    simp [voters']
  · intro i hi
    simp only [voters', List.length_append, List.length_singleton] at hi
    by_cases hi1 : i < voters.length
    · obtain ⟨a, b, c, d⟩ := h3 i hi1
      simp only [voters', append_get_rs, hi1, ↓reduceIte]
      refine ⟨a, b, c, ?_⟩
      have hne : voters[i]!.1 ≠ src := by
        intro he
        apply hnot
        rw [← he]
        simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
        exact ⟨i, hi1, rfl⟩
      split at d
      next pc hpc =>
        obtain ⟨d1, d2, d3, d4⟩ := d
        refine ⟨d1, ?_, ?_, ?_⟩
        · simp only [votes', Dafny.Map.mem_insert]; exact Or.inr d2
        · simp only [votes', get_insert_ne_rs _ _ _ _ hne]; exact d3
        · simp only [votes', get_insert_ne_rs _ _ _ _ hne]; exact d4
      · exact d.elim
    · have hi2 : i = voters.length := by omega
      subst hi2
      simp only [voters', append_get_rs, lt_irrefl, ↓reduceIte]
      refine ⟨hver, hs, by simp [hr], ?_⟩
      simp only [hr]
      refine ⟨trivial, by
          simp [votes'], by simp only [votes', Dafny.Map.get!_insert_self], ?_⟩
      simp only [votes', Dafny.Map.get!_insert_self]
      exact hval

private theorem h_step_votes_rs {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {honest : List Bool} {signed : Finset EnumeratedNetwork.Envelope} {c : Time}
    {ctx : HSViewChangeVoteAPI.Context}
    {n : VNodeRS} {evt : Event} {n' : VNodeRS} {buf : Buffer}
    (h : HStepRS crypto addr codec honest signed c ctx n evt n' buf) :
    (n'.votes = n.votes ∧ n'.voters = n.voters) ∨
    ∃ src raw pcert sig vval, src ∉ n.votes ∧ src < n.params.size ∧
      EnumeratedNetwork.verify crypto honest signed src raw sig () = true ∧
      codec.dec raw = some (.rawVote pcert) ∧
      (pcert.isNone → Option.isNone vval) ∧ n'.votes =
        n.votes.insert src ({ raw := raw, pcert := pcert, sig := sig }, vval) ∧
      n'.voters = n.voters ++
        [(src, { raw := raw, pcert := pcert, sig := sig })] := by
  cases h with
  | vote emsg esigs src raw proof pcert hd hv hs hl hr hver =>
    right
    refine ⟨src, raw, pcert, esigs[0]!, _, hv, hs, hver, hr, ?_, rfl, rfl⟩
    intro hn; simp [Option.isNone_iff_eq_none.mp hn]
  | votesend emsg esigs src raw proof pcert hd hv hs hl hr hver =>
    right
    refine ⟨src, raw, pcert, esigs[0]!, _, hv, hs, hver, hr, ?_, rfl, rfl⟩
    intro hn; simp [Option.isNone_iff_eq_none.mp hn]
  | _ => left; exact ⟨rfl, rfl⟩

private theorem h_step_keep_rs {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {honest : List Bool} {signed : Finset EnumeratedNetwork.Envelope} {c : Time}
    {ctx : HSViewChangeVoteAPI.Context}
    {n : VNodeRS} {evt : Event} {n' : VNodeRS} {buf : Buffer}
    (h : HStepRS crypto addr codec honest signed c ctx n evt n' buf) :
    n'.params = n.params ∧ (n.send.isSome → n'.send = n.send) ∧
      (n.vproof.isSome → n'.vproof = n.vproof) := by
  cases h with
  | same => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | tidle => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | wake _ _ _ h1 => exact ⟨rfl, fun _ => rfl, fun h => by simp [h1] at h⟩
  | tsend _ _ h2 => exact ⟨rfl, fun h => by simp [h2] at h, fun _ => rfl⟩
  | tresend => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | tquiet => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | enter => exact ⟨rfl, fun _ => rfl, fun h => by simp [h]⟩
  | vote => exact ⟨rfl, fun _ => rfl, fun h => by simp [h]⟩
  | votesend _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn =>
    exact ⟨rfl, fun h => by simp [hn.2] at h, fun h => by simp [h]⟩
  | entry _ _ _ _ h1 => exact ⟨rfl, fun _ => rfl, fun h => by simp [h1] at h⟩

private theorem h_step_buf_rs {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {honest : List Bool} {signed : Finset EnumeratedNetwork.Envelope} {c : Time}
    {ctx : HSViewChangeVoteAPI.Context}
    {n : VNodeRS} {evt : Event} {n' : VNodeRS} {buf : Buffer}
    (h : HStepRS crypto addr codec honest signed c ctx n evt n' buf) :
    ∀ x ∈ buf, n'.vproof.isSome ∧ (∃ d < n.params.size,
      x.dest = EnumeratedNetwork.rankAddress (crypto.directory addr) d) ∧
      ((n'.send.isSome ∧
      x.msg = codec.enc (HSViewChangeVoteImplementation.Message.vote n.params.id
        (codec.enc (rawVote n'.send.get!)) n'.vproof.get!.1) ∧
      x.sigs = [codec.enc (rawVote n'.send.get!)]) ∨
      (x.msg = codec.enc (HSViewChangeVoteImplementation.Message.entry
        n'.vproof.get!.1) ∧ x.sigs = [])) := by
  intro x hx
  cases h with
  | tsend _ h1 =>
    simp only [bcastRS, Dafny.Set.mem_ofFn] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨h1, ⟨d, hd, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | tresend _ h1 h2 =>
    simp only [bcastRS, Dafny.Set.mem_ofFn] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨h1, ⟨d, hd, rfl⟩, Or.inl ⟨h2, rfl, rfl⟩⟩
  | votesend =>
    simp only [Finset.mem_union] at hx
    rcases hx with hx | hx
    · split at hx
      · simp only [relayRS, Dafny.Set.mem_ofFn] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        refine ⟨?_, ⟨d, hd, rfl⟩, Or.inr ⟨?_, rfl⟩⟩ <;> simp_all
      · simp at hx
    · simp only [bcastRS, Dafny.Set.mem_ofFn] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      refine ⟨?_, ⟨d, hd, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
      split <;> simp_all
  | wake | enter | vote | entry =>
    first
    | (simp only [relayRS, Dafny.Set.mem_ofFn] at hx
       obtain ⟨d, hd, rfl⟩ := hx
       refine ⟨?_, ⟨d, hd, rfl⟩, Or.inr ⟨?_, rfl⟩⟩ <;> simp_all)
    | (split at hx
       · simp only [relayRS, Dafny.Set.mem_ofFn] at hx
         obtain ⟨d, hd, rfl⟩ := hx
         refine ⟨?_, ⟨d, hd, rfl⟩, Or.inr ⟨?_, rfl⟩⟩ <;> simp_all
       · simp at hx)
  | _ => simp at hx

private theorem node_step_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st)
    (j : Nat) (m' : VNodeRS) (h : (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      tr).nodes[j]! = some m') :
    ∃ m, st.nodes[j]! = some m ∧ m'.params = m.params ∧
      (m.send.isSome → m'.send = m.send) ∧
      (m.vproof.isSome → m'.vproof = m.vproof) := by
  rcases step_rs crypto (addr := addr) codec st
      tr with ⟨he, -, -⟩ | ⟨dest, ctx, l, n0, n', buf, -, hd, hn0, -, hstep, he⟩
  · rw [he] at h
    exact ⟨m', h, rfl, fun _ => rfl, fun _ => rfl⟩
  · rw [he] at h
    simp only [List.getElem!_set_option] at h
    split_ifs at h with hc
    · obtain ⟨rfl, -⟩ := hc
      cases h
      exact ⟨n0, hn0, h_step_keep_rs (hstep hD)⟩
    · exact ⟨m', h, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem step_params_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) : interpretParams (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      interpretParams st.nodes := by
  have hl := step_length_rs (addr := addr) crypto codec st tr
  unfold interpretParams
  simp only [step_seqHonest_rs, hl, step_is_some_rs]
  split_ifs with h
  · obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp
      ((step_is_some_rs crypto (addr := addr) codec st tr _).trans h.2)
    obtain ⟨m, hm, hp, -⟩ := node_step_rs crypto (addr := addr) codec st tr hD _ m' hm'
    simp [hm, hm', hp]
  · rfl

private theorem pending_old_rs
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st st' : HSViewChangeNetwork.State) (evt : EnumeratedNetwork.MessageEvent)
    (h3 : PendingMessageInvar codec st evt) (hin : evt ∈ st.sched.pendingm)
    (hstable : st.sched.stable → st'.sched.stable)
    (htime : st.sched.time ≤ st'.sched.time)
    (htime2 : evt.dest < st.nodes.length → st'.sched.time ≤ evt.created +
        st'.sched.delay + 1) (hl : st'.nodes.length = st.nodes.length)
    (hnode : ∀ (j : Nat) (m' : VNodeRS), st'.nodes[j]! =
      some m' → ∃ m : VNodeRS, st.nodes[j]! = some m ∧
      (m.send.isSome → m'.send = m.send) ∧
        (m.vproof.isSome → m'.vproof = m.vproof)) :
    PendingMessageInvar codec st' evt := by
  intro _
  obtain ⟨a, b, c, d⟩ := h3 hin
  refine ⟨hstable a, le_trans b htime, fun hd => htime2 (by omega), ?_⟩
  rintro ⟨hsl, hss⟩
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hss
  obtain ⟨m, hm, hs, hv⟩ := hnode _ _ hm'
  have := d ⟨by omega, by simp [hm]⟩
  rw [hm, Option.get!_some] at this
  obtain ⟨d1, d2, d3⟩ := this
  rw [hm', Option.get!_some, hv d2]
  rcases d3 with ⟨d4, d5, d6, d7⟩ | ⟨d4, d5⟩
  · rw [hs d5]; exact ⟨d1, d2, Or.inl ⟨d4, d5, d6, d7⟩⟩
  · exact ⟨d1, d2, Or.inr ⟨d4, d5⟩⟩

theorem reachable_nodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome)
    (h3 : NodeInvar crypto codec st id st.nodes[id]!.get!) (h4 :
      let node := st.nodes[id]!.get!
      HSViewChangeVoteImplementation.voterIDs node.voters = node.votes.keys ∧
      Partition.count (voterPartition st.nodes.length node.voters) =
        node.voters.length ∧
      NodeVotersInvar crypto codec st node.votes node.voters)
    (hD : NodesAtDir crypto addr st) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let node' := st'.nodes[id]!.get!
    HSViewChangeVoteImplementation.voterIDs node'.voters = node'.votes.keys ∧
    Partition.count (voterPartition st'.nodes.length node'.voters) =
      node'.voters.length ∧
    NodeVotersInvar crypto codec st' node'.votes node'.voters := by
  intro st' node'
  have hl : st'.nodes.length = st.nodes.length :=
      step_length_rs crypto (addr := addr) codec st tr
  have hh : EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes :=
    step_honest_rs crypto (addr := addr) codec st tr
  have hs : st.sched.signed ⊆ st'.sched.signed :=
      step_signed_rs crypto (addr := addr) codec st tr
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2
  rw [hn, Option.get!_some] at h3 h4
  obtain ⟨k1, k2, k3⟩ := h4
  have keep : node'.votes = n.votes → node'.voters = n.voters →
      HSViewChangeVoteImplementation.voterIDs node'.voters = node'.votes.keys ∧
      Partition.count (voterPartition st'.nodes.length node'.voters) =
        node'.voters.length ∧
      NodeVotersInvar crypto codec st' node'.votes node'.voters := by
    intro e1 e2
    rw [e1, e2, hl]
    exact ⟨k1, k2, nodeVotersInvar_mono_rs crypto codec st st' _ _ hh hs hl k3⟩
  rcases step_rs crypto (addr := addr) codec st
      tr with ⟨he, -, -⟩ | ⟨dest, ctx, l, n0, n', buf, -, hd, hn0, -, hstep, he⟩
  · have : node' = n := by simp only [node', st', he, hn, Option.get!_some]
    exact keep (by rw [this]) (by rw [this])
  · by_cases hdi : dest = id
    · subst hdi
      rw [hn] at hn0
      cases hn0
      have : node' = n' := by
        simp only [node', st', he, List.getElem!_set_option, h1, and_self,
            ↓reduceIte, Option.get!_some]
      rcases h_step_votes_rs (hstep hD) with ⟨e1, e2⟩ |
          ⟨src, raw, pcert, sig, vval, hv, hsz, hver, hr, hval, e1, e2⟩
      · exact keep (by rw [this, e1]) (by rw [this, e2])
      · rw [this, e1, e2]
        have hsz' : src < st'.nodes.length := by rw [hl, ← h3.2.2.1]; exact hsz
        have := new_voter_rs crypto codec st' n.votes n.voters src raw
          pcert sig vval k1 (by rw [hl]; exact k2)
            (nodeVotersInvar_mono_rs crypto codec st st' _ _ hh hs hl k3) hv
          hsz' (by rw [hh]; exact verify_mono_rs crypto _ _ _ hs _ _ _ hver) hr
            hval
        exact this
    · have : node' = n := by
        simp only [node', st', he, List.getElem!_set_option, hdi, false_and,
            ↓reduceIte, hn, Option.get!_some]
      exact keep (by rw [this]) (by rw [this])

private theorem dec_enc_rs
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    (h : Codec.Invertible codec) (x : HSViewChangeVoteImplementation.Message) :
    codec.dec (codec.enc x) = some x := by
  simpa [Codec.invertibleFor] using h x

theorem reachable_pendingMessageInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : NodesInvar crypto codec st) (h3 : PendingMessageInvar codec st evt)
    (hD : NodesAtDir crypto addr st) :
    PendingMessageInvar codec (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr) evt := by
  have hl := step_length_rs (addr := addr) crypto codec st tr
  have hnode : ∀ (j : Nat) (m' : VNodeRS),
      (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).nodes[j]! = some m' → ∃ m : VNodeRS, st.nodes[j]! = some m ∧
        (m.send.isSome → m'.send = m.send) ∧
          (m.vproof.isSome → m'.vproof = m.vproof) := by
    intro j m' h
    obtain ⟨m, a, -, b, c⟩ := node_step_rs crypto (addr := addr) codec st tr hD j m' h
    exact ⟨m, a, b, c⟩
  rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rcases g with _ | _ | _
    · have he : EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          (.global .stabilize) =
            { st with sched := { st.sched with stable := true } } := by
        simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk]
      intro hin
      have hin0 : evt ∈ st.sched.pendingm := by rw [he] at hin; exact hin
      exact pending_old_rs codec st _ evt h3 hin0
        (by rw [he]; simp) (by rw [he])
        (by rw [he]; intro hd; exact ((h3 hin0).2.2.1 hd)) hl hnode hin
    · by_cases hT : EnumeratedNetwork.TickOk st.sched st.nodes.length
      · have he : EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            (.global .tick) =
              { st with sched :=
                         { st.sched with time := st.sched.time + 1 } } := by
          simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hT]
        intro hin
        have hin0 : evt ∈ st.sched.pendingm := by rw [he] at hin; exact hin
        exact pending_old_rs codec st _ evt h3 hin0 (by rw [he]; simp)
          (by rw [he]; simp)
          (by rw [he]; intro hd; have := hT.1 evt ⟨hin0, hd⟩; simp; omega) hl
            hnode hin
      · have he : EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            (.global .tick) = st := by
          simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hT]
        rw [he]; exact h3
    · have he : EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          (.global .noop) = st := by
        simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk]
      rw [he]; exact h3
  · obtain ⟨f1, f2, f3, -⟩ := NetworkSimplification.schedHandle_facts st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          HSViewChangeNetwork.Transition Nonce)
    obtain ⟨g1, -, -⟩ := ProofBuilder.schedHandle_fields st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          HSViewChangeNetwork.Transition Nonce)
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            HSViewChangeNetwork.Transition Nonce)
    · obtain ⟨hd, hs, ht⟩ := hok
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      have hstep :=
        h_stepOf_handle_rs (addr := addr) crypto codec (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) ctx n
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      have he := ns_local_ok_rs (addr := addr) crypto
        (HSViewChangeVoteImplementation.program.handle codec) st dest
        ctx l n hd hn ht
      generalize hr :
          HSViewChangeVoteImplementation.handleHelper codec n _ = r at hstep
      have he' : EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          (.local_ dest ctx l) =
          { sched := EnumeratedNetwork.schedTransmit crypto
              addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest,
            nodes := st.nodes.set dest (some r.1) } := by
        rw [he, ← hr]
        simp only [HSViewChangeVoteImplementation.program,
          handle_procedures_at crypto (addr := addr) codec st hD dest n hn]
      obtain ⟨t1, t2, -, -⟩ := NetworkSimplification.schedTransmit_facts crypto addr
        (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest
      obtain ⟨u1, -, -⟩ := ProofBuilder.schedTransmit_fields crypto
        addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest
      intro hin
      rw [he'] at hin ⊢
      simp only at hin ⊢
      by_cases hold : evt ∈ st.sched.pendingm
      · have := pending_old_rs codec st
          { sched := EnumeratedNetwork.schedTransmit crypto
              addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest,
            nodes := st.nodes.set dest (some r.1) } evt h3 hold
          (by simp only [u1, g1]; exact id)
            (by simp only [t1, f1]; exact le_refl _)
          (by simp only [t1, f1, t2, f2]; exact (h3 hold).2.2.1)
          (by simp) (by simpa [he'] using hnode)
        exact this hin
      ·
        unfold EnumeratedNetwork.schedTransmit at hin ⊢
        split_ifs at hin ⊢ with hst
        · simp only [Finset.mem_union, EnumeratedNetwork.mem_transmitMessages] at hin
          rcases hin with hin | ⟨x, hx, _, -, rfl⟩
          · exact absurd (f3 hin) hold
          · obtain ⟨b2, b3, b4⟩ := h_step_buf_rs (addr := addr) hstep x hx
            have hid : n.params.id = dest :=
                (h2 dest ⟨hd, by simp [hn]⟩).2.2.2.1 |>.symm ▸ by simp [hn]
            simp only
            refine ⟨hst, le_refl _, fun _ => Nat.le_succ_of_le
                (Nat.le_add_right _ _), ?_⟩
            rintro -
            have hg : (st.nodes.set dest (some r.1))[dest]! = some r.1 := by
              simp only [List.getElem!_set_option, hd, and_self, ↓reduceIte]
            rw [hg, Option.get!_some]
            rcases b4 with ⟨b1, b4, b5⟩ | ⟨b4, b5⟩
            · rw [b4, b5, dec_enc_rs h1, hid]
              exact ⟨rfl, b2, Or.inl ⟨trivial, b1, rfl, rfl⟩⟩
            · rw [b4, b5, dec_enc_rs h1]
              exact ⟨rfl, b2, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd (f3 hin) hold
    · rw [ns_local_not_ok_rs crypto (addr := addr) _ st dest ctx l hok]
      intro hin
      exact pending_old_rs codec st _ evt h3 (f3 hin)
        (by simp [g1]) (by simp [f1])
        (by simp only [f1, f2]; exact (h3 (f3 hin)).2.2.1)
        (by simp)
        (by simpa [ns_local_not_ok_rs crypto (addr := addr) _ st dest ctx l hok] using hnode)
          hin

private theorem nodeInvar_frame_rs {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st st' : HSViewChangeNetwork.State) (id : Nat) (n : VNodeRS)
    (h : NodeInvar crypto codec st id n)
    (hp : interpretParams st'.nodes = interpretParams st.nodes)
    (hl : st'.nodes.length = st.nodes.length)
    (hs : st.sched.signed ⊆ st'.sched.signed)
    (hm : id ∈ st'.sched.donet ↔ id ∈ st.sched.donet)
    (hg : st'.sched.donet.get! id = st.sched.donet.get! id)
    (hv : NodeVotersCollectionInvar crypto codec st' n.votes n.voters) :
    NodeInvar crypto codec st' id n := by
  simp only [NodeInvar, hp, hl, hm, hg] at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, rest⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, fun h => hs (a8 h), rest.1,
    rest.2.1, rest.2.2.1,
    rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1, rest.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.1,
    rest.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.2.1,
    rest.2.2.2.2.2.2.2.2.2.2.2.1, hv⟩

private theorem h_step_send_rs {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {honest : List Bool} {signed : Finset EnumeratedNetwork.Envelope} {c : Time}
    {ctx : HSViewChangeVoteAPI.Context}
    {n : VNodeRS} {evt : Event} {n' : VNodeRS} {buf : Buffer}
    (h : HStepRS crypto addr codec honest signed c ctx n evt n' buf) (i : Nat)
    (hi : i < n.params.size) : n'.send = n.send ∨ (n'.send.isSome ∧
      EnumeratedNetwork.Envelope.mk i (codec.enc (rawVote n'.send.get!)) ∈
        EnumeratedNetwork.sealMessages buf i) := by
  have hmem : ∀ x ∈ buf, x.sigs = [codec.enc (rawVote n'.send.get!)] →
      EnumeratedNetwork.Envelope.mk i (codec.enc (rawVote n'.send.get!)) ∈
      EnumeratedNetwork.sealMessages buf i := by
    intro x hx hs
    simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
    refine ⟨x, hx, 0, by simp [hs], ?_⟩
    simp [hs]
  cases h with
  | tsend =>
    right
    exact ⟨rfl, hmem _ ((Dafny.Set.mem_ofFn _ _ _).2 ⟨i, hi, rfl⟩) rfl⟩
  | votesend =>
    right
    exact ⟨rfl, hmem _ (Finset.mem_union.2 (Or.inr
      ((Dafny.Set.mem_ofFn _ _ _).2 ⟨i, hi, rfl⟩))) rfl⟩
  | _ => left; rfl

private theorem nodeInvar_step_int_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (n n' : VNodeRS) (buf : Buffer)
    (h : NodeInvar crypto codec st id n) (hd : id < st.nodes.length)
    (hstep : HStepRS crypto addr codec (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0) ctx n
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ id ctx (.interrupt : EnumeratedNetwork.LocalTransition Nonce))) n' buf)
    (hp : interpretParams (st.nodes.set id (some n')) =
        interpretParams st.nodes) (hv : NodeVotersCollectionInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
          (.local_ id ctx (.interrupt : EnumeratedNetwork.LocalTransition Nonce))) buf id,
        nodes := st.nodes.set id (some n') } n'.votes n'.voters) :
    NodeInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
          (.local_ id ctx (.interrupt : EnumeratedNetwork.LocalTransition Nonce))) buf id,
        nodes := st.nodes.set id (some n') } id n' := by
  obtain ⟨hpar, hsend, hvp⟩ := h_step_keep_rs hstep
  have hsig := h_step_send_rs (addr := addr) hstep id
  simp only [NodeInvar, (schedTransmit_signed_rs _ _ _ _).1,
    (schedTransmit_signed_rs _ _ _ _).2,
    schedHandle_signed_rs, List.length_set, hp, hpar] at h hv ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, -⟩ := h
  have hsig := hsig (by rw [a3]; exact hd)
  simp only [EnumeratedNetwork.transitionEvent] at hstep
  have hdon : (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ id ctx
      (EnumeratedNetwork.LocalTransition.interrupt : EnumeratedNetwork.LocalTransition
          Nonce))).donet =
      st.sched.donet := by simp [EnumeratedNetwork.schedHandle]
  simp only [hdon]
  cases hstep with
  | same => exact ⟨a1, a2, a3, a4, a5, a6, a7, fun h => Finset.mem_union_left _
             (a8 h), a9, a10,
      a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, hv⟩
  | wake proof val ocert h1 h2 =>
    have ht0 : n.time = 0 := a17 (by simp [h1])
    have hs0 : n.send = none := by
      cases hs : n.send
      · rfl
      · have := a9 (by simp [hs]); simp [h1] at this
    have hsm : ¬ Quorum.superminority n.params.size n.voters.length = true := by
      intro hq; have := a10.2 hq; simp [hs0] at this
    refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hv⟩
    all_goals (by_cases hm : id ∈ st.sched.donet <;>
      simp [hm, ht0, hs0, hsm] <;> (try simp [NodeNoSupermajority] at a7 ⊢) <;>
      (try exact a7))
    all_goals
        (intros; (try split_ifs at *) <;> (unfold Time at *; omega))

private theorem donet_time_rs (D : Dafny.Map Nat Time) (id c : Nat)
    (hc : c = if id ∈ D then D.get! id else 0) :
    (id ∉ D → c = 0) ∧ (id ∈ D → c = D.get! id) ∧
      (c > 0 → id ∈ D ∧ c = D.get! id) ∧ (c = 0 → id ∉ D ∨ D.get! id = 0) := by
  by_cases hm : id ∈ D
  · simp only [hm, ↓reduceIte] at hc
    exact ⟨fun h => absurd hm h, fun _ => hc, fun _ => ⟨hm, hc⟩,
        fun h => Or.inr (hc ▸ h)⟩
  · simp only [hm, ↓reduceIte] at hc
    exact ⟨fun _ => hc, fun h => absurd h hm,
        fun h => by omega, fun _ => Or.inl hm⟩

private theorem start_time_rs {α : Type} (vproof : Option α) (c t : Nat)
    (h1 : vproof = none) (ht : t = 0) :
    (if vproof.isNone = true ∧ c > t then c else t) = c := by
  subst h1 ht; simp only [Option.isNone_none, true_and]; split <;> omega

private theorem nodeInvar_msg_enter_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st st' : HSViewChangeNetwork.State) (id c : Nat) (n n' : VNodeRS)
    (vp : ViewProof × ViewValue × Option ValueCertificate)
    (h : NodeInvar crypto codec st id n)
    (hP : interpretParams st'.nodes = interpretParams st.nodes)
    (hl : st'.nodes.length = st.nodes.length)
    (hdon : st'.sched.donet = st.sched.donet)
    (hsig : st.sched.signed ⊆ st'.sched.signed)
    (hc : c = if id ∈ st.sched.donet then st.sched.donet.get! id else 0)
    (hv : NodeVotersCollectionInvar crypto codec st' n'.votes n'.voters)
    (hn' : n' = { n with
                 vproof := if n.vproof.isSome then n.vproof else some vp,
                 time := if n.vproof.isNone ∧ c > n.time then c else n.time,
                 start := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.start,
                 sent := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.sent }) :
    NodeInvar crypto codec st' id n' := by
  subst hn'
  simp only [NodeInvar, hP, hl, hdon] at h hv ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, -⟩ := h
  by_cases h1 : n.vproof = none
  · have ht0 : n.time = 0 := a17 (by simp only [h1, Option.isNone_none])
    have hs0 : n.send = none := by
      cases hs : n.send
      · rfl
      · have := a9 (by simp only [hs, Option.isSome_some]); simp only [h1]
            at this; cases this
    have hsm : ¬ Quorum.superminority n.params.size n.voters.length = true := by
      intro hq; have :=
                 a10.2 hq; simp only [hs0, Option.isSome_none] at this
      cases this
    obtain ⟨d1, d2, d3, d4⟩ := donet_time_rs _ id c hc
    rw [start_time_rs _ c _ h1 ht0]
    simp only [h1, hs0, Option.isNone_none, Option.isSome_none,
      Option.isSome_some, Option.isNone_some, ↓reduceIte, Bool.false_eq_true,
        false_implies, true_and,
      le_refl, lt_irrefl, implies_true, hsm]
    exact ⟨a1, a2, a3, a4, a7, d1, d2, d3, d4, hv⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h1
    simp only [hx, Option.isNone_some, Option.isSome_some, ↓reduceIte,
      Bool.false_eq_true, false_and, false_implies, true_and,
        implies_true] at a5 a6 a9 a12 a14 a15 a16 a17 a18 ⊢
    exact ⟨a1, a2, a3, a4, a7, fun h => hsig (a8 h), a10, a11, a13, a14,
      a15, a16, a19, a20, hv⟩

private theorem cert_append_rs (n : VNodeRS)
    (r : NodeID × HSViewChangeVoteImplementation.Record) :
    (if Quorum.supermajority n.params.size (n.voters.length + 1) = true ∧
        n.cert = none then
        some { voters := n.voters ++ [r] } else n.cert).isNone = true →
      ¬ Quorum.supermajority n.params.size (n.voters ++ [r]).length = true := by
  intro hc
  rw [List.length_append, List.length_singleton]
  split_ifs at hc with hq
  · cases hc
  · simp only [not_and] at hq
    exact fun hgt => hq hgt (Option.isNone_iff_eq_none.mp hc)

private theorem nodeInvar_msg_vote_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st st' : HSViewChangeNetwork.State) (id c : Nat) (n n' : VNodeRS)
    (vp : ViewProof × ViewValue × Option ValueCertificate)
    (r : NodeID × HSViewChangeVoteImplementation.Record)
    (votes' : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue))
    (h : NodeInvar crypto codec st id n)
    (hP : interpretParams st'.nodes = interpretParams st.nodes)
    (hl : st'.nodes.length = st.nodes.length)
    (hdon : st'.sched.donet = st.sched.donet)
    (hsig : st.sched.signed ⊆ st'.sched.signed)
    (hc : c = if id ∈ st.sched.donet then st.sched.donet.get! id else 0)
    (hv : NodeVotersCollectionInvar crypto codec st' n'.votes n'.voters)
    (hn : ¬ (Quorum.superminority n.params.size (n.voters.length + 1) ∧
        n.send = none))
    (hn' : n' = { n with
                 vproof := if n.vproof.isSome then n.vproof else some vp,
                 time := if n.vproof.isNone ∧ c > n.time then c else n.time,
                 start := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.start,
                 sent := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.sent,
                 votes := votes',
                 voters := n.voters ++ [r],
                 cert :=
                     if Quorum.supermajority n.params.size
                     (n.voters.length + 1) ∧ n.cert = none then
                   some { voters := n.voters ++ [r] }
                   else n.cert }) :
    NodeInvar crypto codec st' id n' := by
  subst hn'
  simp only [NodeInvar, hP, hl, hdon] at h hv ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, -⟩ := h
  have h7 := cert_append_rs n r
  by_cases h1 : n.vproof = none
  · have ht0 : n.time = 0 := a17 (by simp only [h1, Option.isNone_none])
    have hs0 : n.send = none := by
      cases hs : n.send
      · rfl
      · have := a9 (by simp only [hs, Option.isSome_some]); simp only [h1]
            at this; cases this
    have hsm : ¬ Quorum.superminority n.params.size (n.voters ++ [r]).length =
        true := by
      rw [List.length_append, List.length_singleton]; exact fun hq =>
          hn ⟨hq, hs0⟩
    obtain ⟨d1, d2, d3, d4⟩ := donet_time_rs _ id c hc
    rw [start_time_rs _ c _ h1 ht0]
    simp only [h1, hs0, Option.isNone_none, Option.isSome_none,
      Option.isSome_some, Option.isNone_some, ↓reduceIte, Bool.false_eq_true,
        false_implies, true_and,
      le_refl, lt_irrefl, implies_true, hsm]
    exact ⟨a1, a2, a3, a4, h7, d1, d2, d3, d4, hv⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h1
    simp only [hx, Option.isNone_some, Option.isSome_some, ↓reduceIte,
      Bool.false_eq_true, false_and, false_implies, true_and,
        implies_true] at a5 a6 a9 a12 a14 a15 a16 a17 a18 ⊢
    refine ⟨a1, a2, a3, a4, h7, fun h => hsig (a8 h), ?_, a11, a13, a14,
      a15, a16, a19, a20, hv⟩
    rw [List.length_append, List.length_singleton]
    simp only [Quorum.superminority, decide_eq_true_eq] at hn a10 ⊢
    constructor
    · intro hs; rcases a10.1 hs with h | h
      · exact Or.inl h
      · right; omega
    · intro h
      by_contra hns; apply hn; refine ⟨h, ?_⟩; simpa using hns

private theorem nodeInvar_msg_vote_send_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st st' : HSViewChangeNetwork.State) (id c : Nat) (n n' : VNodeRS)
    (vp : ViewProof × ViewValue × Option ValueCertificate)
    (r : NodeID × HSViewChangeVoteImplementation.Record)
    (votes' : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue)) (s : Option
        (ValueCertificate × ViewValue)) (h : NodeInvar crypto codec st id n)
    (hP : interpretParams st'.nodes = interpretParams st.nodes)
    (hl : st'.nodes.length = st.nodes.length)
    (hdon : st'.sched.donet = st.sched.donet)
    (hc : c = if id ∈ st.sched.donet then st.sched.donet.get! id else 0)
    (hv : NodeVotersCollectionInvar crypto codec st' n'.votes n'.voters)
    (hn : Quorum.superminority n.params.size (n.voters.length + 1) ∧ n.send =
        none)
    (hs' : ({ src := id, msg := codec.enc (rawVote s) } : EnumeratedNetwork.Envelope) ∈
        st'.sched.signed)
    (hn' : n' = { n with
                 vproof := if n.vproof.isSome then n.vproof else some vp,
                 time := if n.vproof.isNone ∧ c > n.time then c else n.time,
                 start := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.start,
                 sent := if n.vproof.isNone then
                   (if n.vproof.isNone ∧ c > n.time then c else n.time) else
                     n.sent,
                 votes := votes',
                 voters := n.voters ++ [r],
                 cert :=
                     if Quorum.supermajority n.params.size
                     (n.voters.length + 1) ∧ n.cert = none then
                   some { voters := n.voters ++ [r] }
                   else n.cert,
                 send := some s }) :
    NodeInvar crypto codec st' id n' := by
  subst hn'
  simp only [NodeInvar, hP, hl, hdon] at h hv ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, -, a11, a12, a13, a14, a15,
    a16, a17, a18, -, a20, -⟩ := h
  have h7 := cert_append_rs n r
  have hsm : Quorum.superminority n.params.size (n.voters ++ [r]).length =
      true := by rw [List.length_append, List.length_singleton]; exact hn.1
  by_cases h1 : n.vproof = none
  · have ht0 : n.time = 0 := a17 (by simp only [h1, Option.isNone_none])
    obtain ⟨d1, d2, d3, d4⟩ := donet_time_rs _ id c hc
    rw [start_time_rs _ c _ h1 ht0]
    simp only [h1, Option.isNone_none, Option.isSome_none, Option.isSome_some,
      Option.isNone_some, Option.get!_some, ↓reduceIte,
        Bool.false_eq_true, false_implies,
      true_and, le_refl, lt_irrefl, implies_true, hsm, or_true]
    exact ⟨a1, a2, a3, a4, h7, fun _ => hs', d1, d2, d3, d4, hv⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h1
    simp only [hx, Option.isNone_some, Option.isSome_some,
      Option.get!_some, ↓reduceIte,
      Bool.false_eq_true, false_and, false_implies, true_and,
        implies_true, hsm, or_true]
      at a5 a6 a12 a14 a15 a16 a17 a18 ⊢
    exact ⟨a1, a2, a3, a4, h7, fun _ => hs', a11, a13, a14, a15,
        a16, a20, hv⟩

private theorem nodeInvar_step_msg_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (created src : Nat) (msg : Runtime.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce)) (n n' : VNodeRS) (buf : Buffer)
    (h : NodeInvar crypto codec st id n) (hd : id < st.nodes.length)
    (hstep : HStepRS crypto addr codec (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0) ctx n
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ id ctx (.message created src msg presigs))) n' buf)
    (hp : interpretParams (st.nodes.set id (some n')) =
        interpretParams st.nodes) (hv : NodeVotersCollectionInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
          (.local_ id ctx (.message created src msg presigs))) buf id,
        nodes := st.nodes.set id (some n') } n'.votes n'.voters) :
    NodeInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
          (.local_ id ctx (.message created src msg presigs))) buf id,
        nodes := st.nodes.set id (some n') } id n' := by
  have a3 : n.params.size = st.nodes.length := h.2.2.1
  have hsig := h_step_send_rs (addr := addr) hstep id (by rw [a3]; exact hd)
  simp only [EnumeratedNetwork.transitionEvent] at hstep
  generalize hst : ({
      sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
        (.local_ id ctx (.message created src msg presigs))) buf id,
      nodes := st.nodes.set id (some n') } :
          HSViewChangeNetwork.State) = st' at hv ⊢
  have hP : interpretParams st'.nodes =
      interpretParams st.nodes := by rw [← hst]; exact hp
  have hl : st'.nodes.length =
      st.nodes.length := by rw [← hst]; exact List.length_set ..
  have hdon : st'.sched.donet = st.sched.donet := by
    rw [← hst, (schedTransmit_signed_rs _ _ _ _).2]; simp [EnumeratedNetwork.schedHandle]
  have hsg : st'.sched.signed =
      st.sched.signed ∪ EnumeratedNetwork.sealMessages buf id := by
    rw [← hst, (schedTransmit_signed_rs _ _ _ _).1, schedHandle_signed_rs]
  clear hst hp
  cases hstep with
  | same =>
    exact nodeInvar_frame_rs crypto codec st st' id n h hP hl
      (hsg ▸ Finset.subset_union_left) (by rw [hdon]) (by rw [hdon]) hv
  | enter =>
    exact nodeInvar_msg_enter_rs crypto codec st st' id _ n _ _ h hP hl hdon
      (hsg ▸ Finset.subset_union_left) rfl hv rfl
  | vote _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn =>
    exact nodeInvar_msg_vote_rs crypto codec st st' id _ n _ _ _ _ h hP hl hdon
      (hsg ▸ Finset.subset_union_left) rfl hv hn rfl
  | votesend _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn =>
    have hs :=
        hsig.resolve_left (by simp only [hn.2]; exact Option.some_ne_none _)
    exact nodeInvar_msg_vote_send_rs crypto codec st st' id _ n _ _ _ _ _ h hP
      hl hdon rfl hv hn (hsg ▸ Finset.mem_union_right _ hs.2) rfl
  | entry _ _ proof _ h1 _ =>
    exact nodeInvar_msg_enter_rs crypto codec st st' id _ n _ (proof, vSealRS ctx)
      h hP hl hdon (hsg ▸ Finset.subset_union_left) rfl hv (by simp [h1])

private theorem nodeInvar_step_to_rs {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (t : Time) (n n' : VNodeRS) (buf : Buffer)
    (h : NodeInvar crypto codec st id n) (hd : id < st.nodes.length)
    (ht : t ≤ st.sched.time)
    (hstep : HStepRS crypto addr codec (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0) ctx n
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ id ctx (.timeout t : EnumeratedNetwork.LocalTransition Nonce))) n' buf)
    (hp : interpretParams (st.nodes.set id (some n')) =
        interpretParams st.nodes) (hv : NodeVotersCollectionInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
          (.local_ id ctx (.timeout t : EnumeratedNetwork.LocalTransition Nonce))) buf id,
        nodes := st.nodes.set id (some n') } n'.votes n'.voters) :
    NodeInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
          (.local_ id ctx (.timeout t : EnumeratedNetwork.LocalTransition Nonce))) buf id,
        nodes := st.nodes.set id (some n') } id n' := by
  obtain ⟨hpar, hsend, hvp⟩ := h_step_keep_rs hstep
  have hsig := h_step_send_rs (addr := addr) hstep id
  simp only [NodeInvar, (schedTransmit_signed_rs _ _ _ _).1,
    (schedTransmit_signed_rs _ _ _ _).2,
    schedHandle_signed_rs, List.length_set, hp, hpar] at h hv ⊢
  clear hp hpar hsend hvp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, -⟩ := h
  have hsig := hsig (by rw [a3]; exact hd)
  simp only [EnumeratedNetwork.transitionEvent] at hstep
  have hD : id ∈ (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ id ctx
      (.timeout t : EnumeratedNetwork.LocalTransition Nonce))).donet ∧
      (n.vproof.isSome →
          (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ id ctx
      (.timeout t : EnumeratedNetwork.LocalTransition Nonce))).donet.get! id =
        (if t > n.time then t else n.time)) := by
    simp only [EnumeratedNetwork.schedHandle, ht, ↓reduceIte]
    by_cases hm : id ∈ st.sched.donet
    · have e := a14
      by_cases hgt : t > st.sched.donet.get! id
      · simp only [hm, not_true_eq_false, hgt, or_true, ↓reduceIte,
          Dafny.Map.mem_insert, true_and]
        intro hv; rw [e ⟨hv, hm⟩]; simp only [hgt, ↓reduceIte]; simp
            [Dafny.Map.get!]
      · simp only [hm, not_true_eq_false, hgt, or_false, ↓reduceIte, true_and]
        intro hv; rw [e ⟨hv, hm⟩]; simp only [hgt, ↓reduceIte]
    · have e : n.time = 0 := a13 hm
      simp only [hm, not_false_eq_true, true_or, ↓reduceIte,
          Dafny.Map.mem_insert, true_and]
      intro _; simp only [e, Dafny.Map.get!, Dafny.Map.get?_insert,
          Option.get!_some]
      split_ifs <;> (unfold Time at *; omega)
  obtain ⟨hD1, hD2⟩ := hD
  cases hstep with
  | same _ hne => exact absurd rfl (hne t)
  | tidle _ h1 =>
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun h => Finset.mem_union_left _
      (a8 h), a9, a10,
      a11, a12, ?_, ?_, ?_, ?_, a17, a18, a19, a20, hv⟩ <;> simp [h1, hD1]
  | tsend _ h1 h2 h3 =>
    have hT := hD2 h1
    have hge := durRS_ge n (ctx.failures ())
    have hvn : n.vproof.isNone = false := by
      cases hx :
        n.vproof <;> simp only [hx, Option.isSome_none, Option.isNone_some,
        Bool.false_eq_true] at h1 ⊢
    have hs' := hsig.resolve_left (by simp [h2])
    refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hv⟩
    all_goals
      (simp only [hD1, hT, h1, hvn, true_and, not_true_eq_false,
        IsEmpty.forall_iff,
      Option.isSome_some, Option.isNone_some, Bool.false_eq_true,
                imp_self, implies_true])
    all_goals first
      | exact a7
      | (intro _; exact Finset.mem_union_right _ (by simpa using hs'.2))
      | exact ⟨fun _ => by
          left; split_ifs at hT h3 ⊢ <;> (unfold Time at *; omega), trivial⟩
      | exact fun h => Or.inr h
      | exact le_refl _
      | (split_ifs <;> (unfold Time at *; omega))
  | tresend _ h1 h2 h3 =>
    have hT := hD2 h1
    have hvn : n.vproof.isNone = false := by
      cases hx :
        n.vproof <;> simp only [hx, Option.isSome_none, Option.isNone_some,
        Bool.false_eq_true] at h1 ⊢
    refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hv⟩
    all_goals
      (simp only [hD1, hT, h1, hvn, true_and, not_true_eq_false,
        IsEmpty.forall_iff,
      imp_self, implies_true])
    all_goals first
      | exact fun h => Finset.mem_union_left _ (a8 h)
      | (intro hn; rw [Option.isNone_iff_eq_none] at hn; simp [hn] at h2)
      | (refine ⟨fun _ => ?_, fun _ => h2⟩; rcases a10.1 h2 with h | h
         · left; split_ifs <;> (unfold Time at *; omega)
         · exact Or.inr h)
      | exact a7
      | (intro hn; simp only [Bool.false_eq_true] at hn)
      | exact le_refl _
      | exact Nat.le_add_right _ _
      | exact fun h => Or.inr h
      | (split_ifs <;> (unfold Time at *; omega))
  | tquiet _ h1 h2 h3 =>
    have hT := hD2 h1
    have hvn : n.vproof.isNone = false := by
      cases hx :
        n.vproof <;> simp only [hx, Option.isSome_none, Option.isNone_some,
        Bool.false_eq_true] at h1 ⊢
    refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hv⟩
    all_goals
      (simp only [hD1, hT, h1, hvn, true_and, not_true_eq_false,
        IsEmpty.forall_iff,
      imp_self, implies_true])
    all_goals first
      | exact fun h => Finset.mem_union_left _ (a8 h)
      | exact a19
      | (constructor
         · intro hs; rcases a10.1 hs with h | h
           · left; split_ifs <;> (unfold Time at *; omega)
           · exact Or.inr h
         · exact a10.2)
      | (split_ifs <;> (unfold Time at *; omega))
      | exact a7
      | (intro hn; simp only [Bool.false_eq_true] at hn)

private theorem nodeInvar_step_rs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n n' : VNodeRS) (buf : Buffer)
    (h : NodeInvar crypto codec st id n) (hd : id < st.nodes.length)
    (ht : match l with | .timeout time => time ≤ st.sched.time | _ => True)
    (hstep : HStepRS crypto addr codec (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0) ctx n
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) n' buf)
    (hp : interpretParams (st.nodes.set id (some n')) =
        interpretParams st.nodes)
    (hv : NodeVotersCollectionInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ id ctx l)) buf id,
        nodes := st.nodes.set id (some n') } n'.votes n'.voters) :
    NodeInvar crypto codec
      { sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ id ctx l)) buf id,
        nodes := st.nodes.set id (some n') } id n' := by
  rcases l with _ | t | ⟨created, src, msg, presigs⟩
  · exact nodeInvar_step_int_rs crypto (addr := addr) codec st id ctx n n' buf h hd hstep hp hv
  · exact nodeInvar_step_to_rs crypto (addr := addr) codec st id ctx t n n' buf h
        hd ht hstep hp hv
  · exact nodeInvar_step_msg_rs crypto (addr := addr) codec st id ctx created src msg presigs n
      n' buf h hd hstep hp hv

private theorem nodeInvar_voters_rs {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : Nat) (n : VNodeRS)
    (h : NodeInvar crypto codec st id n) :
    NodeVotersCollectionInvar crypto codec st n.votes n.voters := by
  simp only [NodeInvar] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

private theorem schedHandle_donet_ne_rs {Nonce : Type}
    (sched : EnumeratedNetwork.Schedule) (dest i : Nat)
    (ctx : HSViewChangeVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hne : i ≠ dest) :
    (i ∈ (EnumeratedNetwork.schedHandle sched (.local_ dest ctx l)).donet ↔
      i ∈ sched.donet) ∧
      (EnumeratedNetwork.schedHandle sched (.local_ dest ctx l)).donet.get! i =
        sched.donet.get! i := by
  rcases l with _ | t | _
  · simp [EnumeratedNetwork.schedHandle]
  · simp only [EnumeratedNetwork.schedHandle]
    split_ifs <;>
        simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne, hne]
  · simp [EnumeratedNetwork.schedHandle]

private theorem seal_mem_rs (buf : Buffer) (src : Nat)
    (env : EnumeratedNetwork.Envelope) (h : env ∈ EnumeratedNetwork.sealMessages buf src) :
    env.src = src ∧ ∃ x ∈ buf, env.msg ∈ x.sigs := by
  simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn] at h
  obtain ⟨x, hx, i, hi, rfl⟩ := h
  refine ⟨rfl, x, hx, ?_⟩
  simp only
  rw [getElem!_pos _ i hi]
  exact List.getElem_mem hi

theorem reachable_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    Invar crypto codec cparams (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr) := by
  obtain ⟨hN, hS, hP, hM⟩ := h2
  have hl := step_length_rs (addr := addr) crypto codec st tr
  have hss := step_signed_rs (addr := addr) crypto codec st tr
  refine ⟨?_, ?_, fun evt => reachable_pendingMessageInvar crypto (addr := addr) codec st tr
      evt h1 hN (hP evt) hD, ?_⟩
  ·
    rintro id ⟨hid', hs'⟩
    have hid : id < st.nodes.length := by omega
    have hs : st.nodes[id]!.isSome := by
      rw [← step_is_some_rs crypto (addr := addr) codec st tr id]; exact hs'
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hNI : NodeInvar crypto codec st id n := by
      have := hN id ⟨hid, hs⟩; rwa [hn, Option.get!_some] at this
    have hvv :=
      reachable_nodeVotersCollectionInvar crypto (addr := addr) codec cparams st tr id hid hs
      (by rw [hn]; exact hNI)
      (by rw [hn]; exact nodeInvar_voters_rs crypto codec st id n hNI) hD
    have hpar := step_params_rs crypto (addr := addr) codec st tr hD
    rcases step_rs crypto (addr := addr) codec st tr with ⟨he, hsg, hdn⟩ | ⟨dest, ctx, l, n0, n', buf, htr, hd, hn0,
        ht, hstep, he⟩
    · have hn' : (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[id]! = some n := by rw [he, hn]
      simp only [hn', Option.get!_some] at hvv ⊢
      exact nodeInvar_frame_rs crypto codec st _ id n hNI hpar hl hss
        (hdn id hid hs).1 (hdn id hid hs).2 hvv
    · by_cases hdi : dest = id
      · subst hdi
        rw [hn] at hn0; cases hn0
        have hn' : (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).nodes[dest]! = some n' := by
          rw [he]; simp
              only [List.getElem!_set_option, hd, and_self, ↓reduceIte]
        simp only [hn', Option.get!_some] at hvv ⊢
        rw [he] at hvv hpar ⊢
        exact nodeInvar_step_rs crypto (addr := addr) codec st dest ctx l n n' buf hNI hd
            ht (hstep hD) hpar hvv
      · have hn' : (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).nodes[id]! = some n := by
          rw [he]; simp only [List.getElem!_set_option, hdi, false_and,
              ↓reduceIte, hn]
        simp only [hn', Option.get!_some] at hvv ⊢
        have hdn := schedHandle_donet_ne_rs st.sched dest id ctx l (Ne.symm hdi)
        refine nodeInvar_frame_rs crypto codec st _ id n hNI hpar
            hl hss ?_ ?_ hvv
        · rw [he]; simp only [(schedTransmit_signed_rs _ _ _ _).2]; exact hdn.1
        · rw [he]; simp only [(schedTransmit_signed_rs _ _ _ _).2]; exact hdn.2
  ·
    rintro env ⟨hin, hsrc, hs'⟩
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hs'
    obtain ⟨m, hm, -, hsend, -⟩ := node_step_rs crypto (addr := addr) codec st tr hD _ m' hm'
    rw [hm', Option.get!_some]
    by_cases hold : env ∈ st.sched.signed
    · have := hS env ⟨hold, hl ▸ hsrc, by simp [hm]⟩
      rw [hm, Option.get!_some] at this
      rw [hsend this.1]
      exact this
    · rcases step_rs crypto (addr := addr) codec st tr with ⟨-, he, -⟩ | ⟨dest, ctx, l, n0, n', buf, -, hd, hn0, -,
          hstep, he⟩
      · rw [he] at hin; exact absurd hin hold
      · rw [he] at hin hm'
        simp only [(schedTransmit_signed_rs _ _ _ _).1, schedHandle_signed_rs,
                   Finset.mem_union] at hin
        rcases hin with hin | hin
        · exact absurd hin hold
        · obtain ⟨hsrc', x, hx, hmem⟩ := seal_mem_rs _ _ _ hin
          obtain ⟨-, -, hb⟩ := h_step_buf_rs (addr := addr) (hstep hD) x hx
          simp only [List.getElem!_set_option, hsrc', hd, and_self, ↓reduceIte,
              Option.some.injEq] at hm'
          subst hm'
          rcases hb with ⟨b1, -, b5⟩ | ⟨-, b5⟩
          · rw [b5, List.mem_singleton] at hmem
            exact ⟨b1, hmem⟩
          · rw [b5] at hmem; simp at hmem
  · show Quorum.supermajority _ _ = true
    rw [hl, step_seqHonest_rs]
    exact hM

end HSViewChangeRemoveNetwork
