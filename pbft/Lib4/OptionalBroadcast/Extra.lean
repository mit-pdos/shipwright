import Lib4.OptionalBroadcast.Invar

open Runtime (Time Event)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical
open AbstractProtocol2OptionalBroadcast
  (nodes1_getElem! nodes1_length nodes2_getElem! nodes2_length
      nodes1_set nodes2_set)

namespace OptionalBroadcastRestriction

theorem si_nodes_length {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by
  simp [ProofBuilder.semiInterpretNodes]

theorem si_nodes_isSome {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st : State P1 P2) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome =
      st.nodes[i]!.isSome := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by rw [si_nodes_length]; exact h), getElem!_pos _ i h]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    split <;> simp_all
  · rw [getElem!_neg _ i (by rw [si_nodes_length]; exact h), getElem!_neg _ i h]
    rfl

theorem resp_facts {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st : State P1 P2) (h1 : Invar pcall0 crypto codec st)
    (resp : Option ViewValue) (hr : resp.isSome = true)
    (hm : MatchingResponse st.nodes resp) :
    (InterpretCommitting st → resp.get!.isSome = true) ∧
    (resp.get!.isSome = true → st.extra.second.params.client < st.nodes.length ∧
        st.nodes[st.extra.second.params.client]!.isSome = true →
      st.extra.second.send.isSome = true ∧
        resp.get! = some st.extra.second.send.get!) := by
  obtain ⟨sid, hsl, hss, hse⟩ := hm
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14,
      i15⟩ := h1
  obtain ⟨-, -, -, -, -, o6, o7, o8, -⟩ := i15 sid ⟨hsl, hss⟩
  rw [hse] at o6 o7
  obtain ⟨o7a, o7b⟩ := o7 hr
  obtain ⟨o8a, o8b⟩ := o8 o7a
  have hrg :
      resp.get! = (committableViewValue st.extra).get! := by rw [← o7b, o8b]
  have hcvv : committableViewValue st.extra =
      if st.extra.first.committable.get! = true ∧ st.extra.first.send.isSome =
        true then some (some st.extra.first.send.get!.1) else some none := by
    simp [committableViewValue, o8a]
  rw [hcvv] at hrg
  refine ⟨fun hc => ?_, fun hs hck => ?_⟩
  · obtain ⟨hc0, hc1⟩ := hc
    have hvc : st.extra.first.committing = true := by
      simp only [InterpretCommitting0] at hc0
      split_ifs at hc0 with g1 g2 g3 g4
      all_goals first
        | exact hc0
        | exact hc0.2.2
        | exact hc0.2.2.1
        | (rw [Option.isNone_iff_eq_none.mp hc0.2.2.2.2.1] at o8a; simp at o8a)
        | (rw [Option.isNone_iff_eq_none.mp hc0.2.2.2.2.2.1] at o8a; simp at o8a)
    have hg := hc1 ⟨hvc, o8a⟩
    have hvs := i5 ⟨o8a, hg⟩
    rw [hrg]; simp [hg, hvs]
  · rw [hrg] at hs ⊢
    split_ifs at hs ⊢ with g
    · obtain ⟨a, b⟩ := i11 ⟨g.2, hck⟩
      exact ⟨a, by rw [b]; simp⟩
    · simp at hs

theorem terminateOk_iff {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st : State P1 P2) (h1 : Invar pcall0 crypto codec st) (dest : Nat)
    (hdv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (evt : Event) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let asp :=
      AbstractOptionalBroadcast.proxy (interpretPrivateCall pcall0 codec) crypto
      ast
    (AbstractOptionalBroadcast.TerminateOk codec
      (interpretPrivateCall pcall0 codec) asp dest evt ↔
      AbstractClient.TerminateOk
        (AbstractProtocol2OptionalBroadcast.codec2 codec)
        (applyCodec pcall0 codec).second
          (proxy2 (applyCodec pcall0 codec) crypto st) dest evt) := by
  intro ast asp
  cases evt with
  | message msg sigs =>
    simp only [AbstractOptionalBroadcast.TerminateOk,
        AbstractClient.TerminateOk]
    have hasp : asp.extra = interpretExtra codec st := rfl
    have hrecv :
        (interpretPrivateCall pcall0 codec).recv asp.extra.priv dest msg sigs =
        interpretReceive codec (applyCodec pcall0 codec) (interpretPrivate st)
          dest msg sigs := rfl
    rw [hrecv]
    have hcl : asp.extra.params.client = st.extra.second.params.client := rfl
    have hp2 : (proxy2 (applyCodec pcall0 codec) crypto st).extra =
        st.extra.second := rfl
    have hrv : (proxy2 (applyCodec pcall0 codec) crypto st).xz.respvals =
        nodeResponseValues st.nodes := rfl
    rw [hcl, hp2]
    simp only [AbstractClient.MatchingResponse, hrv, nodeResponseValues_spec]
    set resp :=
        (applyCodec pcall0 codec).second.response st.extra.second.priv dest msg
        sigs with hresp
    have hmr : resp.isSome = true → (MatchingResponse st.nodes resp ↔
        ∃ sid, sid < st.nodes.length ∧
          (nodeResponseValues st.nodes)[sid]! = resp) := by
      intro hrs
      constructor
      · rintro ⟨sid, hl, hs, he⟩
        refine ⟨sid, hl, ?_⟩
        rw [nodeResponseValues_getElem!]
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
        rw [hm] at he ⊢; exact he
      · rintro ⟨sid, hl, he⟩
        rw [nodeResponseValues_getElem!] at he
        cases e : st.nodes[sid]! with
        | none => rw [e] at he; rw [← he] at hrs; simp at hrs
        | some m =>
           rw [e] at he; exact ⟨sid, hl, by rw [e]; rfl, by rw [e]; exact he⟩
    have hIR :
        interpretReceive codec (applyCodec pcall0 codec) (interpretPrivate st)
        dest msg sigs =
        if ((AbstractProtocol2OptionalBroadcast.codec2 codec).dec msg).isSome =
          true then
          (if MatchingResponse st.nodes resp then resp else none) else
            none := rfl
    rw [hIR]
    have hdec :
        ((AbstractProtocol2OptionalBroadcast.codec2 codec).dec msg).isSome =
        true → (codec.dec msg).isSome = true := by
      rw [codec2_dec]; cases codec.dec msg <;> simp
    constructor
    · rintro ⟨-, hid, hs, -, -⟩
      split_ifs at hs with g1 g2
      · exact ⟨g1, hid, hs, (hmr hs).mp g2⟩
      · simp at hs
      · simp at hs
    · rintro ⟨g1, hid, hrs, hm⟩
      have g2 := (hmr hrs).mpr hm
      simp only [g1, g2, ↓reduceIte]
      obtain ⟨r1, r2⟩ := resp_facts pcall0 crypto codec st h1 resp hrs g2
      refine ⟨hdec g1, hid, hrs,
        fun hc => r1 (by simpa [hasp, interpretExtra] using hc.1), fun hg => ?_⟩
      have := r2 hg (by rw [← hid]; exact hdv)
      simpa [hasp, interpretExtra] using this
  | _ =>
     simp [AbstractOptionalBroadcast.TerminateOk, AbstractClient.TerminateOk]

theorem rrp_node {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node))
    (i : Nat) (hi : i < nodes.length) (hs : nodes[i]!.isSome = true) :
    (remainingResponsePartition extra nodes)[i]! = true ↔
      nodes[i]!.get!.second.sendresp = none := by
  rw [remainingResponsePartition_getElem!]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
  rw [hm]
  simp [hi]

theorem response_partition_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : Invar args.pcall0 args.crypto args.codec (next args)) :
    let st := args.st
    let st' := next args
    let nvpart := remainingResponsePartition st.extra st.nodes
    let id := SeqUtil.find nvpart
    let nvpart' := remainingResponsePartition st'.extra st'.nodes
    let id' := SeqUtil.find nvpart'

    (ClockSync st.time st.delay st.nodes ↔ NodesTickOk st.nodes st.time
        (st.delay + 1)) ∧
    (id ≠ nvpart.length → nvpart[id]! = true ∧
      (AbstractClient.seqHonest st.nodes)[id]! = true ∧
      (SpecLibrary.seqMatch (nodeResponseValues st.nodes) none)[id]! = true ∧
      st.nodes[id]!.isSome = true ∧
      (nodeResponseValues st.nodes)[id]! = none ∧
      st.nodes[id]!.get!.second.sendresp.isNone = true ∧
      NodeInvarAt args.pcall0 args.codec st id) ∧
    (id ≠ nvpart.length ∧ id' = nvpart'.length → id ≠ id' ∧
      ¬ nvpart'[id]! = true ∧
      (AbstractClient.seqHonest st'.nodes)[id]! = true ∧
      ¬ (SpecLibrary.seqMatch (nodeResponseValues st'.nodes) none)[id]! = true ∧
      (nodeResponseValues st'.nodes)[id]! ≠ none ∧
      st'.nodes[id]!.isSome = true ∧
      st'.nodes[id]!.get!.second.sendresp.isSome = true ∧
      NodeInvarAt args.pcall0 args.codec st' id) := by
  intro st st' nvpart id nvpart' id'
  have hlen : nvpart.length = st.nodes.length :=
      remainingResponsePartition_length _ _
  have hlen' : nvpart'.length = st.nodes.length := by
    simp only [nvpart', remainingResponsePartition_length, st',
        next_nodes_length]; rfl
  have hfs := SeqUtil.find_spec nvpart
  have hpre : id ≠ nvpart.length → id < st.nodes.length ∧ nvpart[id]! = true ∧
      ∃ m, st.nodes[id]! = some m ∧ m.second.sendresp = none := by
    intro hne
    have hlt : id < nvpart.length := lt_of_le_of_ne hfs.1 hne
    have hv : nvpart[id]! =
        true := by rw [getElem!_pos nvpart id hlt]; exact hfs.2 hlt
    have := (remainingResponsePartition_getElem! st.extra st.nodes id).mp hv
    exact ⟨this.1, hv, this.2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Iff.rfl
  · intro hne
    obtain ⟨hlt, hv, m, hm, hmr⟩ := hpre hne
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, i15⟩ := h1
    refine ⟨hv, by rw [seqHonest_getElem!, hm]; rfl, ?_, by rw [hm]; rfl,
      by rw [nodeResponseValues_getElem!, hm]; exact hmr, by rw
                                                              [hm]; simp [hmr],
                                                              i15 id⟩
    rw [seqMatch_getElem!, nodeResponseValues_getElem!, hm]
    simp [hmr, nodeResponseValues_spec, hlt]
  · rintro ⟨hne, he'⟩
    obtain ⟨hlt, hv, m, hm, hmr⟩ := hpre hne
    have hne' : id ≠ id' := by rw [he', hlen']; rw [hlen] at hne; omega
    have hlt' : id < id' := by
      have := (SeqUtil.find_spec nvpart').1
      rw [he', hlen']; exact hlt
    have hnv' : ¬ nvpart'[id]! = true := by
      have := SeqUtil.find_at nvpart' id hlt'
      rw [getElem!_pos nvpart' id (by rw [hlen']; exact hlt)]
      simp [this]
    have hs' : st'.nodes[id]!.isSome = true := by
      simp only [st']; rw [next_nodes_isSome, hm]; rfl
    have hlt2 : id < st'.nodes.length := by
      simp only [st']; rw [next_nodes_length]; exact hlt
    have hsr : st'.nodes[id]!.get!.second.sendresp ≠ none := by
      intro h; exact hnv' ((rrp_node st'.extra st'.nodes id hlt2 hs').mpr h)
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hs'
    rw [hm'] at hsr
    simp only [Option.get!_some] at hsr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, i15'⟩ := h2
    refine ⟨hne', hnv', by rw [seqHonest_getElem!, hm']; rfl, ?_, ?_, by rw
                                                                          [hm'];
                                                                          rfl,
      by rw [hm']; simpa [Option.isSome_iff_ne_none] using hsr, i15' id⟩
    · rw [seqMatch_getElem!, nodeResponseValues_getElem!, hm']
      simp [hsr]
    · rw [nodeResponseValues_getElem!, hm']; simpa using hsr

theorem mv_nextExtra_commit {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce) (dest : Nat)
    (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let e' := AbstractMultiview.nextExtra pcall crypto codec st tr
    (st.stable = true ∧ st.extra.committing = true → e'.committing = true) ∧
    (st.stable = true ∧ st.extra.pstable = true ∧
      AbstractMultiview.NextProtocolStable st tr ∧
      (st.extra.send.isNone = true ∧ e'.send.isSome = true ∧
          e'.send.get!.2.isSome = true) ∧
      AbstractMultiview.DelayOk st.delay (ProtocolDefinitions.duration
        st.extra.params.duration0 st.size 0) ∧
      st.xz.sync = true ∧ st.xz.csync = true ∧ st.xz.active = true →
        e'.committing = true) ∧
    (st.stable = true → st.extra.pstable = true → (st.xz.active = true ∨
        (¬ (st.xz.committed = true ∧ st.extra.committed0 = true) ∧
        st.extra.committing = true)) → e'.pstable = true) ∧
    (st.extra.committable = none → e'.committable.isSome = true →
      st.xz.started = true ∧ ¬ (e'.send.isNone = true ∧ st.xz.active = true) ∧
      (st.stable = true → e'.committing = true → e'.send.isSome = true →
        e'.committable.get! = true)) := by
  intro e'
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  refine ⟨fun h => ?_, fun h => ?_, fun hs hp ha => ?_, fun hn hs => ?_⟩
  · simp [e', AbstractMultiview.nextExtra, h.1, h.2]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have : e'.send = if (st.node.vproof.isNone = true →
        (AbstractMultiview.nextNodeViewProof pcall crypto codec st
            ⟨.local_ dest ctx l, abs⟩).isSome = true) then
        AbstractMultiview.nextSend st ⟨.local_ dest ctx l, abs⟩ else
          st.extra.send := rfl
    rw [this] at h4
    simp only [e', AbstractMultiview.nextExtra, decide_eq_true_eq]
    left
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · simp only [e', AbstractMultiview.nextExtra, decide_eq_true_eq,
      AbstractMultiview.NextProtocolStable]
    split
    · exact Or.inl hs
    next hif =>
      apply hif.elim
      refine ⟨hp, ?_⟩
      rcases ha with ha | ⟨hn, hcm⟩
      · simp [ha]
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        right
        refine ⟨?_, hcm⟩
        cases h1 : st.xz.committed <;> cases h2 :
            st.extra.committed0 <;> simp_all
  · have hsend : e'.send = if (st.node.vproof.isNone = true →
        (AbstractMultiview.nextNodeViewProof pcall crypto codec st
            ⟨.local_ dest ctx l, abs⟩).isSome = true) then
        AbstractMultiview.nextSend st ⟨.local_ dest ctx l, abs⟩ else
          st.extra.send := rfl
    have hcm : e'.committing = decide ((st.stable = true ∧
        st.extra.pstable = true ∧
          AbstractMultiview.NextProtocolStable st ⟨.local_ dest ctx l, abs⟩ ∧
        (st.extra.send.isNone = true ∧ e'.send.isSome = true ∧
            e'.send.get!.2.isSome = true) ∧
        AbstractMultiview.DelayOk st.delay (ProtocolDefinitions.duration
          st.extra.params.duration0 st.size 0) ∧
        st.xz.sync = true ∧ st.xz.csync = true ∧ st.xz.active = true) ∨
        (st.stable = true ∧ st.extra.committing = true) ∨
        abs.committing = true) := by
      rw [hsend]; rfl
    have hct : e'.committable = (if abs.committable.isSome = true then
        (if ¬ st.xz.started = true then st.extra.committable
         else if e'.send.isNone = true ∧ st.xz.active = true then st.extra.committable
         else some
                                                                   (e'.send.isSome && (abs.committable.get! || (st.stable && e'.committing))))
        else abs.committable) := by
      simp only [e', AbstractMultiview.nextExtra, hn,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hct] at hs ⊢
    clear hct hcm hsend
    generalize e'.send = s at *
    generalize e'.committing = c at *
    split_ifs at hs ⊢ with g1 g2 g3 <;> simp_all

theorem client_nextDeadline_facts {Private Nonce : Type}
    (st : AbstractClient.StateProxy Private)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractClient.ExtraTransition Private)
    (xz' : AbstractClient.Summary) :
    let d' := AbstractClient.nextDeadline st ⟨.local_ dest ctx l, abs⟩ xz'
    (st.stable = true → st.extra.sdeadline.isSome = true → d' = none →
        xz'.sdelivered = true) ∧
    (st.extra.sdeadline.isSome = true → d'.isSome = true →
      d'.get! ≤ st.extra.sdeadline.get!) ∧
    (st.extra.sdeadline = none → d'.isSome = true → d'.get! ≤ st.time +
        st.delay + 1) ∧
    (st.stable = true → st.extra.sdeadline = none → d' = none →
      xz'.sdelivered = false →
      ¬ AbstractClient.TimeoutSendOk st ⟨.local_ dest ctx l, abs⟩) := by
  intro d'
  refine ⟨fun hs hsd hd => ?_, fun hsd hd => ?_, fun hsd hd => ?_,
      fun hs hsd hd hx ht => ?_⟩
  · by_contra hx
    simp only [d', AbstractClient.nextDeadline, hs, not_true_eq_false,
        ↓reduceIte, hx, hsd] at hd
    split_ifs at hd with h
    · rw [hd] at h; exact absurd h.1 (by simp only [Option.isSome_none,
                                          Bool.false_eq_true,
        not_false_eq_true])
    · rw [hd] at hsd; exact absurd hsd (by simp only [Option.isSome_none,
                                            Bool.false_eq_true,
        not_false_eq_true])
  · simp only [d', AbstractClient.nextDeadline, hsd, ↓reduceIte] at hd ⊢
    split_ifs at hd ⊢
    all_goals first
      | (simp only [Option.isSome_none, Bool.false_eq_true] at hd)
      | exact (‹_ ∧ AbstractClient.ValidNextDeadline _ _ ∧ _›).2.2
      | exact le_refl _
  · simp only [d', AbstractClient.nextDeadline, hsd, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hd ⊢
    generalize
        (if AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ then
        (match ctx.interrupt () with
         | .sendRequest val => some val
         | _ => st.extra.send) else st.extra.send) = S at hd ⊢
    split_ifs at hd ⊢ with h1 h2 h3 h4 h5 h6 h7
    all_goals first
      | (simp only [Option.isSome_none, Bool.false_eq_true] at hd)
      | exact (‹AbstractClient.ValidNextDeadline _ _›).2
      | exact (‹_ ∧ AbstractClient.ValidNextDeadline _ _›).2.2
      | (simp only [Option.get!_some]; unfold Time; omega)
      | (simp only [h6, Bool.false_eq_true] at hd)
  · simp only [d', AbstractClient.nextDeadline, hs, not_true_eq_false,
      ↓reduceIte, hx, hsd, Option.isSome_none, Bool.false_eq_true, ht] at hd
    split_ifs at hd with h
    rw [hd] at h; exact absurd h.1 (by simp only [Option.isSome_none,
                                        Bool.false_eq_true,
      not_false_eq_true])

theorem client_nextTimer_facts {Private Nonce : Type}
    (st : AbstractClient.StateProxy Private)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractClient.ExtraTransition Private)
    (hs : st.extra.send.isSome = true) (hc : st.extra.ctimer.isSome = true) :
    let t' := AbstractClient.nextTimer st ⟨.local_ dest ctx l, abs⟩
    t'.isSome = true ∧ st.extra.ctimer.get!.time ≤ t'.get!.time ∧
    (st.extra.recv.isNone = true → st.clientok = true →
      ¬ AbstractClient.TimeoutSendOk st ⟨.local_ dest ctx l, abs⟩ →
      t'.get!.sent = st.extra.ctimer.get!.sent) := by
  intro t'
  obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp hc
  have hrs : ¬ AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ := by
    intro h; unfold AbstractClient.RequestSendOk at h
    cases l <;> simp_all
  have hsn :
      ¬ st.extra.send.isNone = true := by cases e : st.extra.send <;> simp_all
  cases l with
  | timeout lt =>
    simp only [t', AbstractClient.nextTimer, hct, Option.isSome_some,
      ↓reduceIte, hrs, Option.get!_some, hsn, hs, true_and]
    refine ⟨?_, ?_, fun hr hk ht => ?_⟩
    · simp only [apply_ite Option.isSome, Option.isSome_some, ite_self]
    · split_ifs <;> simp <;> unfold Time at * <;> omega
    · simp only [AbstractClient.TimeoutSendOk, hct, Option.isSome_some,
        Option.get!_some, hk, hs, hr, true_and] at ht
      split_ifs with g1 g2 <;> simp_all
  | _ =>
    simp only [t', AbstractClient.nextTimer, hct, Option.isSome_some,
      ↓reduceIte, hrs, Option.get!_some]
    all_goals exact ⟨trivial, le_refl _, fun _ _ _ => trivial⟩

theorem client_nextTimer_isSome {Private Nonce : Type}
    (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce) :
    (AbstractClient.nextTimer st tr).isSome = st.extra.ctimer.isSome := by
  obtain ⟨base, abs⟩ := tr
  cases e : st.extra.ctimer with
  | none => simp [AbstractClient.nextTimer, e]
  | some ct =>
    simp only [AbstractClient.nextTimer, e, Option.isSome_some, ↓reduceIte]
    split <;> simp only [apply_ite Option.isSome, Option.isSome_some, ite_self]

theorem client_nextExtra_fields {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) :
    let e' := AbstractClient.nextExtra pcall crypto codec st tr xz'
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    e'.ctimer = AbstractClient.nextTimer st tr ∧
    e'.sdeadline = AbstractClient.nextDeadline st tr xz' ∧
    e'.send = (if AbstractClient.RequestSendOk st tr then
      (match ctx.interrupt () with
       | .sendRequest val => some val
       | _ => st.extra.send) else st.extra.send) ∧
    e'.recv = (if st.extra.recv.isNone = true ∧
        AbstractClient.TerminateOk codec pcall st dest evt then
      (match evt with
       | .message msg sigs => pcall.response st.extra.priv dest msg sigs
       | _ => st.extra.recv) else st.extra.recv) := by
  intro e' evt
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  exact ⟨rfl, rfl, rfl, rfl⟩

def anchor (n : Node) : Nat :=
  if n.first.vproof.isSome = true then n.first.start else n.first.time

theorem clientInterrupt_request (evt : Event) (q : Query)
    (ctx : OptionalBroadcastAPI.Context) (v : ProtocolDefinitions.Value) :
    (OptionalBroadcastImplementation.clientContext evt q ctx).interrupt () =
      .sendRequest v ↔
      (q.first.nowCommit (OptionalBroadcastImplementation.preprepareUnseal
        q.second.checkReceivedMessage)).isSome = false ∧
      evt = .interrupt ∧ ∃ pay, ctx.interrupt () = .send v pay := by
  simp only [OptionalBroadcastImplementation.clientContext,
    OptionalBroadcastImplementation.clientInterrupt]
  split
  · simp_all
  next hc =>
    simp only [Bool.not_eq_true] at hc
    simp only [hc, true_and]
    split
    next val ld hi =>
      simp only [ClientAPI.InterruptR.sendRequest.injEq, true_and]
      constructor
      · rintro rfl; exact ⟨ld, hi⟩
      · rintro ⟨pay', hi'⟩; rw [hi] at hi'; cases hi'; rfl
    next hne =>
      simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro he pay hi
      subst he
      exact hne _ _ rfl hi

theorem local_facts {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    let st := args.st
    let st' := OptionalBroadcastRestriction.next args
    let leaderok : Prop :=
      AbstractMultiview.leader st.extra.first.params st.nodes.length <
      st.nodes.length ∧ st.nodes[AbstractMultiview.leader st.extra.first.params
        st.nodes.length]!.isSome = true
    let clientok : Prop := st.extra.second.params.client < st.nodes.length ∧
      st.nodes[st.extra.second.params.client]!.isSome = true
    let evt := EnumeratedNetwork.transitionEvent args.crypto args.tr.base
    let st2 := proxy2 (applyCodec args.pcall0 args.codec) args.crypto st
    (st'.time = st.time ∧ st'.delay = st.delay ∧ st'.stable = st.stable) ∧
    (∀ (i : Nat) (n : Node), st.nodes[i]! = some n → ∃ n',
      st'.nodes[i]! = some n' ∧
      n.first.time ≤ n'.first.time ∧ anchor n ≤ anchor n') ∧
    (st.stable = true ∧ st.extra.first.committing = true →
        st'.extra.first.committing = true) ∧
    (st.stable = true ∧ st.extra.first.pstable = true ∧
      st'.extra.first.pstable = true ∧
      st.extra.first.send.isNone = true ∧ st'.extra.first.send.isSome = true ∧
      st'.extra.first.send.get!.2.isSome = true ∧
      AbstractMultiview.DelayOk st.delay (ProtocolDefinitions.duration
        st.extra.first.params.duration0 st.nodes.length 0) ∧
      NodesSynchronized st.time st.delay st.nodes ∧
        ClockSync st.time st.delay st.nodes ∧
      NoNodesTimedOut st.time st.extra.first st.nodes →
        st'.extra.first.committing = true) ∧
    (st.stable = true → st.extra.first.pstable = true →
      (NoNodesTimedOut st.time st.extra.first st.nodes ∨
        (¬ (AllNodesCommitted st.nodes ∧ st.extra.first.committed0 = true) ∧
          st.extra.first.committing = true)) → st'.extra.first.pstable = true) ∧
    (st.extra.first.committable = none →
      st'.extra.first.committable.isSome = true → SomeNodeStarted st.nodes ∧
      ¬ (st'.extra.first.send.isNone = true ∧ NoNodesTimedOut st.time
          st.extra.first st.nodes) ∧
      (st.stable = true → st'.extra.first.committing = true →
        st'.extra.first.send.isSome = true →
        st'.extra.first.committable.get! = true)) ∧
    (st'.extra.first.send.isSome = true → st.extra.first.send.isSome = true ∨
      st'.extra.first.send.get!.2.isSome = true ∨ ¬ leaderok) ∧
    (st'.extra.second.recv.isSome = true → st.extra.second.recv.isSome = true ∨
      MatchingResponse st.nodes st'.extra.second.recv) ∧
    (st.stable = true → st.extra.second.sdeadline.isSome = true →
      st'.extra.second.sdeadline = none → AllSendsDelivered st'.nodes) ∧
    (st.extra.second.sdeadline.isSome = true →
      st'.extra.second.sdeadline.isSome = true →
      st'.extra.second.sdeadline.get! ≤ st.extra.second.sdeadline.get!) ∧
    (st.extra.second.sdeadline = none →
      st'.extra.second.sdeadline.isSome = true →
      st'.extra.second.sdeadline.get! ≤ st.time + st.delay + 1) ∧
    st'.extra.second.ctimer.isSome = st.extra.second.ctimer.isSome ∧
    (st.extra.second.send.isSome = true → st.extra.second.ctimer.isSome = true →
      st'.extra.second.ctimer.isSome = true ∧
      st.extra.second.ctimer.get!.time ≤ st'.extra.second.ctimer.get!.time) ∧
    (st.stable = true → st.extra.second.send.isSome = true →
      st.extra.second.recv.isNone = true →
      st.extra.second.ctimer.isSome = true → st.extra.second.sdeadline = none →
      st'.extra.second.sdeadline = none → ¬ AllSendsDelivered st'.nodes →
      st'.extra.second.ctimer.get!.sent = st.extra.second.ctimer.get!.sent) ∧
    (st'.extra.second.send =
        if (l = .interrupt ∧ clientok ∧ dest = st.extra.second.params.client ∧
        st.extra.second.send = none ∧ ∃ val pay, ctx.interrupt () =
          .send val pay) then
      (match ctx.interrupt () with
       | .send val _ => some val
       | .noop => st.extra.second.send) else st.extra.second.send) ∧
    (st'.extra.second.recv.isSome =
      (st.extra.second.recv.isSome || decide (AbstractClient.TerminateOk
      (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
      (applyCodec args.pcall0 args.codec).second st2 dest evt))) ∧
    (∀ (i : Nat) (n n' : Node), st.nodes[i]! = some n →
      st'.nodes[i]! = some n' →
      n.first.vproof.isSome = true → n'.first.vproof.isSome = true) ∧
    (∀ (q : Query) (n : Node), args.qy = some q → st.nodes[dest]! = some n →
      n.first.ccert = none →
      AbstractMultiview.CommitReceiveTransitionOk
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
          (applyCodec args.pcall0 args.codec).first
        (proxy1 (OptionalBroadcastImplementation.preprepareUnseal
          q.second.checkReceivedMessage)
          (applyCodec args.pcall0 args.codec) args.crypto st n) dest evt
        (OptionalBroadcastImplementation.preprepareUnseal
            q.second.checkReceivedMessage) →
      st'.nodes[dest]!.get!.first.ccert.isSome = true) ∧
    (∀ n : Node, st.nodes[dest]! = some n → AbstractClient.RequestReceiveOk
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (applyCodec args.pcall0 args.codec).second st2 dest
        (EnumeratedNetwork.transitionEvent args.crypto
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base)
            n.second →
      st'.nodes[dest]!.get!.second.recvreq.isSome = true) := by
  intro st st' leaderok clientok evt st2
  obtain ⟨q, hq, hmq, hcq⟩ := queryValidity_local args h2 dest ctx l hb hv
  have hold : NodeInvarAt args.pcall0 args.codec args.st dest := by
    simp only [Invar, InvarHelper] at h1
    exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 dest
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hpm := proxies_match args (by rw [hb]; trivial) (by rw [hb]; exact hv.1)
    (by rw [hb]; exact hv.2) (by rw [hq]; rfl) h2
  simp only [hq, hb] at hpm
  have hst' := next_local args dest ctx l hb
  simp only [nextExtra, nextNodes, hb, hq, hv, and_self, ↓reduceIte] at hst'
  obtain ⟨-, i2, -, i4, -, -, -, -, -, -, -, -, -, -, i15⟩ := h1
  have hold' := hold ⟨hv.1, by rw [hn]; rfl⟩
  simp only [hn, Option.get!_some] at hold'
  obtain ⟨-, -, -, -, -, -, -, o8, -⟩ := hold'
  clear h2 hold
  simp only [st', st]
  rw [hst']
  simp only [hn, Option.get!_some] at hst' hpm hcq ⊢
  set pcall := applyCodec args.pcall0 args.codec with hpcall
  set u := OptionalBroadcastImplementation.preprepareUnseal
      q.second.checkReceivedMessage with hu
  set st1 := proxy1 u pcall args.crypto args.st n with hst1
  set tr1 :=
      transition1 args.crypto args.codec args.tr args.ctx0 (some q) with htr1
  set tr2 :=
      transition2 args.crypto args.codec args.tr args.ctx0 (some q) with htr2
  have hs1 : st1.node = n.first ∧ st1.extra = args.st.extra.first ∧
      st1.time = args.st.time ∧
      st1.size = args.st.nodes.length :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hs2 : st2.extra = args.st.extra.second ∧
      (st2.clientok = true ↔ clientok) := by
    refine ⟨rfl, ?_⟩
    simp [st2, proxy2, clientok, st]
  set vn' := AbstractMultiview.nextNodeLocal pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1 with hvn'
  set cn' := AbstractClient.nextNodeLocal pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
      n.second with hcn'
  set ve' := AbstractMultiview.nextExtra pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1 with hve'
  set nodes' :=
      args.st.nodes.set dest (some { first := vn', second := cn' }) with hnodes'
  set ce' := AbstractClient.nextExtra pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
      (summarize2 nodes') with hce'
  have hevt : evt = EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l :
      EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce) := by
        simp only [evt, hb]
  have htr1b : tr1.base = base1 args.crypto args.codec (.local_ dest ctx l)
      args.ctx0 (some q) := by simp only [htr1, transition1, hb]
  have htr2b : tr2.base = base2 args.crypto args.codec (.local_ dest ctx l)
      args.ctx0 (some q) := by simp only [htr2, transition2, hb]
  rw [hb] at hmq hcq
  rw [← hevt] at hmq hcq
  obtain ⟨l1, hl1, -⟩ :=
      base1_local args.crypto args.codec dest ctx l args.ctx0 q
  obtain ⟨l2, hl2, -, -, hl2i⟩ :=
      base2_local args.crypto args.codec dest ctx l args.ctx0 q
  rw [hl1] at htr1b
  rw [hl2] at htr2b
  have hmf := mv_nextNodeLocal_facts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  have hvpf := mv_nextNodeViewProof_facts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  have hcf := client_nextNodeLocal_facts pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2 dest _
      l2 htr2b n.second
  simp only [← hvn', hs1.1, hs1.2.2.1] at hmf hvpf
  simp only [← hcn'] at hcf
  obtain ⟨m1, m2, m3, m4, m5⟩ := hmf
  have hvpsome : n.first.vproof.isSome = true → vn'.vproof = n.first.vproof :=
      fun h => by rw [m1]; exact hvpf.1 h
  have hls := lockstep_cases args.crypto args.codec dest ctx l args.ctx0 q
  simp only [hl1, hl2, ← hevt] at hls
  have hs2t : st2.time = args.st.time := rfl
  obtain ⟨cf1, cf2, cf3, cf4⟩ :=
    client_nextExtra_fields pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
      (summarize2 nodes') dest _ l2
    htr2b
  simp only [← hce'] at cf1 cf2 cf3 cf4
  obtain ⟨mc1, mc2, mc3, mc4⟩ := mv_nextExtra_commit pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  obtain ⟨s1, -, -, -, s4⟩ := mv_nextExtra_sendfacts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  simp only [← hve'] at mc1 mc2 mc3 mc4 s1 s4
  have hxz : st1.xz = summarize1 args.st.time args.st.delay args.st.extra.first
      args.st.nodes u := rfl
  have hst1l : st1.leaderok = true ↔ leaderok := by
    simp only [hst1, proxy1, Bool.and_eq_true, leaderok, st]
    exact ⟨fun ⟨a, b⟩ => ⟨of_decide_eq_true a, b⟩, fun ⟨a, b⟩ =>
        ⟨decide_eq_true a, b⟩⟩
  have hnd : nodes'[dest]! = some ⟨vn', cn'⟩ := by
    rw [hnodes', List.getElem!_set_option]; simp [hv.1]
  have hno : ∀ i, i ≠ dest → nodes'[i]! = args.st.nodes[i]! := by
    intro i hi; rw [hnodes', List.getElem!_set_option]; simp [Ne.symm hi]
  have htr2e : tr2 = ⟨tr2.base, tr2.abs⟩ := rfl
  rw [htr2b] at htr2e
  obtain ⟨d1, d2, d3, d4⟩ :=
      client_nextDeadline_facts st2 dest _ l2 tr2.abs (summarize2 nodes')
  rw [← htr2e, ← cf2] at d1 d2 d3 d4
  have hsdl : (summarize2 nodes').sdelivered = true ↔
      AllSendsDelivered nodes' := by simp [summarize2]
  have hnc : AbstractMultiview.NowCommitOkAt
      (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
      pcall.first st1 dest evt (q.first.nowCommit u) u := by
    have hn1 :
        (AbstractProtocol2OptionalBroadcast.state1 args.st).nodes[dest]! =
        some n.first := by
      simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_getElem!, hn,
          Option.map_some]
    have := hmq _ (honestNode_iff_get!.2 ⟨by simpa
                                              [AbstractProtocol2OptionalBroadcast.state1] using hv.1,
      by rw [hn1]; rfl, rfl⟩) u
    simp only [hn1, Option.get!_some] at this
    rw [hpm.1]; exact this
  have hcommit : l = .interrupt → clientok → args.st.extra.second.send = none →
      (q.first.nowCommit u).isSome = false := by
    intro hl hck hsn
    by_cases hcc : n.first.ccert.isSome = true
    · exfalso
      obtain ⟨j, hj, hjs, hjv⟩ := i4 (o8 hcc).1
      have := ((i15 j ⟨hj, hjs⟩).2.2.2.2.1 ⟨hck, by rw [hsn]; rfl⟩).1
      cases e : args.st.nodes[j]!.get!.first.vproof with
      | none => rw [e] at hjv; simp at hjv
      | some _ => rw [e] at this; simp at this
    · have hnc' := hnc (by rw [hs1.1]; simpa using hcc)
      by_contra hcm
      have hcr :=
          hnc'.1.mp (by revert hcm; cases (q.first.nowCommit u) <;> simp)
      rw [hevt, hl] at hcr
      simp [AbstractMultiview.CommitReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent] at hcr
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m hm
    by_cases hi : i = dest
    · subst hi
      rw [hn] at hm; cases hm
      refine ⟨_, hnd, ?_, ?_⟩
      · rcases m3 with h | ⟨h, -⟩
        · rw [h]
        · exact h
      · simp only [anchor]
        by_cases hvo : n.first.vproof.isSome = true
        · rw [hvpsome hvo, m2]; simp [hvo, Option.isSome_iff_ne_none.mp hvo]
        · have hvo' : n.first.vproof.isNone = true := by simpa using hvo
          rw [m2]
          by_cases hvo2 : vn'.vproof.isSome = true
          · simp [hvo, hvo', hvo2]
          · simp only [hvo, hvo2, Bool.false_eq_true, ↓reduceIte]
            rcases m3 with h | ⟨h, -⟩
            · rw [h]
            · exact h
    · exact ⟨m, by rw [hno i hi]; exact hm, le_refl _, le_refl _⟩
  · exact mc1
  · rintro ⟨a, b, c, d, e, f, g, h, k, m⟩
    rw [s4, decide_eq_true_eq] at c
    exact mc2 ⟨a, b, c, ⟨d, e, f⟩, g, by simp [hxz, summarize1, h], by simp
                                                                        [hxz,
                                                                        summarize1, k],
      by simp [hxz, summarize1, m]⟩
  · intro a b c
    refine mc3 a b ?_
    simp only [hxz, summarize1, decide_eq_true_eq]
    exact c
  · intro a b
    obtain ⟨x, y, z⟩ := mc4 a b
    simp only [hxz, summarize1, decide_eq_true_eq] at x y
    exact ⟨x, y, z⟩
  · intro h
    rcases s1 h with h | ⟨-, val, pay, -, he⟩ | ⟨hM, -⟩
    · exact Or.inl h
    · right; left; rw [he]; rfl
    · right; right
      unfold AbstractMultiview.MaliciousSendTransitionOk at hM
      rw [htr1b] at hM
      exact fun hl => hM.2.1 (hst1l.mpr hl)
  · intro h
    obtain ⟨-, cr⟩ := client_nextExtra_sendrecv pcall.second args.crypto
      (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
        (summarize2 nodes') dest _ l2
      htr2b
    simp only [← hce', hs2.1] at cr
    rcases cr h with h' | ⟨ht, msg, sigs, he, hr⟩
    · exact Or.inl h'
    · right
      rw [hr] at h ⊢
      unfold AbstractClient.TerminateOk at ht
      rw [he] at ht
      obtain ⟨-, -, -, sid, hsl, hsid⟩ := ht
      have hsl' : sid < args.st.nodes.length := by
        simpa [st2, proxy2, summarize2, nodeResponseValues] using hsl
      have hsid' : (args.st.nodes[sid]!).bind (·.second.sendresp) =
          pcall.second.response args.st.extra.second.priv dest msg sigs := by
        rw [← nodeResponseValues_getElem!]; exact hsid
      cases e : args.st.nodes[sid]! with
      | none => rw [e] at hsid'; rw [← hsid'] at h; simp at h
      | some m =>
        rw [e] at hsid'
        exact ⟨sid, hsl', by rw [e]; rfl, by rw [e]; exact hsid'⟩
  · intro hs hsd hd
    exact hsdl.mp (d1 hs hsd hd)
  · exact d2
  · exact d3
  · rw [cf1, hs2.1.symm]
    exact client_nextTimer_isSome st2 tr2
  · intro hs hc
    obtain ⟨t1, t2, -⟩ := client_nextTimer_facts st2 dest _ l2 tr2.abs hs hc
    rw [← htr2e, ← cf1] at t1 t2
    exact ⟨t1, t2⟩
  · intro hst hs hr hc hsd hsd' hnd'
    obtain ⟨-, -, t3⟩ := client_nextTimer_facts st2 dest _ l2 tr2.abs hs hc
    rw [← htr2e, ← cf1] at t3
    exact t3 hr (hs2.2.mpr (i2 hs)) (d4 hst hsd hsd' (by
      cases e : (summarize2 nodes').sdelivered
      · rfl
      · exact absurd (hsdl.mp e) hnd'))
  · rw [cf3]
    rw [← hevt] at htr2b ⊢
    by_cases hcond :
        (l = .interrupt ∧ clientok ∧ dest = args.st.extra.second.params.client ∧
        args.st.extra.second.send = none ∧
          ∃ val pay, ctx.interrupt () = .send val pay)
    · obtain ⟨hl, hck, hdc, hsn, val, pay, hi⟩ := hcond
      have hCI := (clientInterrupt_request evt q ctx val).mpr
        ⟨hcommit hl hck hsn, by rw [hevt, hl]; rfl, pay, hi⟩
      have hrso : AbstractClient.RequestSendOk st2 tr2 := by
        simp only [AbstractClient.RequestSendOk, htr2b, hl2i hl, hCI, and_true]
        exact ⟨hs2.2.mpr hck, by rw [hs2.1]; exact hdc, by rw [hs2.1, hsn]; rfl⟩
      have hc' : (l = .interrupt ∧ clientok ∧
          dest = args.st.extra.second.params.client ∧
          args.st.extra.second.send = none ∧ ∃ val pay, ctx.interrupt () =
            .send val pay) :=
        ⟨hl, hck, hdc, hsn, val, pay, hi⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hrso), ite_eq_left_of_eq_true _ _
          (eq_true hc'), hCI, hi]
    · have hnr : ¬ AbstractClient.RequestSendOk st2 tr2 := by
        intro h
        unfold AbstractClient.RequestSendOk at h
        rw [htr2b] at h
        cases l2 with
        | interrupt =>
          obtain ⟨hck, hdc, hsn, hm⟩ := h
          split at hm
          next v hv' =>
            obtain ⟨-, he, pay, hi⟩ :=
                (clientInterrupt_request evt q ctx v).mp hv'
            apply hcond
            have hl : l = .interrupt := by
              rw [hevt] at he
              cases l with
              | interrupt => rfl
              | _ => simp [EnumeratedNetwork.transitionEvent] at he
            refine
                ⟨hl, hs2.2.mp hck, by rw [← hs2.1]; exact hdc, ?_, v, pay, hi⟩
            rw [← hs2.1]; simpa using hsn
          · exact hm
        | _ => exact h
      simp only [hnr, ↓reduceIte, hcond, hs2.1]
  · rw [← hevt] at htr2b
    have hT : AbstractClient.TerminateOk
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        pcall.second st2 dest
        (EnumeratedNetwork.transitionEvent args.crypto tr2.base) ↔
        AbstractClient.TerminateOk
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        pcall.second st2 dest evt := by
      rw [htr2b]
      rcases hls with ⟨rfl, h1', h2'⟩ | ⟨t, rfl, h1', h2'⟩ |
          ⟨c, src, msg, ps, v, rfl, hd, h1', h2'⟩
              | ⟨c, src, msg, ps, v, rfl, hd, h1', h2'⟩ |
          ⟨c, src, msg, ps, rfl, hd, h1', h2'⟩ <;>
        simp only [EnumeratedNetwork.Transition.local_.injEq, true_and]
            at h1' h2' <;> subst h2'
      · simp only [hevt, EnumeratedNetwork.transitionEvent]
      · simp only [hevt, EnumeratedNetwork.transitionEvent]
      · simp [hevt, EnumeratedNetwork.transitionEvent, AbstractClient.TerminateOk,
            codec2_dec, hd]
      · simp only [hevt, EnumeratedNetwork.transitionEvent]
      · simp [hevt, EnumeratedNetwork.transitionEvent, AbstractClient.TerminateOk,
            codec2_dec, hd]
    rw [cf4, hs2.1]
    by_cases hr : args.st.extra.second.recv.isSome = true
    · have hr' : ¬ args.st.extra.second.recv.isNone = true := by
        intro h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hr; simp at hr
      simp only [hr', Bool.false_eq_true, false_and, ↓reduceIte,
          hr, Bool.true_or]
    · have hr0 : args.st.extra.second.recv = none := by
        cases e : args.st.extra.second.recv with
        | none => rfl
        | some _ => rw [e] at hr; simp at hr
      simp only [hr0, Option.isNone_none, true_and, hT,
          Option.isSome_none, Bool.false_or]
      by_cases ht : AbstractClient.TerminateOk
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          pcall.second st2 dest evt
      · simp only [ht, ↓reduceIte, decide_true]
        have ht' := hT.mpr ht
        unfold AbstractClient.TerminateOk at ht'
        split at ht'
        next msg sigs he =>
          rw [he]
          exact ht'.2.2.1
        · exact ht'.elim
      · simp [ht]
  · intro i m m' hm hm' hvs
    by_cases hi : i = dest
    · subst hi
      rw [hn] at hm; cases hm
      rw [hnd] at hm'; cases hm'
      rw [hvpsome hvs]; exact hvs
    · rw [hno i hi, hm] at hm'; cases hm'; exact hvs
  · intro q' m hq' hm hcc hcr
    rw [hq] at hq'; cases hq'
    cases hm
    have hcrt : ∀ e : Event, AbstractMultiview.CommitReceiveTransitionOk
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
          pcall.first st1 dest e u →
        ∃ msg sigs, e = .message msg sigs ∧
          ((AbstractProtocol2OptionalBroadcast.codec1 args.codec).dec
              msg).isSome = true := by
      intro e h
      unfold AbstractMultiview.CommitReceiveTransitionOk at h
      split at h
      · exact ⟨_, _, rfl, h.1⟩
      · exact h.elim
    obtain ⟨msg, sigs, hem, hdec⟩ := hcrt evt hcr
    have he1 : EnumeratedNetwork.transitionEvent args.crypto tr1.base = evt := by
      rw [htr1b]
      rcases hls with ⟨rfl, h1', -⟩ | ⟨t, rfl, h1', -⟩ |
          ⟨c, src, m, ps, v, rfl, hd, h1', -⟩
              | ⟨c, src, m, ps, v, rfl, hd, h1', -⟩ |
          ⟨c, src, m, ps, rfl, hd, h1', -⟩ <;>
        simp only [EnumeratedNetwork.Transition.local_.injEq, true_and]
            at h1' <;> subst h1'
      · rw [hevt]; rfl
      · rw [hevt]; rfl
      · rw [hevt]; rfl
      · exfalso
        rw [hevt] at hem
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at hem
        rw [codec1_dec, ← hem.1, hd] at hdec; simp at hdec
      · exfalso
        rw [hevt] at hem
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at hem
        rw [codec1_dec, ← hem.1, hd] at hdec; simp at hdec
    obtain ⟨msg', sigs', -, hcc'⟩ := (m5 hcc).1 (by rw [he1]; exact hcr)
    rw [hnd]
    simp only [Option.get!_some, hcc', Option.isSome_some]
  · intro m hm hrr
    cases hm
    simp only [hq] at hrr
    obtain ⟨msg, sigs, he, hcn⟩ := hcf.1 hrr
    have hrr' := hrr
    unfold AbstractClient.RequestReceiveOk at hrr'
    rw [he] at hrr'
    rw [hnd]
    simp only [Option.get!_some, hcn]
    exact hrr'.2.2.1

theorem next_ctx0 {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (q : Query) (hq : args.qy = some q) (dest : Nat)
    (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (c' : Context) :
    next { args with ctx0 := c' } = next args := by
  simp only [next, hb, nextNodes, nextExtra, hq, transition1,
      transition2, base1, base2]

theorem requestSendOk_sendNone {Private Nonce : Type}
    (st : AbstractOptionalBroadcast.StateProxy Private)
    (tr : AbstractOptionalBroadcast.Transition Private Nonce) :
    AbstractOptionalBroadcast.RequestSendOk st tr →
      st.extra.send.isNone = true := by
  unfold AbstractOptionalBroadcast.RequestSendOk
  split
  · exact fun h => h.2.2.1
  · exact False.elim

theorem setCommitting_false {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : AbstractOptionalBroadcast.Transition (Private P1 P2) Nonce) :
    ¬ AbstractOptionalBroadcast.SetCommitting
      ((interpretPrivateCall pcall0) codec) crypto codec
      (AbstractOptionalBroadcast.proxy
        (interpretPrivateCall pcall0 codec) crypto
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st)) tr := by
  rintro ⟨-, hs, -, -, -, hr⟩
  have hn := requestSendOk_sendNone _ _ hr
  simp only [AbstractOptionalBroadcast.proxy_old,
    ProofBuilder.semiInterpretStateExtra,
    interpretExtra, decide_eq_true_eq] at hs hn
  have := hs.2.1
  rw [Option.isNone_iff_eq_none] at hn
  rw [hn] at this
  simp at this

theorem local_sync {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    InterpretSync args.st → InterpretSync (next args) := by
  obtain ⟨L0, L1, -, -, -, -, -, -, -, -, -, L10, L10a, -, -, -⟩ :=
    local_facts args h1 h2 dest ctx l hb hv
  obtain ⟨-, -, -, -, f5, -⟩ := next_extra_frame args h1 h2
  rintro ⟨a, b, c⟩
  refine ⟨?_, by rw [f5 b]; exact b, ?_⟩
  · rintro i ⟨hi, his⟩
    rw [next_nodes_length] at hi
    rw [next_nodes_isSome] at his
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨m', hm', ht, -⟩ := L1 i m hm
    have := a i ⟨hi, by rw [hm]; rfl⟩
    rw [hm] at this; rw [hm']
    simp only [Option.get!_some] at this ⊢
    rw [L0.1, L0.2.1]
    exact le_trans this (Nat.add_le_add_right ht _)
  · rintro ⟨hc, hs⟩
    rw [L10] at hc
    obtain ⟨-, ht⟩ := L10a b hc
    have := c ⟨hc, b⟩
    rw [L0.1, L0.2.1]
    exact le_trans this (Nat.add_le_add_right (Nat.add_le_add_right ht _) _)

theorem nextExtra_core {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hC : args.st.stable = true ∧ InterpretCommitting args.st →
      InterpretCommitting (next args)) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractOptionalBroadcast.Transition (Private P1 P2) Nonce :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let asp := AbstractOptionalBroadcast.proxy
      (interpretPrivateCall args.pcall0 args.codec) args.crypto ast
    interpretExtra args.codec (next args) = AbstractOptionalBroadcast.nextExtra
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec asp atr ast.nodes := by
  intro ast atr asp
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args h2 dest ctx l hb hv
  have hN := next_ctx0 args q hq dest ctx l hb
  unfold AbstractOptionalBroadcast.nextExtra
  simp only [atr, hb]
  simp only [interpretTransition, hN]
  obtain ⟨L0, L1, L3, L4, L5, L6, L7, L8, L9a, L9b, L9c, L10, L10a, L10b,
      L12, L13, -⟩ := local_facts args h1 h2 dest ctx l hb hv
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f10⟩ := next_extra_frame args h1 h2
  have hext : asp.extra = interpretExtra args.codec args.st := rfl
  have hstab : asp.stable = args.st.stable := rfl
  have hdv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true :=
      hv
  have hIS := local_sync args h1 h2 dest ctx l hb hv
  have hRSO : ∀ abs, AbstractOptionalBroadcast.RequestSendOk asp
      ⟨.local_ dest ctx l, abs⟩ ↔
      (l = .interrupt ∧
        (args.st.extra.second.params.client < args.st.nodes.length ∧
        args.st.nodes[args.st.extra.second.params.client]!.isSome = true) ∧
        dest = args.st.extra.second.params.client ∧
          args.st.extra.second.send = none ∧
        ∃ val pay, ctx.interrupt () = .send val pay) := by
    intro abs
    cases l with
    | interrupt =>
      simp only [AbstractOptionalBroadcast.RequestSendOk, asp,
        AbstractOptionalBroadcast.proxy_old,
        ast, ProofBuilder.semiInterpretStateExtra, interpretExtra,
          si_nodes_length,
        si_nodes_isSome, Bool.and_eq_true, decide_eq_true_eq,
          Option.isNone_iff_eq_none, true_and]
      cases ctx.interrupt () <;> simp
    | _ => simp [AbstractOptionalBroadcast.RequestSendOk]
  rw [hext, hstab]
  simp only [interpretExtra, AbstractOptionalBroadcast.ExtraState.mk.injEq]
  refine ⟨by rw [f2, f3], trivial, ?_, ?_, trivial, ?_, ?_⟩
  · rw [L12]
    exact if_congr (hRSO _).symm rfl rfl
  · rw [L13, hb]
    congr 1
    exact decide_eq_decide.mpr
      (terminateOk_iff args.pcall0 args.crypto args.codec args.st h1
      dest hdv _).symm
  · by_cases h : InterpretSync args.st
    · simp [h, hIS h]
    · simp [h]
  · have hS := setCommitting_false args.pcall0 args.crypto args.codec args.st
    by_cases h : InterpretCommitting (next args)
    · simp [h]
    · have : ¬ (args.st.stable = true ∧ InterpretCommitting args.st) :=
          fun h' => h (hC h')
      simp only [h, decide_false, Bool.or_false]
      rw [decide_eq_false (hS _), Bool.or_false]
      by_cases hs : args.st.stable = true
      · have h' : ¬ InterpretCommitting args.st := fun h' => this ⟨hs, h'⟩
        simp [hs, h']
      · simp [hs]

theorem remainingResponsePartition_shrinks {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) :
    let st := args.st
    let st' := next args
    SeqUtil.find (remainingResponsePartition st.extra st.nodes) ≤
      SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) := by
  clear h1 h2
  intro st st'
  have hsub : ∀ i : Nat, (remainingResponsePartition st'.extra st'.nodes)[i]! =
      true → (remainingResponsePartition st.extra st.nodes)[i]! = true := by
    intro i hi
    rw [remainingResponsePartition_getElem!] at hi ⊢
    obtain ⟨hl, n', hn', hr'⟩ := hi
    obtain ⟨n, hn, hs, ho⟩ := next_sendresp args i n' hn'
    refine ⟨by rw [next_nodes_length] at hl; exact hl, n, hn, ?_⟩
    rcases ho with ho | ho
    · simp [hr'] at ho
    · cases e : n.second.sendresp with
      | none => rfl
      | some v => have := hs (by simp [e]); rw [this, e] at hr'; cases hr'
  have hlen : (remainingResponsePartition st'.extra st'.nodes).length =
      (remainingResponsePartition st.extra st.nodes).length := by
    simp only [remainingResponsePartition_length, st', next_nodes_length]; rfl
  have hf' := SeqUtil.find_spec (remainingResponsePartition st'.extra st'.nodes)
  have hf := SeqUtil.find_spec (remainingResponsePartition st.extra st.nodes)
  by_cases hlt : SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) <
      (remainingResponsePartition st'.extra st'.nodes).length
  · have h3 := hf'.2 hlt
    have h4 :=
      hsub (SeqUtil.find (remainingResponsePartition st'.extra st'.nodes))
      (by rw [getElem!_pos (remainingResponsePartition st'.extra st'.nodes) _
           hlt]; exact h3)
    by_contra hc
    have := SeqUtil.find_at (remainingResponsePartition st.extra st.nodes)
      (SeqUtil.find (remainingResponsePartition st'.extra st'.nodes)) (by omega)
    rw [getElem!_pos (remainingResponsePartition st.extra st.nodes) _
        (by omega)] at h4
    simp [h4] at this
  · omega

theorem response_committable {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st : State P1 P2) (h : Invar pcall0 crypto codec st) (sid : Nat) (m : Node)
    (hl : sid < st.nodes.length) (hm : st.nodes[sid]! = some m)
    (hr : m.second.sendresp.isSome = true)
    (hr2 : m.second.sendresp.get!.isSome = true) :
    st.extra.first.committable.isSome = true ∧
      st.extra.first.committable.get! = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, i15⟩ := h
  obtain ⟨-, -, -, -, -, -, o7, o8, -⟩ := i15 sid ⟨hl, by rw [hm]; rfl⟩
  rw [hm] at o7 o8
  simp only [Option.get!_some] at o7 o8
  obtain ⟨a, b⟩ := o7 hr
  obtain ⟨c, d⟩ := o8 a
  refine ⟨c, ?_⟩
  by_contra hc
  simp only [committableViewValue, c, hc, false_and, ↓reduceIte] at d
  rw [d] at b
  simp only [Option.get!_some] at b
  rw [← b] at hr2
  simp at hr2

theorem all_responded {P1 P2 : Type} (st : State P1 P2)
    (h : SeqUtil.find (remainingResponsePartition st.extra st.nodes) =
      (remainingResponsePartition st.extra st.nodes).length)
    (i : Nat) (m : Node) (hm : st.nodes[i]! = some m) :
      m.second.sendresp.isSome = true := by
  have hi : i < st.nodes.length := by
    by_contra hc; rw [getElem!_neg _ i hc] at hm; cases hm
  have hlt :
      i < SeqUtil.find (remainingResponsePartition st.extra st.nodes) := by
    rw [h, remainingResponsePartition_length]; exact hi
  have hf := SeqUtil.find_at _ i hlt
  by_contra hc
  have : (remainingResponsePartition st.extra st.nodes)[i]! = true :=
    (remainingResponsePartition_getElem! st.extra st.nodes i).mpr
      ⟨hi, m, hm, by simpa using hc⟩
  rw [getElem!_pos _ i (by rw [remainingResponsePartition_length]; exact hi)]
      at this
  rw [this] at hf; cases hf

theorem getElem!_some_lt {α : Type} (l : List (Option α)) (i : Nat) (a : α)
    (h : l[i]! = some a) : i < l.length := by
  by_contra hc; rw [getElem!_neg _ i hc] at h; cases h

theorem mss_iff (nodes : List (Option Node)) (t d : Time) :
    MultiviewSufficientlySynchronized nodes t d ↔
      ∀ (i : Nat) (n : Node), nodes[i]! = some n →
      t ≤ anchor n + AbstractMultiview.synchronizationTolerance d := by
  constructor
  · intro h i n hn
    have := h i ⟨getElem!_some_lt _ _ _ hn, by rw [hn]; rfl⟩
    rw [hn] at this
    simp only [Option.get!_some] at this
    unfold anchor
    by_cases hvp : n.first.vproof.isSome = true <;> simp only [hvp, ↓reduceIte] at this ⊢ <;>
      exact this
  · rintro h i ⟨hi, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have := h i n hn
    rw [hn]; simp only [Option.get!_some]
    unfold anchor at this
    by_cases hvp : n.first.vproof.isSome = true <;> simp only [hvp, ↓reduceIte] at this ⊢ <;>
      exact this

theorem nodesSynchronized_iff (nodes : List (Option Node)) (t d : Time) :
    NodesSynchronized t d nodes ↔ ∀ (i : Nat) (n : Node), nodes[i]! = some n →
      t ≤ anchor n + AbstractMultiview.synchronizationTolerance d := by
  rw [← mss_iff]; rfl

theorem sd_iff {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) (d : Time) :
    SufficientlyDelayed extra nodes d ↔
      ∀ (i : Nat) (n : Node), nodes[i]! = some n →
      extra.second.ctimer.isSome = true ∧ extra.second.send.isSome = true ∧
      extra.second.ctimer.get!.sent + extra.second.params.duration +
        d + d + 1 + 1 ≤
        anchor n + AbstractMultiview.synchronizationTolerance d := by
  constructor
  · intro h i n hn
    have := h i ⟨getElem!_some_lt _ _ _ hn, by rw [hn]; rfl⟩
    rw [hn] at this
    simp only [Option.get!_some] at this
    exact this
  · rintro h i ⟨hi, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have := h i n hn
    rw [hn]; simp only [Option.get!_some]
    exact this

theorem stable_committing_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args)
    (h3 : Invar args.pcall0 args.crypto args.codec (next args))
    (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h5 : args.st.extra.second.recv.isNone = true)
    (hS : args.st.stable = true) (hIC : InterpretCommitting args.st) :
    InterpretCommitting (next args) := by
  obtain ⟨L0, L1, L3, L4, L5, L6, L7, L8, L9a, L9b, L9c, L10, -, L10b, -, -⟩ :=
    local_facts args h1 h2 dest ctx l hb hv
  obtain ⟨-, f2, f3, -, f5, -, -, f8, f10⟩ := next_extra_frame args h1 h2
  obtain ⟨-, R2, R3⟩ := response_partition_step args h1 h3
  have hshr := remainingResponsePartition_shrinks args h1 h2
  have hIS := local_sync args h1 h2 dest ctx l hb hv
  obtain ⟨i1, -, -, -, -, -, -, -, i9, -, -, -, -, i14, i15⟩ := h1
  obtain ⟨-, -, -, -, -, j6, -, -, -, -, -, -, -, -, -⟩ := h3
  clear h2
  set st := args.st with hst
  set st' := next args with hst'
  have hlen : st'.nodes.length = st.nodes.length := next_nodes_length args
  have hsome : ∀ i : Nat, st'.nodes[i]!.isSome = st.nodes[i]!.isSome :=
      next_nodes_isSome args
  have hrlen : (remainingResponsePartition st.extra st.nodes).length =
      st.nodes.length := remainingResponsePartition_length _ _
  have hrlen' : (remainingResponsePartition st'.extra st'.nodes).length =
      st.nodes.length := by rw [remainingResponsePartition_length, hlen]
  unfold InterpretCommitting InterpretCommitting0 at hIC ⊢
  obtain ⟨hIC0, hIC1⟩ := hIC
  have hrn : ¬ st.extra.second.recv.isSome = true := by
    rw [Option.isNone_iff_eq_none] at h5; rw [h5]; simp
  dsimp only at hIC0 ⊢
  simp only [hrn, Bool.false_eq_true, ↓reduceIte] at hIC0
  simp only [f3, hlen, hsome, L0.2.1]
  have hleader :
      (AbstractMultiview.leader st.extra.first.params st.nodes.length <
      st.nodes.length ∧ st.nodes[AbstractMultiview.leader st.extra.first.params
          st.nodes.length]!.isSome = true) →
      AllSendsDelivered st'.nodes → st'.extra.first.send.isSome = true := by
    intro hlo hasd
    have hl' : AbstractMultiview.leader st.extra.first.params st.nodes.length <
        st'.nodes.length ∧
        st'.nodes[AbstractMultiview.leader st.extra.first.params
            st.nodes.length]!.isSome = true := by
      rw [hlen, hsome]; exact hlo
    have hrq := hasd _ hl'
    apply j6
    simp only [f3, hlen, hsome, AbstractMultiview.leader] at hl' hrq ⊢
    refine ⟨hlo, ?_⟩
    cases e : st'.nodes[ProtocolDefinitions.leader st.extra.first.params.leader0
        st.nodes.length 0]!.get!.second.recvreq
    · rw [e] at hrq; simp at hrq
    · rfl
  have hconj2 : (st.extra.first.committable.isSome = true →
      st.extra.first.committing = true) →
      (st.extra.first.committable = none → st'.extra.first.send.isSome = true) →
      st'.extra.first.committing = true ∧
        st'.extra.first.committable.isSome = true →
      st'.extra.first.committable.get! = true := by
    intro ha hb' ⟨hc, hd⟩
    by_cases hcs : st.extra.first.committable.isSome = true
    · rw [(f10 hcs).1]; exact hIC1 ⟨ha hcs, hcs⟩
    · have hcn : st.extra.first.committable = none := by simpa using hcs
      exact (L6 hcn hd).2.2 hS hc (hb' hcn)
  have hrecv : st'.extra.second.recv.isSome = true →
      st.extra.first.committable.isSome = true := by
    intro hr
    rcases L8 hr with h | ⟨sid, hsl, hss, hse⟩
    · exact absurd h hrn
    · obtain ⟨-, -, -, -, -, o6, o7, o8, -⟩ := i15 sid ⟨hsl, hss⟩
      rw [hse] at o6 o7
      exact (o8 (by rw [← o6]; exact hr)).1
  have hcn_of : st.extra.first.committable.isNone = true →
      st.extra.first.committable = none := by
    intro h; rwa [Option.isNone_iff_eq_none] at h
  have hNNTO : AbstractMultiview.DelayOk st.delay
      (ProtocolDefinitions.duration st.extra.first.params.duration0
          st.nodes.length 0) →
      (∀ (i : Nat) (n : Node), st.nodes[i]! = some n → st.time ≤ anchor n +
          AbstractMultiview.synchronizationTolerance st.delay) →
      NoNodesTimedOut st.time st.extra.first st.nodes := by
    rintro hd hsy i ⟨hi, hs, hvp, hlt⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have := hsy i n hn
    rw [hn] at hvp hlt
    simp only [Option.get!_some] at hvp hlt
    simp only [anchor, hvp, ↓reduceIte] at this
    unfold AbstractMultiview.DelayOk at hd
    unfold Time at *
    omega
  have hcom' : st.extra.first.send.isNone = true →
      st.extra.first.pstable = true →
      (AbstractMultiview.leader st.extra.first.params st.nodes.length <
        st.nodes.length ∧
        st.nodes[AbstractMultiview.leader st.extra.first.params
            st.nodes.length]!.isSome = true) →
      AbstractMultiview.DelayOk st.delay
        (ProtocolDefinitions.duration st.extra.first.params.duration0
            st.nodes.length 0) →
      InterpretSync st →
      (∀ (i : Nat) (n : Node), st.nodes[i]! = some n → st.time ≤ anchor n +
          AbstractMultiview.synchronizationTolerance st.delay) →
      st'.extra.first.send.isSome = true →
        st'.extra.first.committing = true := by
    intro hvn hps hlo hd hsy hsyn hvs'
    have hnn := hNNTO hd hsyn
    have hps' := L5 hS hps (Or.inl hnn)
    have h2s : st'.extra.first.send.get!.2.isSome = true := by
      rcases L7 hvs' with h | h | h
      · rw [Option.isNone_iff_eq_none] at hvn; rw [hvn] at h; simp at h
      · exact h
      · exact absurd hlo h
    refine L4 ⟨hS, hps, hps', hvn, hvs', h2s, hd,
      (nodesSynchronized_iff _ _ _).mpr hsyn, fun id h => ?_, hnn⟩
    have := hsy.1 id h
    simp only [Nat.add_assoc] at this ⊢
    exact this
  have hcomm_none : st.extra.first.committable = none →
      st'.extra.first.send.isNone = true →
      NoNodesTimedOut st.time st.extra.first st.nodes →
        st'.extra.first.committable = none := by
    intro hcn hvn hnn
    by_contra hc
    exact (L6 hcn (Option.isSome_iff_ne_none.mpr hc)).2.1 ⟨hvn, hnn⟩
  have hFind' : st.extra.first.committable = none →
      st'.extra.first.send.isNone = true →
      NoNodesTimedOut st.time st.extra.first st.nodes →
      ¬ SeqUtil.find (remainingResponsePartition st.extra st.nodes) =
        (remainingResponsePartition st.extra st.nodes).length →
      ¬ SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) =
        (remainingResponsePartition st'.extra st'.nodes).length := by
    intro hcn hvn hnn hne heq
    obtain ⟨-, -, -, -, -, hs', hsr', hinv'⟩ := R3 ⟨hne, heq⟩
    have hidl : SeqUtil.find (remainingResponsePartition st.extra st.nodes) <
        st.nodes.length := by
      have :=
          (SeqUtil.find_spec (remainingResponsePartition st.extra st.nodes)).1
      rw [hrlen] at this hne; omega
    obtain ⟨-, -, -, -, -, o6, -, o8, -⟩ :=
        hinv' ⟨by rw [hlen]; exact hidl, hs'⟩
    have := (o8 (by rw [← o6]; exact hsr')).1
    rw [hcomm_none hcn hvn hnn] at this; simp at this
  have hconj2' : st.extra.first.committable = none →
      NoNodesTimedOut st.time st.extra.first st.nodes →
      st'.extra.first.committing = true ∧
        st'.extra.first.committable.isSome = true →
      st'.extra.first.committable.get! = true := by
    rintro hcn hnn ⟨hc, hd⟩
    by_cases hvs' : st'.extra.first.send.isSome = true
    · exact (L6 hcn hd).2.2 hS hc hvs'
    · have := hcomm_none hcn (by simpa using hvs') hnn
      rw [this] at hd; simp at hd
  have hnorecv : st.extra.first.committable = none →
      ¬ st'.extra.second.recv.isSome = true := by
    intro hcn hr; have := hrecv hr; rw [hcn] at this; simp at this
  have hnodes : ∀ (i : Nat) (n' : Node), st'.nodes[i]! = some n' →
      ∃ n, st.nodes[i]! = some n ∧ anchor n ≤ anchor n' := by
    intro i n' hn'
    have hs := hsome i
    rw [hn'] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs.symm
    obtain ⟨n'', hn'', -, ha⟩ := L1 i n hn
    rw [hn'] at hn''; cases hn''
    exact ⟨n, hn, ha⟩
  split_ifs at hIC0 with g1 g2 g3
  ·
    obtain ⟨hlo, hcs, hcm⟩ := hIC0
    have hcm' := L3 ⟨hS, hcm⟩
    have hid' : SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) =
        (remainingResponsePartition st'.extra st'.nodes).length := by
      have :=
          (SeqUtil.find_spec (remainingResponsePartition st'.extra st'.nodes)).1
      have hshr' : SeqUtil.find (remainingResponsePartition st.extra st.nodes) ≤
          SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) := hshr
      rw [g1, hrlen] at hshr'
      rw [hrlen'] at this ⊢
      omega
    refine ⟨?_, hconj2 (fun _ => hcm) ?_⟩
    · split_ifs with k1
      · exact hcm'
      · exact ⟨hlo, by rw [f5 hcs]; exact hcs, hcm'⟩
    · intro hcn
      exfalso
      obtain ⟨sid, hsl, hsv⟩ := (Partition.count1 _).mp i1
      have hs' : st.nodes[sid]!.isSome = true := by
        rw [← seqHonest_getElem!, getElem!_pos _ sid hsl]; exact hsv
      have hsl' : sid < st.nodes.length := by
        simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using hsl
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs'
      have hr := all_responded st g1 sid m hm
      obtain ⟨-, -, -, -, -, o6, -, o8, -⟩ := i15 sid ⟨hsl', hs'⟩
      rw [hm] at o6 o8
      simp only [Option.get!_some] at o6 o8
      have := (o8 (by rw [← o6]; exact hr)).1
      rw [hcn] at this; simp at this
  ·
    obtain ⟨hlo, hcs, hsd, hps, hcn, hmss, hd, hsy⟩ := hIC0
    have hcn := hcn_of hcn
    have hsyn : ∀ (i : Nat) (n : Node), st.nodes[i]! = some n →
        st.time ≤ anchor n +
          AbstractMultiview.synchronizationTolerance st.delay :=
      fun i n hn => le_trans (i9 hsd).2 ((mss_iff _ _ _).mp hmss i n hn)
    have hnn := hNNTO hd hsyn
    have hps' := L5 hS hps (Or.inl hnn)
    refine ⟨?_, hconj2' hcn hnn⟩
    split_ifs with k1 k2 k3 k4
    · exact absurd k1 (hnorecv hcn)
    · by_cases hvs' : st'.extra.first.send.isSome = true
      · exact
            ⟨hlo, by rw [f5 hcs]; exact hcs, hcom' g2 hps hlo hd hsy hsyn hvs'⟩
      · exact absurd k2 (hFind' hcn (by simpa using hvs') hnn g1)
    · refine ⟨hlo, by rw [f5 hcs]; exact hcs, k4, hps', by rw [hcomm_none
                                                            hcn k3 hnn]; rfl,
        ?_, hd, hIS hsy⟩
      rw [mss_iff]
      intro i n' hn'
      obtain ⟨n, hn, ha⟩ := hnodes i n' hn'
      exact le_trans (L9b hsd k4) (le_trans ((mss_iff _ _ _).mp hmss i n hn)
        (Nat.add_le_add_right ha _))
    · exfalso
      have := hleader hlo (L9a hS hsd (by simpa using k4))
      rw [Option.isNone_iff_eq_none] at k3; rw [k3] at this; simp at this
    · have hvs' : st'.extra.first.send.isSome = true := by
        revert k3; cases st'.extra.first.send <;> simp
      exact
          ⟨hlo, by rw [f5 hcs]; exact hcs, hcom' g2 hps hlo hd hsy hsyn
                    hvs', hps', hIS hsy⟩
  ·
    obtain ⟨hlo, hcs, -, hct, hps, hcn, hsdl, hd, hsy⟩ := hIC0
    have hcn := hcn_of hcn
    have hsd0 : st.extra.second.sdeadline = none := by simpa using g3
    have hsyC : ∀ (i : Nat) (n : Node), st.nodes[i]! = some n →
        st.time + st.delay + 1 ≤ anchor n +
          AbstractMultiview.synchronizationTolerance st.delay := by
      intro i n hn
      obtain ⟨-, -, hb3⟩ := (sd_iff _ _ _).mp hsdl i n hn
      have ht := hsy.2.2 ⟨hct, hcs⟩
      have hc14 := (i14 ⟨hcs, h5, hct⟩).2
      unfold Time at *
      omega
    have hsyn : ∀ (i : Nat) (n : Node), st.nodes[i]! = some n →
        st.time ≤ anchor n +
          AbstractMultiview.synchronizationTolerance st.delay :=
      fun i n hn =>
        le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (hsyC i n hn)
    have hnn := hNNTO hd hsyn
    have hps' := L5 hS hps (Or.inl hnn)
    refine ⟨?_, hconj2' hcn hnn⟩
    split_ifs with k1 k2 k3 k4
    · exact absurd k1 (hnorecv hcn)
    · by_cases hvs' : st'.extra.first.send.isSome = true
      · exact
            ⟨hlo, by rw [f5 hcs]; exact hcs, hcom' g2 hps hlo hd hsy hsyn hvs'⟩
      · exact absurd k2 (hFind' hcn (by simpa using hvs') hnn g1)
    · refine ⟨hlo, by rw [f5 hcs]; exact hcs, k4, hps', by rw [hcomm_none
                                                            hcn k3 hnn]; rfl,
        ?_, hd, hIS hsy⟩
      rw [mss_iff]
      intro i n' hn'
      obtain ⟨n, hn, ha⟩ := hnodes i n' hn'
      exact le_trans (L9c hsd0 k4)
          (le_trans (hsyC i n hn) (Nat.add_le_add_right ha _))
    · have hsd0' : st'.extra.second.sdeadline = none := by simpa using k4
      have hnasd : ¬ AllSendsDelivered st'.nodes := by
        intro h
        have := hleader hlo h
        rw [Option.isNone_iff_eq_none] at k3; rw [k3] at this; simp at this
      have hsent := L10b hS hcs h5 hct hsd0 hsd0' hnasd
      have hct' : st'.extra.second.ctimer.isSome =
          true := by rw [L10]; exact hct
      refine ⟨hlo, by rw [f5 hcs]; exact hcs, by simpa using k1, hct', hps',
        by rw [hcomm_none hcn k3 hnn]; rfl, ?_, hd, hIS hsy⟩
      rw [sd_iff]
      intro i n' hn'
      obtain ⟨n, hn, ha⟩ := hnodes i n' hn'
      obtain ⟨-, -, hb3⟩ := (sd_iff _ _ _).mp hsdl i n hn
      refine ⟨hct', by rw [f5 hcs]; exact hcs, ?_⟩
      rw [hsent, f2]
      exact le_trans hb3 (Nat.add_le_add_right ha _)
    · have hvs' : st'.extra.first.send.isSome = true := by
        revert k3; cases st'.extra.first.send <;> simp
      exact
          ⟨hlo, by rw [f5 hcs]; exact hcs, hcom' g2 hps hlo hd hsy hsyn
                    hvs', hps', hIS hsy⟩
  ·
    obtain ⟨hlo, hcs, hcm, hps, hsy⟩ := hIC0
    have hcm' := L3 ⟨hS, hcm⟩
    have hvs : st.extra.first.send.isSome =
        true := by revert g2; cases st.extra.first.send <;> simp
    have hvs' : st'.extra.first.send.isSome = true := by rw [f8 hvs]; exact hvs
    obtain ⟨-, -, -, -, -, -, hid⟩ := R2 g1
    have hidl : SeqUtil.find (remainingResponsePartition st.extra st.nodes) <
        st.nodes.length := by
      have :=
          (SeqUtil.find_spec (remainingResponsePartition st.extra st.nodes)).1
      rw [hrlen] at this g1; omega
    have hnc : ¬ AllNodesCommitted st.nodes := by
      intro hall
      obtain ⟨hr0, -, -, hs0, -, hsr0, -⟩ := R2 g1
      obtain ⟨-, -, -, -, -, o6, -⟩ := hid ⟨hidl, hs0⟩
      have := hall _ ⟨hidl, hs0⟩
      rw [← o6] at this
      rw [Option.isNone_iff_eq_none] at hsr0
      rw [hsr0] at this; simp at this
    have hps' := L5 hS hps (Or.inr ⟨fun h => hnc h.1, hcm⟩)
    refine ⟨?_, hconj2 (fun _ => hcm) (fun _ => hvs')⟩
    have hvs'' : ¬ st'.extra.first.send.isNone = true := by
      revert hvs'; cases st'.extra.first.send <;> simp
    split_ifs
    all_goals first
      | exact hcm'
      | exact ⟨hlo, by rw [f5 hcs]; exact hcs, hcm'⟩
      | exact ⟨hlo, by rw [f5 hcs]; exact hcs, hcm', hps', hIS hsy⟩

theorem recv_some_committing_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args)
    (h3 : Invar args.pcall0 args.crypto args.codec (next args))
    (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h5 : args.st.extra.second.recv.isSome = true)
    (hS : args.st.stable = true) (hIC : InterpretCommitting args.st) :
    InterpretCommitting (next args) := by
  obtain ⟨-, -, L3, -⟩ := local_facts args h1 h2 dest ctx l hb hv
  obtain ⟨-, -, -, -, -, f6, -⟩ := next_extra_frame args h1 h2
  have hm := h1.2.2.2.2.2.2.2.2.2.2.2.1 h5
  have hrs :=
      (resp_facts args.pcall0 args.crypto args.codec args.st h1 _ h5 hm).1 hIC
  have hcm : args.st.extra.first.committing = true := by
    have := hIC.1
    unfold InterpretCommitting0 at this
    simpa [h5] using this
  have hcm' := L3 ⟨hS, hcm⟩
  have hr' := f6 h5
  refine ⟨?_, fun ⟨_, _⟩ => ?_⟩
  · unfold InterpretCommitting0
    simp only [hr', h5, ↓reduceIte]
    exact hcm'
  · obtain ⟨sid, hsl, hss, hse⟩ := hm
    have hs' : (next args).nodes[sid]!.isSome =
        true := by rw [next_nodes_isSome]; exact hss
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    obtain ⟨n, hn, hp, -⟩ := next_sendresp args sid n' hn'
    rw [hn] at hse
    simp only [Option.get!_some] at hse
    have hsr : n'.second.sendresp =
        args.st.extra.second.recv := by rw [hp (by rw [hse]; exact h5), hse]
    exact (response_committable args.pcall0 args.crypto args.codec
      (next args) h3 sid n'
      (by rw [next_nodes_length]; exact hsl) hn' (by rw [hsr]; exact h5)
      (by rw [hsr]; exact hrs)).2

theorem reachable_node_nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args)
    (h3 : Invar args.pcall0 args.crypto args.codec
        (OptionalBroadcastRestriction.next args))
    (h4 : match args.tr.base with | .local_ .. => True | .global _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractOptionalBroadcast.Transition (Private P1 P2) Nonce :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := OptionalBroadcastRestriction.next args

    match args.tr.base with
    | .local_ dest _ _ =>
      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractOptionalBroadcast.proxy
        (interpretPrivateCall args.pcall0 args.codec) args.crypto ast
      interpretExtra args.codec st' = AbstractOptionalBroadcast.nextExtra
          ((interpretPrivateCall args.pcall0) args.codec) args.crypto
          args.codec asp atr ast.nodes
    | .global _ => True := by
  intro ast atr st'
  split
  next dest ctx l hb =>
    intro hd
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      simpa only [ast, ProofBuilder.semiInterpretStateExtra, si_nodes_length,
        si_nodes_isSome] using hd
    refine nextExtra_core args h1 h2 dest ctx l hb hv (fun ⟨hS, hIC⟩ => ?_)
    by_cases hr : args.st.extra.second.recv.isSome = true
    · exact recv_some_committing_step args h1 h2 h3 dest ctx l hb hv hr hS hIC
    · exact stable_committing_step args h1 h2 h3 dest ctx l hb hv
          (by simpa using hr) hS hIC
  · trivial

end OptionalBroadcastRestriction
