import Lib4.Client.Invar
import Framework.Std.Lemmas

open Runtime (NodeID Time Event Signature Signer)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ClientRemoveNetwork

noncomputable def AllVotersVerified {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node) (raw : Runtime.Message)
    (voters : List (NodeID × Signature)) : Prop :=
  let honest := EnumeratedNetwork.honestNodes st.nodes
  let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
  ∀ i : Nat, i < voters.length →
    let src := voters[i]!.1
    let sig := voters[i]!.2
    let omsg := codec.dec raw
    omsg.isSome = true ∧
    (match omsg with | some (.rawResponse _) => True | _ => False) ∧
    verify src raw sig () = true ∧
    src < st.nodes.length

theorem ex_count_meet (a b : List Bool) (hl : a.length = b.length)
    (hc : a.length < Partition.count a + Partition.count b) :
    ∃ i, ∃ h1 : i < a.length, ∃ h2 : i < b.length, a[i] = true ∧
      b[i] = true := by
  induction a generalizing b with
  | nil =>
    have := Partition.count_spec b
    simp only [List.length_nil] at hl hc
    simp [Partition.count_nil] at hc; omega
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [Partition.count_cons, List.length_cons] at hc
      by_cases hxy : x = true ∧ y = true
      · exact ⟨0, by simp, by simp, hxy⟩
      · obtain ⟨i, h1, h2, h⟩ := ih b hl (by
          have := Partition.count_spec a; have := Partition.count_spec b
          cases x <;> cases y <;> simp_all <;> omega)
        exact ⟨i + 1, by simpa using h1, by simpa using h2, by simpa using h⟩

theorem ex_verify_honest_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    {Node : Type} (nodes : List (Option Node))
    (signed : Finset EnumeratedNetwork.Envelope)
    (src : NodeID) (m : Runtime.Message) (s : Signature)
    (h1 : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes nodes) signed
        src m s () = true)
    (h2 : src < nodes.length) (h3 : nodes[src]!.isSome = true) :
    ({ src := src, msg := m } : EnumeratedNetwork.Envelope) ∈ signed := by
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at h1
  apply h1.2
  refine ⟨by simpa [← EnumeratedNetwork.honestNodes_spec] using h2, ?_⟩
  rw [ProofBuilder.network_honestNodes_eq_map]
  rw [getElem!_pos nodes src h2] at h3
  rw [getElem!_pos (List.map Option.isSome nodes) src (by simpa using h2)]
  simpa using h3

theorem certificate_matches_some_response {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (raw : Runtime.Message)
    (voters : List (NodeID × Signature))
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : Quorum.superminority st.nodes.length
      (Partition.count (voterPartition st.nodes.length voters)) = true)
    (h4 : AllVotersVerified crypto codec st raw voters)
    (h5 : (codec.dec raw).isSome = true)
    (h6 : match codec.dec
        raw with | some (.rawResponse _) => True | _ => False) :
    ∃ sid : NodeID, sid < st.nodes.length ∧ st.nodes[sid]!.isSome = true ∧
      st.nodes[sid]!.get!.sendrespval.isSome = true ∧
      raw = codec.enc (.rawResponse st.nodes[sid]!.get!.sendrespval.get!) := by
  obtain ⟨hsup, -, hsve, -⟩ := h2
  have hl : (AbstractClient.seqHonest st.nodes).length =
      (voterPartition st.nodes.length voters).length := by
    simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, voterPartition]
  obtain ⟨sid, hs1, hs2, hh, hv⟩ := ex_count_meet _ _ hl (by
    simp only [Quorum.supermajority, Quorum.superminority, decide_eq_true_eq]
        at hsup h3
    have : (AbstractClient.seqHonest st.nodes).length = st.nodes.length := by
      simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes]
    omega)
  have hsl : sid < st.nodes.length := by
    simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using hs1
  have hsome : st.nodes[sid]!.isSome = true := by
    simp only [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
        at hh
    rw [getElem!_pos _ sid hsl]; exact hh
  have hvid : sid ∈ voterIDs voters := by simpa [voterPartition] using hv
  simp only [voterIDs, Dafny.Set.mem_ofFn] at hvid
  obtain ⟨i0, hi0, hsid⟩ := hvid
  obtain ⟨-, -, hver, -⟩ := h4 i0 hi0
  rw [hsid] at hver
  have hsig := ex_verify_honest_signed crypto st.nodes _ _ _ _ hver hsl hsome
  have := hsve ⟨sid, raw⟩ ⟨hsig, hsl, hsome⟩
  obtain ⟨-, hm⟩ := this
  rcases hd : codec.dec
      raw with _ | ⟨val⟩ | ⟨src, raw'⟩ | ⟨oval⟩ <;> simp only [hd] at h6 hm
  exact ⟨sid, hsl, hsome, hm.1, hm.2⟩

theorem pendingRequestsBetween_unchanged {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID)
    (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (h3 : match tr with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
          ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
      | .global _ => False) :
    let params := interpretParams st.nodes
    let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
    pendingRequestsBetween codec st.sched.pendingm params.client id =
      pendingRequestsBetween codec st'.sched.pendingm params.client id := by
  intro params st'
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  simp only at h4
  have hne : dest ≠ id := by rintro rfl; exact h4 ⟨h1, h2⟩
  have hnot : ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) := by
    simp only [EnumeratedNetwork.TransitionOk]; exact fun h => h4 ⟨h.1, h.2.1⟩
  have hst :
      st' = EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec)
      st (.local_ dest ctx l) := rfl
  rw [hst, EnumeratedNetwork.nextState]
  simp only [hnot, not_false_eq_true, ↓reduceDIte]
  rcases l with _ | ⟨time⟩ | ⟨created, src, msg, presigs⟩
  · rfl
  · simp only [EnumeratedNetwork.schedHandle]; split_ifs <;> rfl
  · ext evt
    simp only [pendingRequestsBetween, EnumeratedNetwork.schedHandle, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hs, hd, hr⟩
      refine ⟨⟨hm, ?_⟩, hs, hd, hr⟩
      rintro rfl; exact hne hd
    · rintro ⟨⟨hm, -⟩, hs, hd, hr⟩; exact ⟨hm, hs, hd, hr⟩

theorem ex_max_mem (xs : Finset Nat) (h : xs.Nonempty) :
    Set_.max_ xs ∈ xs ∧ ∀ y ∈ xs, y ≤ Set_.max_ xs := by
  have hs := Set_.max_spec xs
  simp only [Finset.card_eq_zero, h.ne_empty, ↓reduceIte, Set_.boundedMore,
    decide_eq_true_eq] at hs
  exact hs

theorem ex_min_empty : Set_.min_ ∅ = 0 := by simp [Set_.min_]

theorem ex_max_empty : Set_.max_ ∅ = 0 := by simp [Set_.max_]

theorem ex_mem_eventsCreated (evts : Finset EnumeratedNetwork.MessageEvent) (t : Nat) :
    t ∈ eventsCreated evts ↔ ∃ evt ∈ evts, evt.created = t := by
  simp [eventsCreated]

theorem ex_pending_request {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h2 : Invar crypto addr codec cparams st)
    (hc : (interpretParams st.nodes).client < st.nodes.length ∧
      st.nodes[(interpretParams st.nodes).client]!.isSome = true)
    (id : Nat) (evt : EnumeratedNetwork.MessageEvent)
    (he : evt ∈ pendingRequestsBetween codec st.sched.pendingm
      (interpretParams st.nodes).client id) :
    evt ∈ st.sched.pendingm ∧ evt.dest = id ∧ evt.created ≤ st.sched.time ∧
      (evt.dest < st.nodes.length → st.sched.time ≤ evt.created +
          st.sched.delay + 1) := by
  simp only [pendingRequestsBetween, Finset.mem_filter] at he
  obtain ⟨hm, hs, hd, -, hr⟩ := he
  obtain ⟨-, -, -, -, -, hcl⟩ := h2
  obtain ⟨-, -, hcpr⟩ := hcl hc
  have := hcpr evt ⟨hm, hs⟩
  obtain ⟨-, hmt⟩ := this
  revert hr hmt
  rcases codec.dec evt.msg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩ <;> simp only <;>
    try (intro h; exact h.elim)
  rintro _ ⟨-, -, h3, h4⟩
  exact ⟨hm, hd, h3, h4⟩

theorem valid_deadline {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st)
    (h3 : (interpretDeadline codec cparams st).isSome = true) :
    let pcall := privateCall crypto codec
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractClient.ValidNextDeadline (AbstractClient.proxy pcall crypto ast)
      (interpretDeadline codec cparams st).get! := by
  intro pcall ast
  have hd := h3
  unfold interpretDeadline at hd
  by_cases hstab : st.sched.stable = true
  swap
  · simp [hstab] at hd
  by_cases hdel : AbstractClient.AllSendsDelivered
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
  · simp [hdel] at hd
  by_cases hsend : (interpretSend st.nodes).isSome = true
  swap
  · simp [hstab, hdel, hsend] at hd
  by_cases hlive : AllRequestsLive codec st.nodes st.sched.pendingm
  swap
  · simp [hstab, hdel, hsend, hlive] at hd
  have hval : (interpretDeadline codec cparams st).get! =
      Set_.max_ (clientPendingRequestBounds codec st.nodes st.sched.pendingm) +
        st.sched.delay + 1 := by
    unfold interpretDeadline
    simp only [hstab, hdel, hsend, hlive, not_true_eq_false, ↓reduceIte,
        Option.get!_some]
  rw [hval]
  simp only [AbstractClient.ValidNextDeadline, AbstractClient.proxy_old, ast,
    ProofBuilder.interpretStateExtra]
  have hcs : (interpretParams st.nodes).client < st.nodes.length ∧
      st.nodes[(interpretParams st.nodes).client]!.isSome = true ∧
      st.nodes[(interpretParams st.nodes).client]!.get!.sendreqval.isSome =
        true := by
    simp only [interpretSend] at hsend
    split_ifs at hsend with hc
    · exact ⟨hc.1, hc.2, hsend⟩
    · simp at hsend
  set bounds :=
      clientPendingRequestBounds codec st.nodes st.sched.pendingm with hbounds
  have hup : Set_.max_ bounds ≤ st.sched.time := by
    by_cases hne : bounds.Nonempty
    · obtain ⟨hm, -⟩ := ex_max_mem bounds hne
      rw [hbounds] at hm
      simp only [clientPendingRequestBounds, Finset.mem_image,
        Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨id1, -, he⟩ := hm
      have he' : Set_.max_ bounds =
          Set_.min_ (eventsCreated (pendingRequestsBetween codec
          st.sched.pendingm (interpretParams st.nodes).client id1)) := he.symm
      rw [he']
      by_cases hne1 :
          (eventsCreated (pendingRequestsBetween codec st.sched.pendingm
          (interpretParams st.nodes).client id1)).Nonempty
      · obtain ⟨hm1, -⟩ := Set_.min_mem_and_le _ hne1
        obtain ⟨evt1, hevt1, hc1⟩ := (ex_mem_eventsCreated _ _).1 hm1
        rw [← hc1]
        exact (ex_pending_request crypto (addr := addr) codec cparams st h2 ⟨hcs.1, hcs.2.1⟩
            id1 evt1 hevt1).2.2.1
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne1, ex_min_empty]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, ex_max_empty]; omega
  have hlow : st.sched.time ≤ Set_.max_ bounds + st.sched.delay + 1 := by
    simp only [AbstractClient.allSendsDelivered_iff, not_forall,
      not_not] at hdel
    obtain ⟨id, ⟨hidl, hids⟩, hrr⟩ := hdel
    rw [interpretNodes_getElem!] at hids hrr
    have hidl' : id < st.nodes.length := by
      simpa [ProofBuilder.interpretNodes] using hidl
    have hids' : st.nodes[id]!.isSome = true := by simpa using hids
    have hrr' : st.nodes[id]!.get!.recvreq.isNone = true := by
      rcases hn : st.nodes[id]! with _ | n
      · simp [hn] at hids'
      · simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
            at hrr ⊢
        exact hrr
    have hl := hlive id ⟨hcs.1, hcs.2.1, hidl', hids', hcs.2.2⟩
    have hcard : (pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client id).card > 0 := by
      rcases hl with hl | hl
      · exact hl
      · simp [Option.isNone_iff_eq_none] at hrr'; simp [hrr'] at hl
    obtain ⟨evt, hevt⟩ := Finset.card_pos.1 hcard
    have hne1 : (eventsCreated (pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client id)).Nonempty :=
      ⟨evt.created, (ex_mem_eventsCreated _ _).2 ⟨evt, hevt, rfl⟩⟩
    obtain ⟨hm0, -⟩ := Set_.min_mem_and_le _ hne1
    obtain ⟨evt0, hevt0, hc0⟩ := (ex_mem_eventsCreated _ _).1 hm0
    obtain ⟨-, hd0, -, ht0⟩ :=
      ex_pending_request crypto (addr := addr) codec cparams st h2 ⟨hcs.1, hcs.2.1⟩
      id evt0 hevt0
    have ht := ht0 (by rw [hd0]; exact hidl')
    have hinb :
        Set_.min_ (eventsCreated (pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client id)) ∈ bounds := by
      rw [hbounds]
      simp only [clientPendingRequestBounds, Finset.mem_image,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨id, ⟨hidl', hids', hrr'⟩, rfl⟩
    have := (ex_max_mem bounds ⟨_, hinb⟩).2 _ hinb
    rw [hc0] at ht
    exact le_trans ht (Nat.add_le_add_right (Nat.add_le_add_right this _) _)
  exact ⟨hlow, Nat.add_le_add_right (Nat.add_le_add_right hup _) _⟩

theorem ex_verify_presig {Nonce : Type} (crypto : Cryptosystem Nonce)
    {Node : Type} (nodes : List (Option Node))
    (signed : Finset EnumeratedNetwork.Envelope) (src : Nat) (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (hp : EnumeratedNetwork.presigsMessages presigs = [msg])
    (hs : ({ src := src, msg := msg } : EnumeratedNetwork.Envelope) ∈ signed) :
    (EnumeratedNetwork.signMessages crypto presigs src).length = 1 ∧
    EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes nodes) signed src msg
      (EnumeratedNetwork.signMessages crypto presigs src)[0]! () = true := by
  have hl : presigs.length = 1 := by
    have := congrArg List.length hp
    simpa [EnumeratedNetwork.presigsMessages] using this
  have h0 : presigs[0].1 = msg := by
    have h :=
        List.getElem_of_eq hp (i := 0) (by simp [EnumeratedNetwork.presigsMessages, hl])
    simpa [EnumeratedNetwork.presigsMessages] using h
  have hsig0 : (EnumeratedNetwork.signMessages crypto presigs src)[0]! =
      crypto.sig (src, presigs[0].1, presigs[0].2) := by
    rw [getElem!_pos _ 0 (by simp [EnumeratedNetwork.signMessages, hl])]
    simp [EnumeratedNetwork.signMessages]
  refine ⟨by simp [EnumeratedNetwork.signMessages, hl], ?_⟩
  rw [hsig0, h0]
  simp only [EnumeratedNetwork.verify, EnumeratedNetwork.ValidSig]
  exact decide_eq_true ⟨⟨presigs[0].2, rfl⟩, fun _ => hs⟩

theorem on_receive_request {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID)
    (mevt : EnumeratedNetwork.MessageEvent) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (h4 :
      let params := interpretParams st.nodes
      params.client < st.nodes.length ∧ st.nodes[params.client]!.isSome = true)
    (h5 : st.nodes[id]!.get!.recvreq.isNone = true)
    (h6 : st.sched.stable = true)
    (h7 :
      let params := interpretParams st.nodes
      mevt ∈ pendingRequestsBetween codec st.sched.pendingm params.client id)
    (h8 : SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF mevt) st tr) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    st'.nodes[id]!.get!.recvreq.isSome = true := by
  intro st'
  simp only [pendingRequestsBetween, Finset.mem_filter] at h7
  obtain ⟨hm, hs, hd, -, hr⟩ := h7
  have hcpr := (h2.2.2.2.2.2 h4).2.2 mevt ⟨hm, hs⟩
  obtain ⟨-, hcm⟩ := hcpr
  rcases hdec : codec.dec mevt.msg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩ <;>
    simp only [hdec] at hr hcm
  obtain ⟨hsigs, hsig, -, -⟩ := hcm
  have hf := h8 hm
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hf.elim
  rcases l with _ | _ | ⟨created, src, msg, presigs⟩
  · exact hf.elim
  · exact hf.elim
  obtain ⟨hdest, -, hsrc, hmsg, hpre⟩ := hf
  subst hdest hsrc hmsg
  subst hd
  have hok : EnumeratedNetwork.TransitionOk st (.local_ mevt.dest ctx
      (.message created mevt.src mevt.msg presigs)) := ⟨h3.1, h3.2, trivial⟩
  simp only [st']
  rw [nextState_local_node crypto (addr := addr) codec st _ ctx _ hok]
  have hpre' : EnumeratedNetwork.presigsMessages presigs = [mevt.msg] := hpre.trans hsigs
  obtain ⟨hl1, hv⟩ :=
    ex_verify_presig crypto st.nodes st.sched.signed mevt.src mevt.msg presigs
    hpre' hsig
  have hcl : st.nodes[mevt.dest]!.get!.params.client = mevt.src := by
    rw [hs]
    exact (h2.2.1 mevt.dest h3).1
  have hnm := (h2.2.1 mevt.dest h3).named
  have hlt : mevt.src < (EnumeratedNetwork.honestNodes st.nodes).length := by
    rw [← hcl, ← hnm.2.1]; exact hnm.2.2.2
  rw [hnm.procedures]
  simp only [ClientImplementation.handleHelper, EnumeratedNetwork.transitionEvent,
    hdec, hl1, ne_eq,
    not_true_eq_false, ↓reduceIte, EnumeratedNetwork.nodeProcedures, hcl,
    EnumeratedNetwork.nodeVerify_of_lt crypto _ _ hlt, hv, Bool.not_true,
    Bool.false_eq_true]
  split <;> simp_all

theorem ex_new_pending_created {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (mevt : EnumeratedNetwork.MessageEvent) (h : mevt ∈
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      tr).sched.pendingm) :
    mevt ∈ st.sched.pendingm ∨ mevt.created = st.sched.time := by
  rcases (nextState_new crypto (addr := addr) codec st tr).1 mevt
      h with h | ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩
  · exact Or.inl h
  · exact Or.inr rfl

theorem ex_eventsCreated_step (E E' : Finset Nat) (t : Nat) (h1 : E ⊆ E')
    (h2 : ∀ x ∈ E', x ∈ E ∨ x = t) : E = E' ∨ E ∪ {t} = E' := by
  by_cases ht : t ∈ E'
  · right
    apply Finset.Subset.antisymm
    · exact Finset.union_subset h1 (by simpa using ht)
    · intro x hx
      rcases h2 x hx with h | h
      · exact Finset.mem_union_left _ h
      · simp [h]
  · left
    apply Finset.Subset.antisymm h1
    intro x hx
    rcases h2 x hx with h | h
    · exact h
    · subst h; exact absurd hx ht

theorem new_request_created_time {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID) :
    let params := interpretParams st.nodes
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    let evts := pendingRequestsBetween codec st.sched.pendingm params.client id
    let evts' :=
      pendingRequestsBetween codec st'.sched.pendingm params.client id

    evts ⊆ evts'
    →
    (eventsCreated evts = eventsCreated evts') ∨
      (eventsCreated evts ∪ {st.sched.time} = eventsCreated evts') := by
  intro params st' evts evts' hsub
  apply ex_eventsCreated_step
  · exact Finset.image_subset_image hsub
  · intro x hx
    simp only [eventsCreated, Finset.mem_image] at hx ⊢
    obtain ⟨evt, he, rfl⟩ := hx
    have he' := he
    simp only [evts', pendingRequestsBetween, Finset.mem_filter] at he'
    rcases ex_new_pending_created crypto (addr := addr) codec st tr evt he'.1 with h | h
    · left
      refine ⟨evt, ?_, rfl⟩
      simp only [evts, pendingRequestsBetween, Finset.mem_filter]
      exact ⟨h, he'.2⟩
    · right; exact h

theorem ex_schedHandle_pending {Argument Nonce : Type}
    (sched : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition Argument Nonce) (e : EnumeratedNetwork.MessageEvent)
    (h1 : e ∈ sched.pendingm)
    (h2 : e ∉ (EnumeratedNetwork.schedHandle sched tr).pendingm) :
    SimpleNetwork.Fair (Node := Unit) (.messageF e) ⟨sched, []⟩ tr := by
  intro _
  unfold EnumeratedNetwork.schedHandle at h2
  split at h2
  · simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at h2
    obtain rfl := h2 h1
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split_ifs at h2 <;> exact absurd h1 h2
  · exact absurd h1 h2

theorem ex_pending_removed_fair {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (e : EnumeratedNetwork.MessageEvent)
    (h1 : e ∈ st.sched.pendingm) (h2 : e ∉
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      tr).sched.pendingm) : SimpleNetwork.Fair (.messageF e) st tr := by
  have key : e ∉ (EnumeratedNetwork.schedHandle st.sched tr).pendingm := by
    intro hm; apply h2
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> (unfold EnumeratedNetwork.nextState; split_ifs <;> exact h1)
    · by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
      · rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
        simp only
        rw [(schedTransmit_eq _ _ _ _).2.2.2.2.2]
        exact Finset.mem_union_left _ hm
      · unfold EnumeratedNetwork.nextState
        simp only [hok, not_false_eq_true, ↓reduceDIte]
        rcases l with _ | _ | _
        · exact h1
        · exact hm
        · exact hm
  have := ex_schedHandle_pending st.sched tr e h1 key
  intro _
  exact this h1

theorem ex_nextState_delay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      tr).sched.delay = st.sched.delay := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · cases g <;> (unfold EnumeratedNetwork.nextState; split_ifs <;> rfl)
  · by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
    · rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
      simp only
      rw [(schedTransmit_eq _ _ _ _).2.1, (schedHandle_eq _ _).2.1]
    · unfold EnumeratedNetwork.nextState
      simp only [hok, not_false_eq_true, ↓reduceDIte]
      rcases l with _ | _ | _
      · rfl
      · exact (schedHandle_eq _ _).2.1
      · exact (schedHandle_eq _ _).2.1

theorem ex_interpretDeadline_some
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State)
    (h : (interpretDeadline codec cparams st).isSome = true) :
    st.sched.stable = true ∧
    ¬ AbstractClient.AllSendsDelivered
      (ProofBuilder.interpretNodes interpretNode codec cparams st) ∧
    (interpretSend st.nodes).isSome = true ∧
    AllRequestsLive codec st.nodes st.sched.pendingm ∧
    (interpretDeadline codec cparams st).get! =
      Set_.max_ (clientPendingRequestBounds codec st.nodes st.sched.pendingm) +
        st.sched.delay + 1 := by
  have hd := h
  unfold interpretDeadline at hd
  by_cases hstab : st.sched.stable = true
  swap
  · simp [hstab] at hd
  by_cases hdel : AbstractClient.AllSendsDelivered
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
  · simp [hdel] at hd
  by_cases hsend : (interpretSend st.nodes).isSome = true
  swap
  · simp [hstab, hdel, hsend] at hd
  by_cases hlive : AllRequestsLive codec st.nodes st.sched.pendingm
  swap
  · simp [hstab, hdel, hsend, hlive] at hd
  refine ⟨hstab, hdel, hsend, hlive, ?_⟩
  unfold interpretDeadline
  simp only [hstab, hdel, hsend, hlive, not_true_eq_false, ↓reduceIte,
      Option.get!_some]

theorem ex_interpretSend_some (nodes : List (Option ClientImplementation.Node))
    (h : (interpretSend nodes).isSome = true) :
    (interpretParams nodes).client < nodes.length ∧
    nodes[(interpretParams nodes).client]!.isSome = true ∧
    nodes[(interpretParams nodes).client]!.get!.sendreqval.isSome = true := by
  simp only [interpretSend] at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, h⟩
  · simp at h

theorem deadline_decreases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (interpretDeadline codec cparams st).isSome = true) (h4 :
      let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
      (interpretDeadline codec cparams st').isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    (interpretDeadline codec cparams st').get! ≤
      (interpretDeadline codec cparams st).get! := by
  intro st'
  obtain ⟨hstab, -, hsend, hlive, hval⟩ :=
      ex_interpretDeadline_some codec cparams st h3
  obtain ⟨-, -, -, -, hval'⟩ := ex_interpretDeadline_some codec cparams st' h4
  rw [hval, hval', ex_nextState_delay crypto (addr := addr) codec st tr]
  apply Nat.add_le_add_right; apply Nat.add_le_add_right
  have hcs := ex_interpretSend_some st.nodes hsend
  obtain ⟨hlen, -, hsome, -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hip : interpretParams st'.nodes = interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st tr
  by_cases hne' :
      (clientPendingRequestBounds codec st'.nodes st'.sched.pendingm).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne', ex_max_empty];
        exact Nat.zero_le _
  obtain ⟨hm', -⟩ := ex_max_mem _ hne'
  have hm'' := hm'
  simp only [clientPendingRequestBounds, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hm''
  obtain ⟨id, ⟨hidl', hids', hrr'⟩, he⟩ := hm''
  have he' : Set_.max_
      (clientPendingRequestBounds codec st'.nodes st'.sched.pendingm) =
      Set_.min_ (eventsCreated (pendingRequestsBetween codec st'.sched.pendingm
        (interpretParams st'.nodes).client id)) := he.symm
  rw [he', hip]
  have hidl : id < st.nodes.length := by rw [← hlen]; exact hidl'
  have hids : st.nodes[id]!.isSome = true := by rw [← hsome]; exact hids'
  have hrr : st.nodes[id]!.get!.recvreq.isNone = true := by
    by_contra hc
    have hc' : st.nodes[id]!.get!.recvreq.isSome = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hc
    have := (nextState_keep (addr := addr) crypto codec st tr id).2.2 hc'
    rw [this] at hrr'
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hrr' hc'
    exact hc' hrr'
  set evts := pendingRequestsBetween codec st.sched.pendingm
    (interpretParams st.nodes).client id
    with hevts
  set evts' := pendingRequestsBetween codec st'.sched.pendingm
    (interpretParams st.nodes).client id with hevts'
  have hsub : evts ⊆ evts' := by
    intro evt hevt
    have hevt0 := hevt
    simp only [hevts, pendingRequestsBetween, Finset.mem_filter] at hevt0
    by_contra hn
    have hn' : evt ∉ st'.sched.pendingm := by
      intro hin; apply hn
      simp only [hevts', pendingRequestsBetween, Finset.mem_filter]
      exact ⟨hin, hevt0.2⟩
    have hfair := ex_pending_removed_fair crypto (addr := addr) codec st tr evt hevt0.1 hn'
    have :=
      on_receive_request crypto (addr := addr) codec cparams st tr id evt h1 h2 ⟨hidl, hids⟩
      ⟨hcs.1, hcs.2.1⟩ hrr hstab hevt hfair
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hrr' this
    exact this hrr'
  have hcard : evts.card > 0 := by
    rcases hlive id ⟨hcs.1, hcs.2.1, hidl, hids, hcs.2.2⟩ with h | h
    · exact h
    · simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
          at hrr h; exact absurd hrr h
  obtain ⟨evt, hevt⟩ := Finset.card_pos.1 hcard
  have hneE : (eventsCreated evts).Nonempty :=
    ⟨evt.created, (ex_mem_eventsCreated _ _).2 ⟨evt, hevt, rfl⟩⟩
  have hmin : Set_.min_ (eventsCreated evts') =
      Set_.min_ (eventsCreated evts) := by
    rcases new_request_created_time crypto (addr := addr) codec cparams st tr id
        hsub with h | h
    · rw [h]
    · rw [← h]
      apply Set_.min_with_upper_bound _ _ (Finset.card_pos.2 hneE)
      obtain ⟨hmx, -⟩ := ex_max_mem _ hneE
      obtain ⟨evt1, hevt1, hc1⟩ := (ex_mem_eventsCreated _ _).1 hmx
      rw [← hc1]
      exact (ex_pending_request crypto (addr := addr) codec cparams st h2 ⟨hcs.1, hcs.2.1⟩ id
          evt1 hevt1).2.2.1
  rw [hmin]
  have hinb : Set_.min_ (eventsCreated evts) ∈
      clientPendingRequestBounds codec st.nodes st.sched.pendingm := by
    simp only [clientPendingRequestBounds, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨id, ⟨hidl, hids, hrr⟩, rfl⟩
  exact (ex_max_mem _ ⟨_, hinb⟩).2 _ hinb

theorem sendRequest_on_timeout {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : st.sched.stable = true) (h5 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let ftr := NetworkAbstraction.filterTransition st tr
      let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
          (AbstractClient.ExtraTransition Private) :=
        { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
      let pcall := privateCall crypto codec
      let asp := AbstractClient.proxy pcall crypto ast
      AbstractClient.TimeoutSendOk asp atr) :
    let params := interpretParams st.nodes
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    (pendingRequestsBetween codec st'.sched.pendingm params.client id).card >
      0 := by
  intro params st'
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp
        only [AbstractClient.TimeoutSendOk, NetworkAbstraction.filterTransition]
        at h5
    split_ifs at h5 <;> exact h5.elim
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          ClientAPI.Context Nonce) =
      .local_ dest ctx l := by
    simp [NetworkAbstraction.filterTransition]
  rcases l with _ | ⟨ltime⟩ | _ <;>
    simp only [AbstractClient.TimeoutSendOk, hf] at h5
  obtain ⟨hlt, -, hdest, hsend, hct, hrecv, hdur⟩ := h5
  simp only [AbstractClient.proxy_old, ProofBuilder.interpretStateExtra,
    interpretExtra] at hlt hdest hsend hct hrecv hdur
  have hcs := ex_interpretSend_some st.nodes hsend
  set client := (interpretParams st.nodes).client with hclient
  subst hdest
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ client ctx (.timeout ltime) :
      EnumeratedNetwork.Transition ClientAPI.Context Nonce) :=
    ⟨hcs.1, hcs.2.1, hlt⟩
  have hni := h2.2.1 client ⟨hcs.1, hcs.2.1⟩
  have hnm := hni.named
  obtain ⟨-, hdu, hsz, -⟩ := hni
  have htimer : interpretTimer st.nodes = some (⟨st.nodes[client]!.get!.time,
      st.nodes[client]!.get!.sent⟩ : AbstractClient.Timer) := by
    simp only [interpretTimer, ← hclient, hcs.1, hcs.2.1, and_self, ↓reduceIte]
  have hcert : st.nodes[client]!.get!.cert = none := by
    simp only [interpretReceive, ← hclient, hcs.1, hcs.2.1, and_self,
        ↓reduceIte] at hrecv
    split_ifs at hrecv with hc
    · simp at hrecv
    · simpa using hc
  simp only [htimer, Option.get!_some] at hdur
  rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if client ∈ st.sched.donet then st.sched.donet.get! client else 0)
        st.nodes[client]!.get!
      ctx
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ client ctx (.timeout ltime))) hnm with
    ⟨_, -, hno⟩
        | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨etime, he, -, hlt2, -, hr⟩ | ⟨etime, he, -, hn, -⟩ |
    ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩
  · have := hno ltime rfl
    exact absurd hcs.2.2 (by rw [this]; simp)
  · cases he
  · cases he
  · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq] at he
    subst he
    have hid :
        id < st.nodes[client]!.get!.params.size := by rw [hsz]; exact h3.1
    let msg := codec.enc (.request st.nodes[client]!.get!.sendreqval.get!)
    have htx : (⟨st.nodes[client]!.get!.params.dir.address! id, msg, [msg]⟩ :
        EnumeratedNetwork.Transmission) ∈
        (ClientImplementation.handleHelper codec st.nodes[client]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if client ∈
                  st.sched.donet then st.sched.donet.get! client
                    else 0)).atNodes
              st.nodes[client]!.get!.params.dir,
            env := ∅, ctx := ctx,
            evt := EnumeratedNetwork.transitionEvent crypto
              (.local_ client ctx (.timeout ltime)) }).2 := by
      rw [hr]
      simp only [Dafny.Set.mem_ofFn]
      exact ⟨id, hid, rfl⟩
    have hp := (nextState_sealed crypto (addr := addr) codec st client ctx _ hok _ htx).2 h4
      id (EnumeratedNetwork.resolve_address! crypto _ _ hnm.1.symm hid)
    apply Finset.card_pos.2
    refine ⟨⟨st.sched.time, id, client, msg, [msg]⟩, ?_⟩
    simp only [pendingRequestsBetween, Finset.mem_filter]
    refine ⟨hp, ?_⟩
    simp [msg, dec_enc codec h1]
  · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq] at he
    subst he
    exact absurd ⟨by rw [hdu]; exact hdur, hcert⟩ hn
  · cases he
  · cases he

theorem ex_interpretDeadline_congr
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s1 s2 : ClientNetwork.State)
    (hn : s1.nodes = s2.nodes) (hs : s1.sched.stable = s2.sched.stable)
    (hd : s1.sched.delay = s2.sched.delay)
    (hp : ∀ id, id < s1.nodes.length → s1.nodes[id]!.isSome = true →
      pendingRequestsBetween codec s1.sched.pendingm
        (interpretParams s1.nodes).client id =
        pendingRequestsBetween codec s2.sched.pendingm
          (interpretParams s1.nodes).client id) :
    interpretDeadline codec cparams s1 =
      interpretDeadline codec cparams s2 := by
  have hA : AllRequestsLive codec s1.nodes s1.sched.pendingm ↔
      AllRequestsLive codec s2.nodes s2.sched.pendingm := by
    simp only [AllRequestsLive, RequestLive, ← hn]
    refine forall_congr' (fun id => imp_congr_right (fun h => ?_))
    rw [hp id h.2.2.1 h.2.2.2.1]
  have hB : clientPendingRequestBounds codec s1.nodes s1.sched.pendingm =
      clientPendingRequestBounds codec s2.nodes s2.sched.pendingm := by
    simp only [clientPendingRequestBounds, ← hn]
    apply Finset.image_congr
    intro id hid
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hid
    simp only [hp id hid.1 hid.2.1]
  have hI := interpretNodes_nodes codec cparams s1 s2 hn
  unfold interpretDeadline
  simp only [hI, hB, hs, hd, ← hn]
  by_cases h : AllRequestsLive codec s1.nodes s1.sched.pendingm
  · have h' := hA.1 h; rw [← hn] at h'; simp only [h, h']
  · have h' : ¬ AllRequestsLive codec s1.nodes s2.sched.pendingm := by
      rw [hn]; exact fun hh => h (hA.2 hh)
    simp only [h, h']

theorem ex_next_extra_global {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (g : EnumeratedNetwork.GlobalTransition) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
      { base := NetworkAbstraction.filterTransition st (.global g),
        abs := interpretTransition crypto addr codec cparams st (.global g) }
    (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra = ast.extra := by
  intro ast atr
  have hf : ∃ g', atr.base = .global g' := by
    simp only [atr, NetworkAbstraction.filterTransition]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ := hf
  simp only [ProofBuilder.next, hg']
  split_ifs <;> cases g' <;> simp [AbstractClient.nextBase, hg']

theorem ex_nextNodes_set {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (ast : AbstractClient.State Private)
    (atr : AbstractNetwork.Transition ClientAPI.Context Nonce
      (AbstractClient.ExtraTransition Private))
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : atr.base = .local_ dest ctx l)
    (hd : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) :
    ProofBuilder.nextNodes
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
        atr = ast.nodes.set dest
        (some (AbstractClient.nextNodeLocal (privateCall crypto codec) crypto
        codec (AbstractClient.proxy (privateCall crypto codec) crypto ast) atr
        ast.nodes[dest]!.get!)) := by
  apply List.ext_getElem
  · simp [ProofBuilder.nextNodes]
  · intro i h1 h2
    have hi' :
        i < ast.nodes.length := by simpa [ProofBuilder.nextNodes] using h1
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, List.getElem_set]
    simp only [AbstractClient.nextNode, hb]
    by_cases hi : dest = i
    · subst hi
      simp only [↓reduceIte]
      rw [getElem!_pos _ dest hd.1] at hd ⊢
      rcases hn : ast.nodes[dest] with _ | n
      · rw [hn] at hd; simp at hd
      · simp
    · simp only [hi, ↓reduceIte, Ne.symm hi]
      rcases ast.nodes[i] with _ | n <;> simp

theorem ex_next_extra_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
      { base := NetworkAbstraction.filterTransition st (.local_ dest ctx l),
        abs := interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l) }
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
    (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec)
          ast atr).extra =
      if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
        AbstractClient.nextExtra ((privateCall crypto) codec) crypto codec
          (AbstractClient.proxy (privateCall crypto codec) crypto ast) atr
          (AbstractClient.summarize ast'.nodes)
      else ast.extra := by
  have hft : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          ClientAPI.Context Nonce) =
      .local_ dest ctx l := by
    simp [NetworkAbstraction.filterTransition]
  simp only [hft]
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  set atr : AbstractNetwork.Transition ClientAPI.Context Nonce
      (AbstractClient.ExtraTransition Private) :=
    { base := .local_ dest ctx l,
      abs := interpretTransition crypto addr codec cparams st
        (.local_ dest ctx l) } with hatr
  set ast' :=
    ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode
    (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)) with hast'
  have hf : atr.base = .local_ dest ctx l := rfl
  have hlen : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  have hsome : ast.nodes[dest]!.isSome = st.nodes[dest]!.isSome := by
    simp only [ast, ProofBuilder.interpretStateExtra, interpretNodes_getElem!]
    cases st.nodes[dest]! <;> rfl
  have hnodes :=
      reachable_node_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
  simp only [ProofBuilder.next, hft, Bool.false_eq_true, false_and, ↓reduceIte]
      at hnodes
  simp only [ProofBuilder.next, hf, Bool.false_eq_true, false_and, ↓reduceIte]
  simp only [AbstractClient.nextBase_old, hf, hlen, hsome]
  split_ifs with hp
  · have hn' : ast'.nodes = ProofBuilder.nextNodes
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec)
        ast atr := hnodes
    rw [hn', ex_nextNodes_set crypto codec ast atr dest ctx l hf
        ⟨hlen ▸ hp.1, hsome ▸ hp.2⟩]
  · rfl

theorem ex_nextState_local_stable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)).sched.stable = st.sched.stable := by
  by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
  · rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
    simp only
    rw [(schedTransmit_eq _ _ _ _).1, (schedHandle_eq _ _).1]
  · unfold EnumeratedNetwork.nextState
    simp only [hok, not_false_eq_true, ↓reduceDIte]
    rcases l with _ | _ | _
    · rfl
    · exact (schedHandle_eq _ _).1
    · exact (schedHandle_eq _ _).1

theorem ex_valid_deadline_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h : (interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
      addr (ClientImplementation.program.handle codec) st
        (.local_ dest ctx l))).isSome = true) : AbstractClient.ValidNextDeadline
      (AbstractClient.proxy (privateCall crypto codec) crypto
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st))
      (interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
        addr (ClientImplementation.program.handle codec) st
          (.local_ dest ctx l))).get! := by
  have hinv' :=
      reachable_invar crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
  have hv := valid_deadline crypto (addr := addr) codec cparams _ h1 hinv' h
  have ht :=
    (nextState_time (addr := addr) crypto (ClientImplementation.program.handle codec) st
    (.local_ dest ctx l)).2 trivial
  have hd := ex_nextState_delay (addr := addr) crypto codec st (.local_ dest ctx l)
  simp only [AbstractClient.ValidNextDeadline, AbstractClient.proxy_old,
    ProofBuilder.interpretStateExtra] at hv ⊢
  rw [ht, hd] at hv
  exact hv

theorem ex_allSendsDelivered_iff
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s : ClientNetwork.State) : AbstractClient.AllSendsDelivered
        (ProofBuilder.interpretNodes interpretNode codec cparams s) ↔
      ∀ id, id < s.nodes.length → s.nodes[id]!.isSome = true →
        s.nodes[id]!.get!.recvreq.isSome = true := by
  simp only [AbstractClient.allSendsDelivered_iff, interpretNodes_getElem!]
  have hl : (ProofBuilder.interpretNodes interpretNode codec cparams s).length =
      s.nodes.length := by simp [ProofBuilder.interpretNodes]
  rw [hl]
  refine forall_congr' (fun id => ?_)
  rcases s.nodes[id]! with _ | n
  · simp
  · simp [interpretNodeHelper, Option.isNone_iff_eq_none,
        Option.isSome_iff_ne_none]

theorem ex_interpretDeadline_isSome
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State)
    (hstab : st.sched.stable = true) (hdel : ¬ AbstractClient.AllSendsDelivered
      (ProofBuilder.interpretNodes interpretNode codec cparams st))
    (hsend : (interpretSend st.nodes).isSome = true)
    (hlive : AllRequestsLive codec st.nodes st.sched.pendingm) :
    (interpretDeadline codec cparams st).isSome = true := by
  unfold interpretDeadline
  simp only [hstab, hdel, hsend, hlive, not_true_eq_false, ↓reduceIte,
      Option.isSome_some]

theorem ex_interpretSend_keep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h : (interpretSend st.nodes).isSome = true) : interpretSend
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      tr).nodes = interpretSend st.nodes := by
  have hcs := ex_interpretSend_some st.nodes h
  obtain ⟨hlen, -, hsome, -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hip := interpretParams_next (addr := addr) crypto codec st tr
  have hk :=
      (nextState_keep (addr := addr) crypto codec st tr (interpretParams st.nodes).client).1
      hcs.2.2
  simp only [interpretSend, hip, hlen, hsome, hcs.1, hcs.2.1, and_self,
      ↓reduceIte, hk]

theorem ex_allRequestsLive_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hstab : st.sched.stable = true)
    (hsend : (interpretSend st.nodes).isSome = true)
    (hlive : AllRequestsLive codec st.nodes st.sched.pendingm) :
    AllRequestsLive codec
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
          tr).nodes
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr).sched.pendingm := by
  set st' :=
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    with hst'
  have hcs := ex_interpretSend_some st.nodes hsend
  obtain ⟨hlen, -, hsome, -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hip : interpretParams st'.nodes = interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st tr
  intro id hpre
  simp only [hip] at hpre ⊢
  obtain ⟨-, -, hid', hids', -⟩ := hpre
  have hid : id < st.nodes.length := by rw [← hlen]; exact hid'
  have hids : st.nodes[id]!.isSome = true := by rw [← hsome]; exact hids'
  by_cases hrr : st.nodes[id]!.get!.recvreq.isSome = true
  · right
    rw [(nextState_keep crypto (addr := addr) codec st tr id).2.2 hrr]; exact hrr
  have hrr' : st.nodes[id]!.get!.recvreq.isNone = true := by
    simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hrr
  have hcard : (pendingRequestsBetween codec st.sched.pendingm
      (interpretParams st.nodes).client id).card > 0 := by
    rcases hlive id ⟨hcs.1, hcs.2.1, hid, hids, hcs.2.2⟩ with h | h
    · exact h
    · exact absurd h hrr
  by_cases hc' : (pendingRequestsBetween codec st'.sched.pendingm
      (interpretParams st.nodes).client id).card > 0
  · left; exact hc'
  right
  obtain ⟨evt, hevt⟩ := Finset.card_pos.1 hcard
  have hevt0 := hevt
  simp only [pendingRequestsBetween, Finset.mem_filter] at hevt0
  have hn' : evt ∉ st'.sched.pendingm := by
    intro hin; apply hc'
    apply Finset.card_pos.2
    refine ⟨evt, ?_⟩
    simp only [pendingRequestsBetween, Finset.mem_filter]
    exact ⟨hin, hevt0.2⟩
  have hfair := ex_pending_removed_fair crypto (addr := addr) codec st tr evt hevt0.1 hn'
  exact on_receive_request crypto (addr := addr) codec cparams st tr id evt h1 h2 ⟨hid, hids⟩
    ⟨hcs.1, hcs.2.1⟩ hrr' hstab hevt hfair

theorem ex_send_new {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (atr : AbstractClient.Transition Private Nonce)
    (hb : atr.base = .local_ dest ctx l) (h2 : Invar crypto addr codec cparams st)
    (h : (interpretSend
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)).nodes).isSome = true) : AbstractClient.RequestSendOk
        (AbstractClient.proxy (privateCall crypto codec) crypto
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st))
        atr ∨ (interpretSend st.nodes).isSome = true := by
  by_cases hs : (interpretSend st.nodes).isSome = true
  · exact Or.inr hs
  left
  set st' :=
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
    (.local_ dest ctx l) with hst'
  have hcs' := ex_interpretSend_some st'.nodes h
  obtain ⟨hlen, -, hsome, -⟩ :=
      nextState_basic crypto (addr := addr) codec st (.local_ dest ctx l)
  have hip : interpretParams st'.nodes = interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st _
  rw [hip] at hcs'
  set client := (interpretParams st.nodes).client with hclient
  have hc : client < st.nodes.length := by rw [← hlen]; exact hcs'.1
  have hcp : st.nodes[client]!.isSome = true := by rw [← hsome]; exact hcs'.2.1
  have hsnone : st.nodes[client]!.get!.sendreqval = none := by
    simp only [interpretSend, ← hclient, hc, hcp, and_self, ↓reduceIte] at hs
    simpa using hs
  rcases client_nextState_cases crypto (addr := addr) codec st (.local_ dest ctx l) with
    ⟨hn, -, -⟩ | ⟨d, c, l', heq, hok, hst⟩
  · have : st'.nodes = st.nodes := hn
    rw [this, hsnone] at hcs'
    simp at hcs'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hni := h2.2.1 dest ⟨hok.1, hok.2.1⟩
  by_cases hd : dest = client
  swap
  · have : st'.nodes[client]! = st.nodes[client]! := by
      simp only [hst', hst, getElem!_set_eq]; simp [hd]
    rw [this, hsnone] at hcs'
    simp at hcs'
  subst hd
  have hnode := nextState_local_node (addr := addr) crypto codec st _ ctx l hok
  have hx : st'.nodes[client]!.get!.sendreqval.isSome = true := hcs'.2.2
  rw [hst', hnode] at hx
  rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if (interpretParams st.nodes).client ∈ st.sched.donet then
        st.sched.donet.get! (interpretParams st.nodes).client else 0)
      st.nodes[(interpretParams st.nodes).client]!.get! ctx
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ (interpretParams st.nodes).client ctx l)) hni.named with
    ⟨_, hr, -⟩
        | ⟨_, val, he, hi, -, -, -⟩ | ⟨_, _, -, -, -, hr⟩ | ⟨_, -, hsr, -⟩ |
    ⟨_, -, hsr, -⟩
        | ⟨_, _, _, -, -, -, -, hr⟩ | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, hr⟩
  · rw [hr]
        at hx; dsimp only at hx; rw [hsnone] at hx; exact absurd hx (by simp)
  · have hl : l = .interrupt := by
      rcases l with _ | _ | _
      · rfl
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp [EnumeratedNetwork.transitionEvent] at he
    subst hl
    simp only [AbstractClient.RequestSendOk, hb, AbstractClient.proxy_old,
      ProofBuilder.interpretStateExtra, interpretExtra, hi]
    refine ⟨?_, rfl, ?_, trivial⟩
    · have hl2 :
          (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
          st.nodes.length := by simp [ProofBuilder.interpretNodes]
      simp only [interpretNodes_getElem!, hl2]
      cases hx : st.nodes[(interpretParams st.nodes).client]! with
      | none => rw [hx] at hcp; simp at hcp
      | some _ => simp; exact hc
    · simpa using hs
  · rw [hr]
        at hx; dsimp only at hx; rw [hsnone] at hx; exact absurd hx (by simp)
  · rw [hsnone] at hsr; simp at hsr
  · rw [hsnone] at hsr; simp at hsr
  · rw [hr]
        at hx; dsimp only at hx; rw [hsnone] at hx; exact absurd hx (by simp)
  · rw [hr]
        at hx; dsimp only at hx; rw [hsnone] at hx; exact absurd hx (by simp)

theorem ex_nextState_global {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (g : EnumeratedNetwork.GlobalTransition) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.global g : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    st'.nodes = st.nodes ∧ st'.sched.pendingm = st.sched.pendingm ∧
      (g = .stabilize → st'.sched.stable = true) ∧
      (g ≠ .stabilize → st'.sched.stable = st.sched.stable) := by
  intro st'
  cases g
  · have hok : EnumeratedNetwork.TransitionOk st
        (.global .stabilize : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :=
          fun h => h.elim
    simp only [st']; unfold EnumeratedNetwork.nextState; simp [hok]
  · simp only [st']; unfold EnumeratedNetwork.nextState; split_ifs <;> simp
  · have hok : EnumeratedNetwork.TransitionOk st
        (.global .noop : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :=
          fun h => h.elim
    simp only [st']; unfold EnumeratedNetwork.nextState; simp [hok]

theorem ex_nextExtra_sdeadline {Private Message Nonce : Type}
    (pcall : Codec.Bytes Message → AbstractClient.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary) (dest : Nat) (ctx : ClientAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h : tr.base = .local_ dest ctx l) :
    (AbstractClient.nextExtra (pcall codec) crypto codec sp tr xz').sdeadline =
      AbstractClient.nextDeadline sp tr xz' := by
  simp [AbstractClient.nextExtra, h]

theorem ex_nextDeadline_eq {Private Nonce : Type}
    (sp : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary)
    (D' : Option Time) (hG : tr.abs.sdeadline = D')
    (hA : ¬ sp.stable = true → D' = none)
    (hB : xz'.sdelivered = true → D' = none)
    (hC : sp.stable = true → ¬ xz'.sdelivered = true →
      sp.extra.sdeadline.isSome = true →
      D'.isSome = true ∧ D'.get! ≤ sp.extra.sdeadline.get!)
    (hD : sp.stable = true → ¬ xz'.sdelivered = true →
      AbstractClient.TimeoutSendOk sp tr → D'.isSome = true)
    (hE : D'.isSome = true → AbstractClient.RequestSendOk sp tr ∨
        sp.extra.send.isSome = true)
    (hF : D'.isSome = true → AbstractClient.ValidNextDeadline sp D'.get!) :
    AbstractClient.nextDeadline sp tr xz' = D' := by
  subst hG
  unfold AbstractClient.nextDeadline
  dsimp only
  have hRS : AbstractClient.RequestSendOk sp tr →
      ¬ (match tr.base with
          | .local_ _ ctx _ =>
            (match ctx.interrupt () with
             | .sendRequest val => some val
             | _ => sp.extra.send)
          | .global _ => sp.extra.send).isNone = true := by
    intro h
    unfold AbstractClient.RequestSendOk at h
    rcases hb : tr.base with g | ⟨dest, ctx, l⟩
    · rw [hb] at h; exact h.elim
    · rw [hb] at h
      rcases l with _ | _ | _
      · obtain ⟨-, -, -, h4⟩ := h
        simp only
        revert h4
        cases ctx.interrupt () <;> simp
      · exact h.elim
      · exact h.elim
  have hG11 : ¬ AbstractClient.RequestSendOk sp tr →
      sp.extra.send.isNone = true → none = tr.abs.sdeadline := by
    intro h7 h11
    cases hd : tr.abs.sdeadline with
    | none => rfl
    | some d =>
      rcases hE (by simp [hd]) with h | h
      · exact absurd h h7
      · simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at h11 h
        exact absurd h11 h
  by_cases c1 : sp.stable = true
  swap
  · rw [ite_eq_left c1]; exact (hA c1).symm
  rw [ite_eq_right (not_not.mpr c1)]
  by_cases c2 : xz'.sdelivered = true
  · rw [ite_eq_left c2]; exact (hB c2).symm
  rw [ite_eq_right c2]
  by_cases c3 : sp.extra.sdeadline.isSome = true
  · have hc := hC c1 c2 c3
    rw [ite_eq_left c3, ite_eq_left ⟨hc.1, hF hc.1, hc.2⟩]
  rw [ite_eq_right c3]
  by_cases c5 : AbstractClient.TimeoutSendOk sp tr
  · have hd := hD c1 c2 c5
    rw [ite_eq_left c5, ite_eq_left ⟨hd, hF hd⟩]
  rw [ite_eq_right c5]
  split_ifs with c6 c7 c8 c9
  all_goals first
    | rfl
    | exact absurd (by assumption) (hRS (by assumption))
    | exact absurd (hF (by assumption)) (by assumption)
    | exact hG11 (by assumption) (by assumption)

theorem reachable_extra_nextDeadline {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra.sdeadline = (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra.sdeadline := by
  intro ast ftr atr st' ast'
  show interpretDeadline codec cparams st' = _
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hg : (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra = ast.extra :=
      ex_next_extra_global crypto (addr := addr) codec cparams st g
    rw [hg]
    show interpretDeadline codec cparams st' =
        interpretDeadline codec cparams st
    obtain ⟨hn, hpm, hs1, hs2⟩ :=
        ex_nextState_global (Nonce := Nonce) crypto codec st g
    have hd := ex_nextState_delay (addr := addr) crypto codec st (.global g)
    by_cases hg : g = .stabilize ∧ st.sched.stable = false
    ·
      obtain ⟨rfl, hsf⟩ := hg
      have hD : interpretDeadline codec cparams st = none := by
        unfold interpretDeadline; simp [hsf]
      rw [hD]
      by_contra hne
      have hD' : (interpretDeadline codec cparams st').isSome = true := by
        cases h : interpretDeadline codec cparams st'
        · exact absurd h hne
        · rfl
      obtain ⟨-, hdel, hsend, hlive, -⟩ :=
          ex_interpretDeadline_some codec cparams st' hD'
      apply hdel
      rw [ex_allSendsDelivered_iff]
      have hcs := ex_interpretSend_some st'.nodes hsend
      have hempty : st.sched.pendingm.card = 0 := h2.2.2.2.2.1 (by simp [hsf])
      intro id hid hids
      rcases hlive id ⟨hcs.1, hcs.2.1, hid, hids, hcs.2.2⟩ with h | h
      · exfalso
        have := Finset.card_le_card (Finset.filter_subset _ st'.sched.pendingm :
          pendingRequestsBetween codec st'.sched.pendingm
            (interpretParams st'.nodes).client id ⊆ st'.sched.pendingm)
        simp only [pendingRequestsBetween] at h
        rw [hpm] at this h
        omega
      · exact h
    · apply ex_interpretDeadline_congr codec cparams st' st hn _ hd
      · intro id _ _; rw [hpm, hn]
      · by_cases hgs : g = .stabilize
        · subst hgs
          have hst : st.sched.stable = true := by
            simp only [true_and, Bool.not_eq_false] at hg; exact hg
          rw [hs1 rfl, hst]
        · exact hs2 hgs
  · have hl : (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra = _ :=
      ex_next_extra_local crypto (addr := addr) codec cparams st dest ctx l h1 h2
    rw [hl]
    split_ifs with hp
    · have hab : atr.base = .local_ dest ctx l := by
        show NetworkAbstraction.filterTransition st (.local_ dest ctx l) = _
        unfold NetworkAbstraction.filterTransition
        simp only [reduceCtorEq, and_false, ↓reduceIte]
      rw [ex_nextExtra_sdeadline _ _ _ _ _ _ dest ctx l hab]
      have hstab' : st'.sched.stable = st.sched.stable :=
        ex_nextState_local_stable crypto (addr := addr) codec st dest ctx l
      symm
      apply ex_nextDeadline_eq
      · rfl
      · intro hs
        change ¬ st.sched.stable = true at hs
        unfold interpretDeadline
        simp [hstab', hs]
      · intro hd
        change decide (AbstractClient.AllSendsDelivered
          (ProofBuilder.interpretNodes interpretNode codec cparams st')) =
            true at hd
        rw [decide_eq_true_eq] at hd
        unfold interpretDeadline
        simp [hd]
      · intro hs hnd hD
        change st.sched.stable = true at hs
        change ¬ decide (AbstractClient.AllSendsDelivered
          (ProofBuilder.interpretNodes interpretNode codec cparams st')) =
            true at hnd
        rw [decide_eq_true_eq] at hnd
        change (interpretDeadline codec cparams st).isSome = true at hD
        obtain ⟨-, -, hsend, hlive, -⟩ :=
            ex_interpretDeadline_some codec cparams st hD
        have hD' : (interpretDeadline codec cparams st').isSome = true := by
          apply ex_interpretDeadline_isSome codec cparams st'
              (hstab'.trans hs) hnd
          · rw [ex_interpretSend_keep crypto (addr := addr) codec st _ hsend]; exact hsend
          · exact ex_allRequestsLive_next crypto (addr := addr) codec cparams st _ h1
                h2 hs hsend hlive
        exact ⟨hD', deadline_decreases crypto (addr := addr) codec cparams st _ h1 h2 hD hD'⟩
      · intro hs hnd hT
        change st.sched.stable = true at hs
        change ¬ decide (AbstractClient.AllSendsDelivered
          (ProofBuilder.interpretNodes interpretNode codec cparams st')) =
            true at hnd
        rw [decide_eq_true_eq] at hnd
        have hT' := hT
        simp only [AbstractClient.TimeoutSendOk, hab] at hT'
        rcases l with _ | ⟨ltime⟩ | _
        · exact hT'.elim
        swap
        · exact hT'.elim
        obtain ⟨-, -, -, hsend, -⟩ := hT'
        change (interpretSend st.nodes).isSome = true at hsend
        apply ex_interpretDeadline_isSome codec cparams st'
            (hstab'.trans hs) hnd
        · rw [ex_interpretSend_keep crypto (addr := addr) codec st _ hsend]; exact hsend
        · obtain ⟨hlen, -, hsome, -⟩ :=
            nextState_basic crypto (addr := addr) codec st (.local_ dest ctx (.timeout ltime))
          have hip : interpretParams st'.nodes = interpretParams st.nodes :=
            interpretParams_next crypto (addr := addr) codec st _
          intro id hpre
          simp only [hip] at hpre ⊢
          obtain ⟨-, -, hid', hids', -⟩ := hpre
          left
          exact sendRequest_on_timeout crypto (addr := addr) codec cparams st _ id h1 h2
            ⟨by rw [← hlen]; exact hid', by rw [← hsome]; exact hids'⟩ hs hT
      · intro hD'
        exact ex_send_new crypto (addr := addr) codec cparams st dest ctx l atr hab h2
          (ex_interpretDeadline_some codec cparams st' hD').2.2.1
      · intro hD'
        exact ex_valid_deadline_local crypto (addr := addr) codec cparams st dest
            ctx l h1 h2 hD'
    · show interpretDeadline codec cparams st' =
          interpretDeadline codec cparams st
      have hno : ¬ ∃ d c l', (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition ClientAPI.Context Nonce) = .local_ d c l' ∧
          EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) := by
        rintro ⟨-, -, -, -, hok⟩; exact hp ⟨hok.1, hok.2.1⟩
      obtain ⟨hn, -, -⟩ :=
        nextState_other crypto (addr := addr) (ClientImplementation.program.handle codec)
        st _ hno
      apply ex_interpretDeadline_congr codec cparams st' st hn
        (ex_nextState_local_stable crypto (addr := addr) codec st dest ctx l)
        (ex_nextState_delay crypto (addr := addr) codec st _)
      intro id hid hids
      rw [hn] at hid hids ⊢
      exact (pendingRequestsBetween_unchanged crypto (addr := addr) codec st
        (.local_ dest ctx l) id hid hids trivial hp).symm

theorem interpretNodes_map_helper
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (i : Nat) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! =
      (st.nodes[i]!).map (interpretNodeHelper codec) := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using h),
      getElem!_pos _ i h]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all [interpretNode]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using h),
      getElem!_neg _ i h]
    rfl

theorem interpretNodes_length_eq
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem checkTermination_sign (codec : Codec.Bytes ClientImplementation.Message)
    (node : ClientImplementation.Node) (s1 s2 : Signer LazySignature)
    (verify : Verifier) (hash : Runtime.Hasher) (evt : Event) :
    ClientImplementation.checkTermination codec node
        ({ sys := { sign := s1, verify := verify, hash := hash }, evt := evt } :
          NodeRuntime.QueryInput LazySignature) =
      ClientImplementation.checkTermination codec node
        ({ sys := { sign := s2, verify := verify, hash := hash }, evt := evt } :
          NodeRuntime.QueryInput LazySignature) := rfl

theorem checkTermination_some (codec : Codec.Bytes ClientImplementation.Message)
    (node : ClientImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature) (v : ViewValue)
    (h : ClientImplementation.checkTermination codec node input () = some v) :
    ∃ msg sigs src raw, input.evt = .message msg sigs ∧
      node.params.id = node.params.client ∧
      codec.dec msg = some (.response src raw) ∧ src ∉ node.recvresp ∧
      src < node.params.size ∧ sigs.length = 1 ∧
      codec.dec raw = some (.rawResponse v) ∧
      input.sys.verify src raw sigs[0]! () = true ∧
      Quorum.superminority node.params.size
        ((if hd : raw ∈ node.voters then node.voters.get raw hd else []) ++
          [(src, sigs[0]!)]).length = true ∧ node.cert.isNone = true := by
  rcases input with ⟨sys, evt⟩
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · simp [ClientImplementation.checkTermination, RuntimeLibrary.futureNone] at h
  · simp [ClientImplementation.checkTermination, RuntimeLibrary.futureNone] at h
  · simp only [ClientImplementation.checkTermination] at h
    split at h
    next hid =>
      rcases hd : codec.dec msg with _ | ((val) | ⟨src, raw⟩ | _)
      · simp [hd, RuntimeLibrary.futureNone] at h
      · simp [hd, RuntimeLibrary.futureNone] at h
      rotate_left
      · simp [hd, RuntimeLibrary.futureNone] at h
      simp only [hd] at h
      by_cases hsrc : src ∈ node.recvresp
      · simp [hsrc, RuntimeLibrary.futureNone] at h
      by_cases hsize : src ≥ node.params.size
      · simp [hsrc, hsize, RuntimeLibrary.futureNone] at h
      by_cases hlen : sigs.length = 1
      swap
      · simp [hsrc, hsize, hlen, RuntimeLibrary.futureNone] at h
      simp only [hsrc, hsize, hlen, ↓reduceIte] at h
      rcases hr : codec.dec raw with _ | ((val) | _ | v')
      · simp [hr, RuntimeLibrary.futureNone] at h
      · simp [hr, RuntimeLibrary.futureNone] at h
      · simp [hr, RuntimeLibrary.futureNone] at h
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp [hr] at h
      obtain ⟨⟨hok1, hok2, hok3⟩, rfl⟩ := h
      exact ⟨msg, [a], src, raw, rfl, hid, hd, hsrc,
        Nat.lt_of_not_le hsize, hlen, hr,
        by simpa using hok1, by simpa using hok2, by simpa using hok3⟩
    · simp [RuntimeLibrary.futureNone] at h

theorem terminate_is_response {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node) (client : NodeID)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (evt : Event) :
    let priv : Private :=
      { client := client, nodes := st.nodes, signed := st.sched.signed }
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto
                   (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed, hash := crypto.hash },
        evt := evt }
    (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
        input).nowTerminate () =
      match evt with
      | .message msg sigs => validateResponse crypto codec priv id msg sigs
      | _ => none := by
  intro priv input
  have hq : (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
      input).nowTerminate () =
      ClientImplementation.checkTermination codec st.nodes[id]!.get! input () :=
        rfl
  rw [hq]
  rcases hct :
      ClientImplementation.checkTermination codec st.nodes[id]!.get! input
      () with
    _ | v
  · rcases evt with _ | _ | ⟨msg, sigs⟩
    · rfl
    · rfl
    · have : ¬ CheckResponse crypto codec priv id msg sigs := by
        intro hc
        have := hc.2.2.2.2
        simp only [priv] at this
        rw [checkTermination_sign codec _ _ sign] at this
        simp only [input] at hct
        rw [hct] at this
        simp at this
      simp [validateResponse, this]
  · obtain ⟨msg, sigs, src, raw, hevt, -, hd, -, -, -, hr, -, -, -⟩ :=
      checkTermination_some codec _ input v hct
    simp only [input] at hevt
    subst hevt
    have hc : CheckResponse crypto codec priv id msg sigs := by
      refine ⟨by simp [hd], by simp [hd, hr], h1, h2, ?_⟩
      simp only [priv]
      rw [checkTermination_sign codec _ _ sign]
      simp only [input] at hct
      rw [hct]
      rfl
    simp [validateResponse, hc, hd, hr]

theorem voterPartition_empty_count (n : Nat) :
    Partition.count (voterPartition n []) = 0 := by
  have h :
      voterPartition n [] = Partition.noneN (voterPartition n []).length := by
    rw [Partition.noneN_eq]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [voterPartition, voterIDs, Dafny.Set.ofFn]
  exact (Partition.count_none _).mp h

theorem matchingResponse_of_termination {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (hc : Codec.Invertible codec)
    (hinv : Invar crypto addr codec cparams st)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (evt : Event) (v : ViewValue)
    (hct : ClientImplementation.checkTermination codec st.nodes[id]!.get!
      ({ sys := { sign := sign,
                  verify := EnumeratedNetwork.nodeVerify crypto
                    (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed, hash := crypto.hash },
         evt := evt } : NodeRuntime.QueryInput LazySignature) () = some v) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let pcall := privateCall crypto codec
    AbstractClient.MatchingResponse (AbstractClient.proxy pcall crypto ast)
      (some v) := by
  intro ast pcall
  obtain ⟨msg, sigs, src, raw, -, -, -, hsrc, hsz, -, hr, hver, hsm, -⟩ :=
    checkTermination_some codec _ _ v hct
  simp only at hver
  replace hver := ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).1 hver).2
  have hni := hinv.2.1 id ⟨h1, h2⟩
  obtain ⟨-, -, hsize, -, -, -, -, -, -, -, -, -, -, hcoll, -⟩ := hni
  set node := st.nodes[id]!.get! with hnode
  set n := st.nodes.length with hn
  set vlist :=
      (if hd : raw ∈ node.voters then node.voters.get raw hd else []) with
    hvlist
  have hfacts : Partition.count (voterPartition n vlist) = vlist.length ∧
      voterIDs vlist ⊆ node.recvresp.keys ∧
      NodeVotersInvar crypto codec st raw vlist := by
    by_cases hd : raw ∈ node.voters
    · have hv : vlist = node.voters.get! raw := by
        rw [hvlist, dite_eq_left_of_eq_true (eq_true hd)]
        exact Dafny.Map.get_eq_get! _ _ hd
      obtain ⟨a, b, c⟩ := hcoll raw hd
      rw [hv]
      exact ⟨b, a, c⟩
    · have hv : vlist = [] := by simp [hvlist, hd]
      rw [hv]
      refine
          ⟨voterPartition_empty_count n, by simp [voterIDs, Dafny.Set.ofFn], ?_⟩
      intro i hi
      simp at hi
  obtain ⟨hcount, hkeys, hvoters⟩ := hfacts
  have hnotin : src ∉ voterIDs vlist := by
    intro hm
    exact hsrc (Dafny.Map.mem_keys _ _ |>.mp (hkeys hm))
  have hsrcn : src < n := by rw [← hsize]; exact hsz
  have hinc := voterPartition_append_count n vlist src sigs[0]! hnotin hsrcn
  have hsuper : Quorum.superminority st.nodes.length
      (Partition.count
          (voterPartition st.nodes.length (vlist ++ [(src, sigs[0]!)]))) =
        true := by
    rw [← hn, hinc, hcount]
    rw [hsize] at hsm
    simpa using hsm
  have hall :
      AllVotersVerified crypto codec st raw (vlist ++ [(src, sigs[0]!)]) := by
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vlist.length
    · have := hvoters i hlt
      rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hlt]
      rw [getElem!_pos _ i hlt] at this
      exact this
    · have hi' : i = vlist.length := by omega
      subst hi'
      rw [getElem!_pos _ _ (by simp)]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton]
      exact ⟨by simp [hr], by simp [hr], hver, hsrcn⟩
  obtain ⟨sid, hsid1, hsid2, hsid3, hraw⟩ :=
    certificate_matches_some_response crypto (addr := addr) codec cparams
    st raw (vlist ++ [(src, sigs[0]!)]) hc hinv hsuper hall
      (by simp [hr]) (by simp [hr])
  have hinvf := hc (.rawResponse st.nodes[sid]!.get!.sendrespval.get!)
  simp only [Codec.invertibleFor, beq_iff_eq] at hinvf
  rw [← hraw, hr] at hinvf
  simp only [Option.some.injEq, ClientImplementation.Message.rawResponse.injEq]
      at hinvf
  refine ⟨sid, ?_, ?_⟩
  · simp [AbstractClient.proxy_old, AbstractClient.summarize,
      AbstractClient.nodeResponseValues,
      ast, ProofBuilder.interpretStateExtra, interpretNodes_length_eq, hsid1]
  · simp only [AbstractClient.proxy_old, AbstractClient.summarize]
    rw [getElem!_pos _ sid (by simp [AbstractClient.nodeResponseValues, ast,
      ProofBuilder.interpretStateExtra, interpretNodes_length_eq, hsid1])]
    simp only [AbstractClient.nodeResponseValues, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    obtain ⟨sn, hsn⟩ := Option.isSome_iff_exists.mp hsid2
    have hget := interpretNodes_map_helper codec cparams st sid
    rw [getElem!_pos _ sid (by simp [interpretNodes_length_eq, hsid1]), hsn]
        at hget
    simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra, hget]
    rw [hsn] at hinvf hsid3
    simp only [Option.get!_some] at hinvf hsid3
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsid3
    rw [hw] at hinvf
    simp [interpretNodeHelper, hw, hinvf]

theorem nowTerminateOk_of_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (hc : Codec.Invertible codec)
    (hinv : Invar crypto addr codec cparams st)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (verify : Verifier)
    (hv : verify = EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed) (evt : Event) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let pcall := privateCall crypto codec
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign, verify := verify, hash := crypto.hash },
        evt := evt }
    AbstractClient.NowTerminateOk pcall crypto codec
      (AbstractClient.proxy pcall crypto ast) id evt
      (interpretNodeHelper codec st.nodes[id]!.get!)
      ((ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
          input).nowTerminate ()) := by
  intro ast pcall input
  subst hv
  have hni := hinv.2.1 id ⟨h1, h2⟩
  have hcl : st.nodes[id]!.get!.params.client =
      (interpretParams st.nodes).client := hni.1
  have hidp : st.nodes[id]!.get!.params.id = id := hni.2.2.2.1
  have hq : (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
      input).nowTerminate () =
      ClientImplementation.checkTermination codec st.nodes[id]!.get! input () :=
        rfl
  have hpriv : (AbstractClient.proxy pcall crypto ast).extra.priv =
      { client := (interpretParams st.nodes).client, nodes := st.nodes,
        signed := st.sched.signed } := rfl
  have hresp : pcall.response = validateResponse crypto codec := rfl
  have hpcl : (AbstractClient.proxy pcall crypto ast).extra.params.client =
      (interpretParams st.nodes).client := rfl
  simp only [AbstractClient.NowTerminateOk, AbstractClient.TerminateOk,
      hpriv, hresp, hpcl]
  have hres' :
      ClientImplementation.checkTermination codec st.nodes[id]!.get! input () =
      match evt with
      | .message msg sigs => validateResponse crypto codec
          { client := (interpretParams st.nodes).client, nodes := st.nodes,
            signed := st.sched.signed } id msg sigs
      | _ => none :=
    terminate_is_response crypto codec st (interpretParams st.nodes).client
        id h1 h2 sign evt
  rw [hq, hres']
  rcases hct :
      ClientImplementation.checkTermination codec st.nodes[id]!.get! input
      () with
    _ | v
  ·
    rw [hct] at hres'
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · simp
    · simp
    · simp only at hres' ⊢
      rw [← hres']
      simp
  · have hm :=
      matchingResponse_of_termination crypto (addr := addr) codec cparams st hc hinv id
      h1 h2 sign evt v hct
    obtain ⟨msg, sigs, src, raw, hevt, hid, hd, -⟩ :=
        checkTermination_some codec _ input v hct
    simp only [input] at hevt
    subst hevt
    rw [hct] at hres'
    simp only at hres' ⊢
    rw [← hres']
    simp only [Option.isSome_some, true_iff, true_and]
    refine ⟨⟨by simp [hd], ?_, hm⟩, fun _ => trivial⟩
    rw [← hidp, hid, hcl]

set_option linter.unusedSimpArgs false in
theorem ex_cert_checkTermination {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node)
    (ctx : ClientAPI.Context) (evt : Event) (hc : node.cert = none)
    (hp : NodeNamed crypto addr honest node) :
    (ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := evt }).1.cert.map ClientImplementation.Certificate.val =
    ClientImplementation.checkTermination codec node
      ({ sys :=
          { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.nodeVerify crypto
             honest signed, hash := crypto.hash },
         evt := evt } : NodeRuntime.QueryInput LazySignature) () := by
  rw [hp.procedures]
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [ClientImplementation.handleHelper,
      ClientImplementation.checkTermination, RuntimeLibrary.futureNone]
    generalize ctx.interrupt () = c
    cases c <;> (try split_ifs) <;> simp [hc]
  · simp only [ClientImplementation.handleHelper,
      ClientImplementation.checkTermination, RuntimeLibrary.futureNone]
    split_ifs <;> simp [hc]
  · simp only [ClientImplementation.handleHelper,
        ClientImplementation.checkTermination]
    rcases hd : codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩
    · simp [hc, RuntimeLibrary.futureNone]
    · simp only [RuntimeLibrary.futureNone]
      split_ifs <;> simp [hc, RuntimeLibrary.futureNone]
    · simp only
      rcases hr : codec.dec raw with _ | ⟨val⟩ | ⟨src', raw'⟩ | ⟨ov⟩ <;>
        simp only [RuntimeLibrary.futureNone]
      iterate 3 simp
          only [ite_self, hc, Option.map_none, RuntimeLibrary.futureNone]
      by_cases h1 : node.params.id = node.params.client
      swap
      · simp only [h1, ↓reduceIte, hc, Option.map_none,
            RuntimeLibrary.futureNone]
      by_cases h2 : src ∈ node.recvresp
      · simp only [h1, h2, ↓reduceIte, hc, Option.map_none,
            RuntimeLibrary.futureNone]
      by_cases h3 : src ≥ node.params.size
      · simp only [h1, h2, h3, ↓reduceIte, hc, Option.map_none,
            RuntimeLibrary.futureNone]
      by_cases h4 : esigs.length ≠ 1
      · simp only [h1, h2, h3, ne_eq, h4, not_false_eq_true, ↓reduceIte, hc,
          Option.map_none, RuntimeLibrary.futureNone]
      simp only [h1, h2, h3, h4, ↓reduceIte, hc,
        Option.isNone_none, Bool.and_true, EnumeratedNetwork.nodeProcedures]
      generalize EnumeratedNetwork.nodeVerify crypto honest signed src raw esigs[0]! ()
        = b1
      generalize Quorum.superminority node.params.size _ = b2
      cases b1 <;> cases b2 <;>
        simp only [hc, Bool.false_eq_true, Bool.and_self, Bool.and_false,
        Bool.false_and, ↓reduceIte, Option.map_none, Option.map_some]
    · simp only [RuntimeLibrary.futureNone]
      split_ifs <;> simp [hc, RuntimeLibrary.futureNone]

theorem ex_cert_keep {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node) (ctx : ClientAPI.Context) (evt : Event)
    (h : node.cert.isSome = true) :
    (ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := evt }).1.cert = node.cert := by
  simp only [ClientImplementation.handleHelper]
  repeat' split
  all_goals simp_all [Option.isSome_iff_ne_none]

theorem ex_interrupt_cases {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node) (ctx : ClientAPI.Context) :
    let r := ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := .interrupt }
    let t := if time > node.time then time else node.time
    (∀ val, ctx.interrupt () = .sendRequest val → node.params.id =
                                                 node.params.client →
      node.sendreqval = none →
      r.1.sendreqval = some val ∧ r.1.time = t ∧ r.1.sent = t) ∧
    ((¬ ∃ val, ctx.interrupt () = .sendRequest val) ∨ node.params.id ≠
      node.params.client ∨ node.sendreqval ≠ none →
      r.1.sendreqval = node.sendreqval ∧ r.1.time = node.time ∧
        r.1.sent = node.sent) := by
  intro r t
  have hr : r = ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := .interrupt } := rfl
  simp only [ClientImplementation.handleHelper] at hr
  generalize hc : ctx.interrupt () = c at hr
  constructor
  · intro val hv hid hs
    subst hv
    simp only [hid, hs, Option.isNone_none, decide_true, Bool.and_self,
        ↓reduceIte] at hr
    rw [hr]
    simp [t, EnumeratedNetwork.procedures, EnumeratedNetwork.clock,
      Runtime.Procedures.atNodes_clock]
  · intro hn
    cases c with
    | sendRequest val =>
      have :
          ¬ (node.params.id = node.params.client ∧ node.sendreqval = none) := by
        rintro ⟨h1, h2⟩
        rcases hn with hn | hn | hn
        · exact hn ⟨val, rfl⟩
        · exact hn h1
        · exact hn h2
      have h' : ¬ (decide (node.params.id = node.params.client) &&
          node.sendreqval.isNone) = true := by
        simpa [Option.isNone_iff_eq_none] using this
      simp only [h', Bool.false_eq_true, ↓reduceIte] at hr
      rw [hr]; simp
    | sendResponse oval =>
      simp only at hr
      split_ifs at hr <;> (rw [hr]; simp)
    | noop => rw [hr]; simp

theorem ex_node_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        (.local_ dest ctx l)).nodes[i]!.get! =
      if EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) ∧ dest = i then
        (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1
      else st.nodes[i]!.get! := by
  by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
  · by_cases hdi : dest = i
    · subst hdi
      rw [nextState_local_node crypto (addr := addr) codec st dest ctx l hok]
      simp [hok]
    · rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
      simp only [getElem!_set_eq, hdi, false_and, and_false, ↓reduceIte]
  · have hno : ¬ ∃ d c l', (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ClientAPI.Context Nonce) = .local_ d c l' ∧
        EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) := by
      rintro ⟨-, -, -, -, hok'⟩; exact hok hok'
    rw [(nextState_other crypto (addr := addr) (ClientImplementation.program.handle codec) st
        _ hno).1]
    simp [hok]

theorem ex_timer_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h2 : Invar crypto addr codec cparams st)
    (hp : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    interpretTimer
        (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        (.local_ dest ctx l)).nodes = AbstractClient.nextTimer
        (AbstractClient.proxy (privateCall crypto codec) crypto
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st))
        ({ base := .local_ dest ctx l,
           abs := interpretTransition crypto addr codec cparams st
             (.local_ dest ctx l) } :
          AbstractClient.Transition Private Nonce) := by
  set st' :=
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
    (.local_ dest ctx l) with hst'
  obtain ⟨hlen, -, hsome, -⟩ :=
      nextState_basic crypto (addr := addr) codec st (.local_ dest ctx l)
  have hip : interpretParams st'.nodes = interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st _
  set client := (interpretParams st.nodes).client with hclient
  by_cases hcp : client < st.nodes.length ∧ st.nodes[client]!.isSome = true
  swap
  · have hcp' :
        ¬ (client < st'.nodes.length ∧ st'.nodes[client]!.isSome = true) := by
      rwa [hlen, hsome]
    have h1 : interpretTimer st'.nodes = none := by
      simp only [interpretTimer, hip, ← hclient, hcp', ↓reduceIte]
    have h0 : interpretTimer st.nodes = none := by
      simp only [interpretTimer, ← hclient, hcp, ↓reduceIte]
    rw [h1]
    unfold AbstractClient.nextTimer
    simp only [AbstractClient.proxy_old, ProofBuilder.interpretStateExtra,
        interpretExtra, h0]
    rfl
  obtain ⟨hc, hcs⟩ := hcp
  have hni := h2.2.1 client ⟨hc, hcs⟩
  obtain ⟨hncl, hndur, -, hnid, -, -, -, htimele, -, -, hdnle, -, -, -⟩ := hni
  set cnode := st.nodes[client]!.get! with hcnode
  have hT : interpretTimer st.nodes = some ⟨cnode.time, cnode.sent⟩ := by
    simp only [interpretTimer, ← hclient, hc, hcs, and_self, ↓reduceIte]
    rfl
  have hc' : client < st'.nodes.length := by rw [hlen]; exact hc
  have hcs' : st'.nodes[client]!.isSome = true := by rw [hsome]; exact hcs
  have hT' : interpretTimer st'.nodes =
      some ⟨st'.nodes[client]!.get!.time, st'.nodes[client]!.get!.sent⟩ := by
    simp only [interpretTimer, hip, ← hclient, hc', hcs', and_self, ↓reduceIte]
  have hn' := ex_node_next (addr := addr) crypto codec st dest ctx l client
  rw [hT']
  unfold AbstractClient.nextTimer
  simp only [AbstractClient.proxy_old, ProofBuilder.interpretStateExtra,
    interpretExtra, hT, Option.isSome_some, ↓reduceIte, Option.get!_some]
  rcases l with _ | ⟨ltime⟩ | ⟨created, src, msg, presigs⟩
  · simp only
    have hstime : (interpretTransition crypto addr codec cparams st
        (EnumeratedNetwork.Transition.local_ dest ctx .interrupt)).stime =
          st'.nodes[client]!.get!.time := by
      show (if (interpretTimer st'.nodes).isNone = true then 0
        else (interpretTimer st'.nodes).get!.time) = _
      rw [hT']; rfl
    rw [hstime]
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx .interrupt : EnumeratedNetwork.Transition
            ClientAPI.Context Nonce) :=
      ⟨hp.1, hp.2, trivial⟩
    have hsend : interpretSend st.nodes = cnode.sendreqval := by
      simp only [interpretSend, ← hclient, hc, hcs, and_self, ↓reduceIte]; rfl
    have hcok : (decide ((interpretParams st.nodes).client <
        (ProofBuilder.interpretNodes interpretNode codec cparams st).length) &&
        (ProofBuilder.interpretNodes interpretNode codec cparams
          st)[(interpretParams st.nodes).client]!.isSome) = true := by
      rw [interpretNodes_getElem!]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by simpa [ProofBuilder.interpretNodes] using hc, ?_⟩
      rcases hx : st.nodes[(interpretParams st.nodes).client]! with _ | _
      · rw [hx] at hcs; simp at hcs
      · rfl
    simp only [AbstractClient.RequestSendOk, hcok, hsend, true_and]
    by_cases hdc : dest = client
    · have hcn : st.nodes[dest]!.get! = cnode := by rw [hdc]
      rw [ite_eq_left ⟨hok, hdc⟩] at hn'
      obtain ⟨hA, hB⟩ :=
        ex_interrupt_cases crypto codec (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0)
        st.nodes[dest]!.get! ctx
      by_cases hcond : ∃ val, ctx.interrupt () = .sendRequest val ∧
          cnode.sendreqval = none
      · obtain ⟨val, hv, hs⟩ := hcond
        obtain ⟨-, ht, hsn⟩ :=
            hA val hv (by rw [hcn, hnid, hncl]) (by rw [hcn]; exact hs)
        have htm : st'.nodes[client]!.get!.time =
            (if
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) >
              cnode.time
              then (if dest ∈
                     st.sched.donet then st.sched.donet.get! dest else 0)
              else cnode.time) := by
          rw [hst', hn', ← hcn]; exact ht
        have hsm : st'.nodes[client]!.get!.sent =
            (if
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) >
              cnode.time
              then (if dest ∈
                     st.sched.donet then st.sched.donet.get! dest else 0)
              else cnode.time) := by
          rw [hst', hn', ← hcn]; exact hsn
        rw [htm, hsm]
        have hd1 :
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) ≤
            st.sched.time := by
          split_ifs with hm
          · rw [hdc] at hm ⊢; exact hdnle hm
          · exact Nat.zero_le _
        generalize
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) =
            clk at hd1 ⊢
        unfold Time at *
        split_ifs with hcnd
        all_goals first
          | (exfalso; rename_i hx; exact hx ⟨hdc, by simp [hs], by rw [hv]; trivial⟩)
          | ((simp only [Option.some.injEq, AbstractClient.Timer.mk.injEq]); try omega)
      · have hpre : (¬ ∃ val, ctx.interrupt () = .sendRequest val) ∨
            st.nodes[dest]!.get!.params.id ≠
              st.nodes[dest]!.get!.params.client ∨
            st.nodes[dest]!.get!.sendreqval ≠ none := by
          by_cases hx : ∃ val, ctx.interrupt () = .sendRequest val
          · obtain ⟨val, hv⟩ := hx
            right; right; rw [hcn]; exact fun hs => hcond ⟨val, hv, hs⟩
          · left; exact hx
        obtain ⟨-, ht, hsn⟩ := hB hpre
        have htm : st'.nodes[client]!.get!.time = cnode.time := by
          rw [hst', hn', ← hcn]; exact ht
        have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by
          rw [hst', hn', ← hcn]; exact hsn
        rw [htm, hsm]
        by_cases hC : ∃ val, ctx.interrupt () = .sendRequest val ∧
            cnode.sendreqval = none
        · exact absurd hC hcond
        split_ifs with hC'
        all_goals first
          | rfl
          | (exfalso
             obtain ⟨-, hsn0, hm⟩ := hC'
             split at hm
             next val hv => exact hC ⟨val, hv, by simpa using hsn0⟩
             · exact hm.elim)
    · have hnc : ¬ (EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx .interrupt : EnumeratedNetwork.Transition
              ClientAPI.Context Nonce) ∧
          dest = client) := fun h => hdc h.2
      rw [ite_eq_right hnc] at hn'
      have htm : st'.nodes[client]!.get!.time = cnode.time := by rw [hst', hn']
      have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by rw [hst', hn']
      rw [htm, hsm]
      split_ifs with hC
      all_goals first
        | rfl
        | exact absurd hC.1 hdc
  · simp only [AbstractClient.RequestSendOk]
    simp only [↓reduceIte]
    have hsend : interpretSend st.nodes = cnode.sendreqval := by
      simp only [interpretSend, ← hclient, hc, hcs, and_self, ↓reduceIte]; rfl
    have hrecv : (interpretReceive codec st.nodes).isNone =
        cnode.cert.isNone := by
      simp only [interpretReceive, ← hclient, hc, hcs, and_self, ↓reduceIte]
      rw [hcnode]
      cases hx : (st.nodes[client]!.get!).cert <;> simp
    by_cases hlt : ltime ≤ st.sched.time ∧ dest = client
    · have hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx (.timeout ltime) : EnumeratedNetwork.Transition
              ClientAPI.Context Nonce) :=
        ⟨hp.1, hp.2, hlt.1⟩
      have hcn : st.nodes[dest]!.get! = cnode := by rw [hlt.2]
      rw [ite_eq_left ⟨hok, hlt.2⟩] at hn'
      rw [ite_eq_left hlt, hsend, hrecv]
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0)
            st.nodes[dest]!.get!
          ctx
            (EnumeratedNetwork.transitionEvent crypto
              (.local_ dest ctx (.timeout ltime))) (h2.2.1 dest hp).named with
        ⟨_, hr, hno⟩
            | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨etime, he, hsr, hlt2, hce, hr⟩ |
        ⟨etime, he, hsr, hn, hr⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩
      · have hs0 := hno ltime rfl
        rw [hcn] at hs0
        have htm : st'.nodes[client]!.get!.time = cnode.time := by
          rw [hst', hn', hr, ← hcn]
        have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by
          rw [hst', hn', hr, ← hcn]
        rw [htm, hsm]
        simp [Option.isNone_iff_eq_none] at hs0
        simp [hs0]
      · cases he
      · cases he
      · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq] at he
        subst he
        rw [hcn] at hsr hlt2 hce
        have htm : st'.nodes[client]!.get!.time =
            (if ltime > cnode.time then ltime else cnode.time) := by
          rw [hst', hn', hr, ← hcn]
        have hsm : st'.nodes[client]!.get!.sent =
            (if ltime > cnode.time then ltime else cnode.time) := by
          rw [hst', hn', hr, ← hcn]
        rw [htm, hsm]
        rw [hndur] at hlt2
        have hsn : cnode.sendreqval.isNone = false := by simpa using hsr
        have hcn' : cnode.cert.isNone = true := by simp [hce]
        simp only [hsn, Bool.false_eq_true, ↓reduceIte, hsr, hcn',
            true_and, hlt2]
      · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq] at he
        subst he
        rw [hcn] at hsr hn
        have htm : st'.nodes[client]!.get!.time =
            (if ltime > cnode.time then ltime else cnode.time) := by
          rw [hst', hn', hr, ← hcn]
        have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by
          rw [hst', hn', hr, ← hcn]
        rw [htm, hsm]
        have hsn : cnode.sendreqval.isNone = false := by simpa using hsr
        simp only [hsn, Bool.false_eq_true, ↓reduceIte, hsr, true_and]
        rw [hndur] at hn
        split_ifs
        all_goals first
          | rfl
          | (exfalso; apply hn
             refine
               ⟨?_, by simpa [Option.isNone_iff_eq_none]
                        using ‹cnode.cert.isNone = true›⟩
             split_ifs
             unfold Time at *; omega)
      · cases he
      · cases he
    · have hnc : ¬ (EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx (.timeout ltime) : EnumeratedNetwork.Transition
              ClientAPI.Context Nonce) ∧
          dest = client) := fun h => hlt ⟨h.1.2.2, h.2⟩
      rw [ite_eq_right hnc] at hn'
      have htm : st'.nodes[client]!.get!.time = cnode.time := by rw [hst', hn']
      have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by rw [hst', hn']
      rw [htm, hsm, ite_eq_right hlt]
  · simp only [AbstractClient.RequestSendOk]
    simp only [↓reduceIte]
    by_cases hdc : dest = client
    · have hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx (.message created src msg presigs) :
            EnumeratedNetwork.Transition ClientAPI.Context Nonce) := ⟨hp.1, hp.2, trivial⟩
      have hcn : st.nodes[dest]!.get! = cnode := by rw [hdc]
      rw [ite_eq_left ⟨hok, hdc⟩] at hn'
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0)
            st.nodes[dest]!.get!
          ctx (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx
            (.message created src msg presigs))) (h2.2.1 dest hp).named with
        ⟨_, hr, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, he, -⟩ |
        ⟨_, _, _, -, -, -, -, hr⟩ | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, hr⟩
      all_goals first
        | cases he
        | (have htm : st'.nodes[client]!.get!.time = cnode.time := by rw [hst', hn', hr, ← hcn]
           have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by rw [hst',
                                                                       hn', hr,
                                                                       ← hcn]
           rw [htm, hsm])
    · have hnc : ¬ (EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx (.message created src msg presigs) :
            EnumeratedNetwork.Transition ClientAPI.Context Nonce) ∧ dest = client) :=
              fun h => hdc h.2
      rw [ite_eq_right hnc] at hn'
      have htm : st'.nodes[client]!.get!.time = cnode.time := by rw [hst', hn']
      have hsm : st'.nodes[client]!.get!.sent = cnode.sent := by rw [hst', hn']
      rw [htm, hsm]

theorem ex_nextExtra_fields {Private Message Nonce : Type}
    (pcall : Codec.Bytes Message → AbstractClient.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary) (dest : Nat) (ctx : ClientAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h : tr.base = .local_ dest ctx l) :
    let e := AbstractClient.nextExtra (pcall codec) crypto codec sp tr xz'
    e.params = sp.extra.params ∧
    e.ctimer = AbstractClient.nextTimer sp tr ∧
    e.sdeadline = AbstractClient.nextDeadline sp tr xz' ∧
    e.priv = (if AbstractClient.UnsealMonotonic (pcall codec) sp.extra.priv
        tr.abs.priv then
      tr.abs.priv else sp.extra.priv) ∧
    (AbstractClient.RequestSendOk sp tr →
      ∃ val, ctx.interrupt () = .sendRequest val ∧ e.send = some val) ∧
    (¬ AbstractClient.RequestSendOk sp tr → e.send = sp.extra.send) ∧
    (sp.extra.recv.isNone = true ∧
      AbstractClient.TerminateOk codec (pcall codec) sp dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) →
      ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
        e.recv = (pcall codec).response sp.extra.priv dest msg sigs) ∧
    (¬ (sp.extra.recv.isNone = true ∧
      AbstractClient.TerminateOk codec (pcall codec) sp dest
        (EnumeratedNetwork.transitionEvent crypto tr.base)) →
          e.recv = sp.extra.recv) := by
  intro e
  have he : e = AbstractClient.nextExtra (pcall codec) crypto codec sp tr xz' :=
      rfl
  simp only [AbstractClient.nextExtra, h] at he
  refine ⟨by rw [he], by rw [he], by rw [he], by rw [he], ?_, ?_, ?_, ?_⟩
  · intro hr
    have hr' := hr
    simp only [AbstractClient.RequestSendOk, h] at hr'
    rcases l with _ | _ | _
    · obtain ⟨-, -, -, hm⟩ := hr'
      split at hm
      next val hv =>
        refine ⟨val, hv, ?_⟩
        rw [he]; simp only [hr, ↓reduceIte, hv]
      · exact hm.elim
    · exact hr'.elim
    · exact hr'.elim
  · intro hr
    rw [he]; simp only [hr, ↓reduceIte]
  · intro hr
    have hT := hr.2
    simp only [AbstractClient.TerminateOk] at hT
    split at hT
    next msg sigs hevt =>
      refine ⟨msg, sigs, hevt, ?_⟩
      rw [he]
      simp only [h] at hr
      simp only [hr, and_self, ↓reduceIte]
      rw [h] at hevt
      simp only [hevt]
    · exact hT.elim
  · intro hr
    rw [he]
    simp only [h] at hr
    simp only [hr, ↓reduceIte]

theorem ex_unsealMonotonic {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (priv priv' : Private)
    (hc : priv'.client = priv.client)
    (hh : EnumeratedNetwork.honestNodes priv'.nodes = EnumeratedNetwork.honestNodes priv.nodes)
    (hs : priv.signed ⊆ priv'.signed) :
    AbstractClient.UnsealMonotonic (privateCall crypto codec) priv priv' := by
  intro vproof
  simp only [AbstractClient.UnsealMonotonicAt, privateCall, unseal_]
  rcases RuntimeLibrary.unpackPair vproof with _ | ⟨msg, sig⟩
  · intro _; rfl
  · simp only
    rcases codec.dec msg with _ | ⟨val⟩ | _ | _
    · simp
    · simp only
      intro hsome
      split_ifs at hsome with hv
      · rw [hc, hh, ite_eq_left (verify_mono crypto _ _ _ hs _ _ _ hv),
            ite_eq_left hv]
      · simp at hsome
    · simp
    · simp

theorem ex_extraState_ext {P : Type} (a b : AbstractClient.ExtraState P)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.ctimer = b.ctimer)
    (h4 : a.send = b.send) (h5 : a.recv = b.recv)
    (h6 : a.sdeadline = b.sdeadline) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem ex_interpretReceive_eq
    (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (hc : (interpretParams nodes).client < nodes.length)
    (hcs : nodes[(interpretParams nodes).client]!.isSome = true) :
    interpretReceive codec nodes =
      nodes[(interpretParams nodes).client]!.get!.cert.map
        ClientImplementation.Certificate.val := by
  simp only [interpretReceive, hc, hcs, and_self, ↓reduceIte]
  cases nodes[(interpretParams nodes).client]!.get!.cert <;> simp

theorem reachable_extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra = (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra := by
  intro ast ftr atr st' ast'
  have hdl : ast'.extra.sdeadline = (ProofBuilder.next AbstractClient.TickOk
      (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
      (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
        atr).extra.sdeadline :=
    reachable_extra_nextDeadline crypto (addr := addr) codec cparams st tr h1 h2
  have hkeep : st'.nodes = st.nodes → st'.sched.signed = st.sched.signed →
      ast'.extra.sdeadline = ast.extra.sdeadline → ast'.extra = ast.extra := by
    intro hn hs hd
    apply ex_extraState_ext
    · show interpretParams st'.nodes = interpretParams st.nodes; rw [hn]
    · show (⟨(interpretParams st'.nodes).client, st'.nodes, st'.sched.signed⟩ :
        Private) =
        ⟨(interpretParams st.nodes).client, st.nodes, st.sched.signed⟩
      rw [hn, hs]
    · show interpretTimer st'.nodes = interpretTimer st.nodes; rw [hn]
    · show interpretSend st'.nodes = interpretSend st.nodes; rw [hn]
    · show interpretReceive codec st'.nodes =
          interpretReceive codec st.nodes; rw [hn]
    · exact hd
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hg : (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra = ast.extra :=
      ex_next_extra_global crypto (addr := addr) codec cparams st g
    rw [hg] at hdl ⊢
    have hno : ¬ ∃ d c l', (EnumeratedNetwork.Transition.global g :
        EnumeratedNetwork.Transition ClientAPI.Context Nonce) = .local_ d c l' ∧
        EnumeratedNetwork.TransitionOk st
          (.global g : EnumeratedNetwork.Transition ClientAPI.Context Nonce) := by
      rintro ⟨_, _, _, h, _⟩; cases h
    obtain ⟨hn, hs, -⟩ :=
      nextState_other crypto (addr := addr) (ClientImplementation.program.handle codec)
      st _ hno
    exact hkeep hn hs hdl
  · have hl : (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).extra = _ :=
      ex_next_extra_local crypto (addr := addr) codec cparams st dest ctx l h1 h2
    rw [hl] at hdl ⊢
    split_ifs at hdl ⊢ with hp
    swap
    · have hno : ¬ ∃ d c l', (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition ClientAPI.Context Nonce) = .local_ d c l' ∧
          EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) := by
        rintro ⟨-, -, -, -, hok⟩; exact hp ⟨hok.1, hok.2.1⟩
      obtain ⟨hn, hs, -⟩ :=
        nextState_other crypto (addr := addr) (ClientImplementation.program.handle codec)
        st _ hno
      exact hkeep hn hs hdl
    have hab : atr.base = .local_ dest ctx l := by
      show NetworkAbstraction.filterTransition st (.local_ dest ctx l) = _
      unfold NetworkAbstraction.filterTransition
      simp only [reduceCtorEq, and_false, ↓reduceIte]
    obtain ⟨fpar, ftim, -, fpriv, fs1, fs2, fr1, fr2⟩ :=
      ex_nextExtra_fields (privateCall crypto)
      crypto codec (AbstractClient.proxy (privateCall crypto codec) crypto ast)
        atr
      (AbstractClient.summarize ast'.nodes) dest ctx l hab
    obtain ⟨hlen, hhon, hsome, hsig⟩ :=
        nextState_basic crypto (addr := addr) codec st (.local_ dest ctx l)
    have hip : interpretParams st'.nodes = interpretParams st.nodes :=
      interpretParams_next crypto (addr := addr) codec st _
    have hatr : atr = ⟨.local_ dest ctx l,
        interpretTransition crypto addr codec cparams st (.local_ dest ctx l)⟩ := by
      show ({ base := ftr, abs := _ } : AbstractNetwork.Transition
        ClientAPI.Context Nonce (AbstractClient.ExtraTransition Private)) = _
      rw [show ftr = .local_ dest ctx l from hab]
    set client := (interpretParams st.nodes).client with hclient
    have hn' := ex_node_next (addr := addr) crypto codec st dest ctx l client
    apply ex_extraState_ext
    · rw [fpar]; exact interpretParams_next crypto (addr := addr) codec st _
    · rw [fpriv]
      rw [ite_eq_left (ex_unsealMonotonic crypto codec _ _
        (show (interpretParams st'.nodes).client =
            (interpretParams st.nodes).client by rw [hip])
        hhon hsig)]
      rfl
    · rw [ftim, hatr]
      exact ex_timer_next crypto (addr := addr) codec cparams st dest ctx l h2 hp
    · show interpretSend st'.nodes = _
      by_cases hRS : AbstractClient.RequestSendOk
          (AbstractClient.proxy (privateCall crypto codec) crypto ast) atr
      · obtain ⟨val, hv, hs⟩ := fs1 hRS
        rw [hs]
        have hRS' := hRS
        simp only [AbstractClient.RequestSendOk, hab] at hRS'
        rcases l with _ | _ | _
        swap
        · exact hRS'.elim
        swap
        · exact hRS'.elim
        obtain ⟨-, hdc, hsn, -⟩ := hRS'
        change dest = client at hdc
        change (interpretSend st.nodes).isNone = true at hsn
        have hcp : client < st.nodes.length ∧
            st.nodes[client]!.isSome = true := by rw [← hdc]; exact hp
        have hni := h2.2.1 client hcp
        have hsn' : st.nodes[client]!.get!.sendreqval = none := by
          simp only [interpretSend, ← hclient, hcp, and_self, ↓reduceIte] at hsn
          simpa [Option.isNone_iff_eq_none] using hsn
        have hok : EnumeratedNetwork.TransitionOk st
            (.local_ dest ctx .interrupt : EnumeratedNetwork.Transition
                ClientAPI.Context Nonce) :=
          ⟨hp.1, hp.2, trivial⟩
        rw [ite_eq_left ⟨hok, hdc⟩] at hn'
        obtain ⟨hA, -⟩ :=
          ex_interrupt_cases crypto codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0)
          st.nodes[dest]!.get! ctx
        have hcn : st.nodes[dest]!.get! = st.nodes[client]!.get! := by rw [hdc]
        obtain ⟨hsv, -, -⟩ := hA val hv (by rw [hcn, hni.2.2.2.1, hni.1])
          (by rw [hcn]; exact hsn')
        have hc' : client < st'.nodes.length := by rw [hlen]; exact hcp.1
        have hcs' :
            st'.nodes[client]!.isSome = true := by rw [hsome]; exact hcp.2
        simp only [interpretSend, hip, ← hclient, hc', hcs',
            and_self, ↓reduceIte]
        rw [show st'.nodes[client]!.get! = _ from hn']
        exact hsv
      · rw [fs2 hRS]
        show interpretSend st'.nodes = interpretSend st.nodes
        by_cases hs : (interpretSend st.nodes).isSome = true
        · exact ex_interpretSend_keep crypto (addr := addr) codec st _ hs
        · have hs' : interpretSend st.nodes = none := by simpa using hs
          rw [hs']
          by_contra hne
          have h' : (interpretSend st'.nodes).isSome = true := by
            cases hx : interpretSend st'.nodes
            · exact absurd hx hne
            · rfl
          rcases ex_send_new crypto (addr := addr) codec cparams st dest ctx l atr hab
              h2 h' with h | h
          · exact hRS h
          · exact hs h
    · show interpretReceive codec st'.nodes = _
      have hNT :=
        nowTerminateOk_of_invar crypto (addr := addr) codec cparams st h1 h2 dest hp.1
        hp.2 EnumeratedNetwork.sign
        (EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed) rfl
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      simp only [AbstractClient.NowTerminateOk] at hNT
      set T := (ClientImplementation.interfaceHelper codec st.nodes[dest]!.get!
        ({ sys := { sign := EnumeratedNetwork.sign,
                    verify :=
                      EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
                      st.sched.signed, hash := crypto.hash },
           evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) } :
          NodeRuntime.QueryInput LazySignature)).nowTerminate () with hT
      have hTc :
          T = ClientImplementation.checkTermination codec st.nodes[dest]!.get!
          ({ sys := { sign := EnumeratedNetwork.sign,
                      verify :=
                        EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
                        st.sched.signed, hash := crypto.hash },
             evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) } :
            NodeRuntime.QueryInput LazySignature) () := rfl
      have hevb : EnumeratedNetwork.transitionEvent crypto atr.base =
          EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) := by rw [hab]
      rw [hevb] at fr1 fr2
      by_cases hcp : client < st.nodes.length ∧ st.nodes[client]!.isSome = true
      swap
      ·
        have hcp' : ¬ ((interpretParams st'.nodes).client < st'.nodes.length ∧
            st'.nodes[(interpretParams st'.nodes).client]!.isSome = true) := by
          rw [hip, hlen, hsome]; exact hcp
        have hTO : ¬ ((AbstractClient.proxy (privateCall crypto codec) crypto
            ast).extra.recv.isNone = true ∧ AbstractClient.TerminateOk codec
            (privateCall crypto codec)
              (AbstractClient.proxy (privateCall crypto codec) crypto ast)
            dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))) := by
          rintro ⟨-, hto⟩
          simp only [AbstractClient.TerminateOk] at hto
          split at hto
          · obtain ⟨-, hd, -⟩ := hto
            change dest = client at hd
            rw [hd] at hp; exact hcp hp
          · exact hto
        rw [fr2 hTO]
        show interpretReceive codec st'.nodes = interpretReceive codec st.nodes
        simp only [interpretReceive, hcp', ↓reduceIte]
        rw [ite_eq_right hcp]
      have hcp' : (interpretParams st'.nodes).client < st'.nodes.length ∧
          st'.nodes[(interpretParams st'.nodes).client]!.isSome = true := by
        rw [hip, hlen, hsome]; exact hcp
      rw [ex_interpretReceive_eq codec st'.nodes hcp'.1 hcp'.2, hip]
      have hR : (AbstractClient.proxy (privateCall crypto codec) crypto
          ast).extra.recv = st.nodes[client]!.get!.cert.map
            ClientImplementation.Certificate.val :=
        ex_interpretReceive_eq codec st.nodes hcp.1 hcp.2
      by_cases hTO : (AbstractClient.proxy (privateCall crypto codec) crypto
          ast).extra.recv.isNone = true ∧ AbstractClient.TerminateOk codec
          (privateCall crypto codec)
            (AbstractClient.proxy (privateCall crypto codec) crypto ast)
          dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      · obtain ⟨msg, sigs, hevt, hr⟩ := fr1 hTO
        rw [hr]
        have hto := hTO.2
        have hdc : dest = client := by
          simp only [AbstractClient.TerminateOk] at hto
          split at hto
          · exact hto.2.1
          · exact hto.elim
        have hcn : st.nodes[client]!.get!.cert = none := by
          have := hTO.1; rw [hR] at this; simpa using this
        have hok : EnumeratedNetwork.TransitionOk st
            (.local_ dest ctx l : EnumeratedNetwork.Transition
                ClientAPI.Context Nonce) := by
          refine ⟨hp.1, hp.2, ?_⟩
          rcases l with _ | _ | _
          · trivial
          · simp [EnumeratedNetwork.transitionEvent] at hevt
          · trivial
        rw [ite_eq_left ⟨hok, hdc⟩] at hn'
        rw [show st'.nodes[client]!.get! = _ from hn']
        rw [ex_cert_checkTermination crypto (addr := addr) codec _ _ _ _ ctx _
            (by rw [hdc]; exact hcn) (h2.2.1 dest hp).named]
        rw [← hTc]
        have hTs := hNT.1.2 hto
        have := hNT.2 hTs
        rw [hevt] at this
        exact this
      · rw [fr2 hTO, hR]
        by_cases hcert : st.nodes[client]!.get!.cert.isSome = true
        · by_cases hok : EnumeratedNetwork.TransitionOk st
              (.local_ dest ctx l : EnumeratedNetwork.Transition ClientAPI.Context
                  Nonce) ∧ dest = client
          · rw [ite_eq_left hok] at hn'
            rw [show st'.nodes[client]!.get! = _ from hn']
            have hcn :
                st.nodes[dest]!.get! = st.nodes[client]!.get! := by rw [hok.2]
            rw [ex_cert_keep crypto codec _ _ _ _ ctx _
                (by rw [hcn]; exact hcert), hcn]
          · rw [ite_eq_right hok] at hn'
            rw [show st'.nodes[client]!.get! = _ from hn']
        · have hcn : st.nodes[client]!.get!.cert = none := by simpa using hcert
          by_cases hok : EnumeratedNetwork.TransitionOk st
              (.local_ dest ctx l : EnumeratedNetwork.Transition ClientAPI.Context
                  Nonce) ∧ dest = client
          · rw [ite_eq_left hok] at hn'
            rw [show st'.nodes[client]!.get! = _ from hn']
            have hcn' :
                st.nodes[dest]!.get! = st.nodes[client]!.get! := by rw [hok.2]
            rw [ex_cert_checkTermination crypto (addr := addr) codec _ _ _ _ ctx _
                (by rw [hcn']; exact hcn) (h2.2.1 dest hp).named]
            rw [← hTc, hcn]
            cases hTx : T
            · rfl
            · exfalso
              apply hTO
              refine ⟨by rw [hR, hcn]; rfl, hNT.1.1 (by rw [hTx]; rfl)⟩
          · rw [ite_eq_right hok] at hn'
            rw [show st'.nodes[client]!.get! = _ from hn']
    · exact hdl

theorem voter_set_union (xs ys : List (NodeID × Signature)) :
    voterIDs (xs ++ ys) = voterIDs xs ∪ voterIDs ys :=
  voterIDs_append xs ys

theorem increment_voterPartition (size : NodeID)
    (voters : List (NodeID × Signature)) (voter : NodeID)
    (sig : Signature) (h1 : voter ∉ voterIDs voters) (h2 : voter < size) :
    Partition.count (voterPartition size (voters ++ [(voter, sig)])) =
      Partition.count (voterPartition size voters) + 1 :=
  voterPartition_append_count size voters voter sig h1 h2

end ClientRemoveNetwork
