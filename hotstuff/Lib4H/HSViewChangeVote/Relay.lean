import Lib4H.HSViewChangeVote.Invar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractHSViewChangeVote

variable {Private Message Nonce : Type}

theorem nextNode_relay_enters {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {st : State Private} {tr : Transition Private Nonce}
    {tdest : NodeID} {node : Node}
    (hn : HonestNode st.nodes tdest node)
    (hC : match tr.base, EnumeratedNetwork.transitionEvent crypto tr.base with
      | .local_ dest ctx (.message _ _ lmsg _), .message _ sigs =>
        dest = tdest ∧
        ∀ node, HonestNode st.nodes dest node →
          AcceptEntry ctx.checkViewProof vv codec node lmsg sigs
      | _, _ => False) :
    (nextNode vv crypto codec st tr tdest node).vproof.isSome := by
  revert hC
  simp only [nextNode, nextNodeLocal]
  cases hb : tr.base with
  | global _ => simp
  | local_ dest ctx l =>
    cases l with
    | message a b lmsg c =>
      simp only [EnumeratedNetwork.transitionEvent]
      rintro ⟨rfl, hA⟩
      have hA := hA node hn
      have h1 : ¬ InterruptWakeOk node tr := by simp [InterruptWakeOk, hb]
      have h2 : ∀ t, ¬ TimeoutOk node t tr := by simp [TimeoutOk, hb]
      have hv : (vv.vote lmsg (EnumeratedNetwork.signMessages crypto c b)).isNone :=
        hA.2.2.2.2
      have hv0 := Option.isNone_iff_eq_none.1 hv
      simp [proxy, h1, h2, hb, hA, hv0]
    | _ => simp

theorem relayFair_enters {entryreach : NodeID → Option Time} {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {st : State Private} {tr : Transition Private Nonce}
    {tdest : NodeID} {node : Node}
    (hF : RelayFair entryreach vv crypto codec tdest st tr)
    (hn : HonestNode st.nodes tdest node) (hnone : node.vproof.isNone)
    (harm : (entryreach tdest).isSome) (hex : ExistsStarted st.nodes)
    (hstab : st.stable) :
    (nextNode vv crypto codec st tr tdest node).vproof.isSome :=
  nextNode_relay_enters hn (hF ⟨⟨node, hn, hnone⟩, harm, hex, hstab⟩)

theorem acceptEntry_of_validContext {vv : PrivateCall Private}
    {codec : Codec.Bytes Message} {nodes : List (Option Node)}
    {ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ}
    {pfcheck : HSViewChangeVoteAPI.CheckViewProofQ}
    {src : NodeID} {s node : Node} {vp : ViewProof × ViewValue ×
      Option ValueCertificate}
    {msg : Runtime.Message} {sigs : List Signature}
    (hvc : ValidContext nodes ccheck pfcheck) (hs : HonestNode nodes src s)
    (hvp : s.vproof = some vp) (he : vv.entry msg = some vp.1)
    (hd : (codec.dec msg).isSome) (hv : (vv.vote msg sigs).isNone)
    (hn : node.vproof.isNone) :
    AcceptEntry pfcheck vv codec node msg sigs := by
  have hc := (hvc src s hs).1 (by simp [hvp])
  refine ⟨by simp [he], hn, ?_, hd, hv⟩
  simpa [he, hvp] using hc

theorem rearm_le {prev : Option Time} {p t : Time} (h : prev = some p) :
    rearm prev t ≤ p := by
  subst h
  show (if p < t then p else t) ≤ p
  split
  · exact Nat.le_refl p
  · exact Nat.le_of_not_lt ‹_›

theorem entryreachAt_le {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {entryreach w : NodeID → Option Time} {stable' : Bool}
    {st : State Private} {tr : Transition Private Nonce} {d : NodeID}
    {t t' : Time} (hnd : ¬ DeliversEntry vv crypto tr d)
    (hp : entryreach d = some t)
    (h : entryreachAt vv crypto codec entryreach w stable' st tr d = some t') :
    t' ≤ t := by
  unfold entryreachAt at h
  simp only [hnd, false_and, ite_false] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact rearm_le hp
      · rw [hp] at h; cases h; exact le_refl _

theorem entryreachAt_arm {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {entryreach w : NodeID → Option Time} {stable' : Bool}
    {st : State Private} {tr : Transition Private Nonce} {d : NodeID}
    {node : Node} (hn : HonestNode st.nodes d node) (hs : st.stable = true)
    (hs' : stable' = true) (hse : SendsEntry vv crypto codec st tr) :
    (entryreachAt vv crypto codec entryreach w stable' st tr d).isSome := by
  unfold entryreachAt
  have hex : ∃ node, HonestNode st.nodes d node := ⟨node, hn⟩
  simp [hex, hs, hs', hse]

theorem rearm_le_right (prev : Option Time) (t : Time) : rearm prev t ≤ t := by
  cases prev with
  | none => exact le_refl _
  | some p =>
    show (if p < t then p else t) ≤ t
    split
    · exact le_of_lt ‹_›
    · exact le_refl _

theorem entryreachAt_arm_le {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {entryreach w : NodeID → Option Time} {stable' : Bool}
    {st : State Private} {tr : Transition Private Nonce} {d : NodeID}
    {node : Node} (hn : HonestNode st.nodes d node) (hs : st.stable = true)
    (hs' : stable' = true) (hse : SendsEntry vv crypto codec st tr) :
    ∀ t, entryreachAt vv crypto codec entryreach w stable' st tr d = some t →
      t ≤ st.time + st.delay := by
  intro t h
  have hex : ∃ node, HonestNode st.nodes d node := ⟨node, hn⟩
  unfold entryreachAt at h
  dsimp only at h
  rw [if_neg (not_not.mpr hex), if_neg (not_not.mpr ⟨hs, hs'⟩), if_pos hse] at h
  cases h
  exact rearm_le_right _ _

theorem entryreachAt_unstable {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {entryreach w : NodeID → Option Time}
    {st : State Private} {tr : Transition Private Nonce} {d : NodeID} :
    entryreachAt vv crypto codec entryreach w false st tr d = none := by
  unfold entryreachAt
  simp

theorem entryreachAt_kept_le {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {entryreach w : NodeID → Option Time} {stable' : Bool}
    {st : State Private} {tr : Transition Private Nonce} {d : NodeID}
    {node : Node} {t : Time} (hn : HonestNode st.nodes d node) (hs : st.stable = true)
    (hs' : stable' = true) (hp : entryreach d = some t)
    (hcs : ContextStep st tr)
    (hnone : (nextNode vv crypto codec st tr d node).vproof.isNone) :
    ∃ t' ≤ t, entryreachAt vv crypto codec entryreach w stable' st tr d = some t' := by
  have hex : ∃ node, HonestNode st.nodes d node := ⟨node, hn⟩
  have hno : ¬ ((∃ node', HonestNode st.nodes d node' ∧
      (nextNode vv crypto codec st tr d node').vproof.isSome) ∨ ¬ ContextStep st tr) := by
    rintro (⟨node', hn', hs''⟩ | hc)
    swap
    · exact hc hcs
    have he : node' = node := by
      unfold HonestNode at hn hn'
      rw [hn] at hn'
      exact (Option.some.inj (Option.some.inj hn')).symm
    subst he
    simp_all
  unfold entryreachAt
  dsimp only
  rw [if_neg (not_not.mpr hex), if_neg (not_not.mpr ⟨hs, hs'⟩)]
  simp only [hno, if_false, ite_false, ↓reduceIte, ite_self, hp]
  by_cases hse : SendsEntry vv crypto codec st tr
  · rw [if_pos hse]; exact ⟨_, rearm_le rfl, rfl⟩
  · rw [if_neg hse]; exact ⟨t, le_refl _, rfl⟩

theorem entryreachAt_kept {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {entryreach w : NodeID → Option Time} {stable' : Bool}
    {st : State Private} {tr : Transition Private Nonce} {d : NodeID}
    {node : Node} (hn : HonestNode st.nodes d node) (hs : st.stable = true)
    (hs' : stable' = true) (hp : (entryreach d).isSome)
    (hcs : ContextStep st tr)
    (hnone : (nextNode vv crypto codec st tr d node).vproof.isNone) :
    (entryreachAt vv crypto codec entryreach w stable' st tr d).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨t', -, h'⟩ := entryreachAt_kept_le (vv := vv) (codec := codec) (w := w)
    hn hs hs' ht hcs hnone
  rw [h']; rfl

end AbstractHSViewChangeVote

namespace HSViewChangeRemoveNetwork

theorem pending_entry_proof
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    (hc : Codec.Invertible codec) {st : HSViewChangeNetwork.State}
    {e : EnumeratedNetwork.MessageEvent} {p : ProtocolDefinitions.ViewProof}
    (hinv : PendingMessageInvar codec st e) (he : e ∈ st.sched.pendingm)
    (hs : e.src < st.nodes.length ∧ st.nodes[e.src]!.isSome)
    (hm : e.msg = codec.enc (HSViewChangeVoteImplementation.Message.entry p)) :
    st.nodes[e.src]!.get!.vproof.isSome ∧
      p = st.nodes[e.src]!.get!.vproof.get!.1 ∧ e.sigs = [] := by
  have hdec : ∀ m, codec.dec (codec.enc m) = some m := fun m => by
    simpa [Codec.invertibleFor] using hc m
  obtain ⟨_, _, _, h⟩ := hinv he
  obtain ⟨_, hvp, halt⟩ := h hs
  rcases halt with ⟨hv, _⟩ | ⟨hm2, hsig⟩
  · rw [hm, hdec] at hv; exact hv.elim
  · rw [hm] at hm2
    have h3 := congrArg codec.dec hm2
    rw [hdec, hdec] at h3
    simp only [Option.some.injEq,
      HSViewChangeVoteImplementation.Message.entry.injEq] at h3
    exact ⟨hvp, h3, hsig⟩

theorem interpretEntryreach_isSome
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {st : HSViewChangeNetwork.State} {d : NodeID}
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true) :
    (interpretEntryreach codec st d).isSome ↔
      (pendingEntries codec st d).Nonempty := by
  unfold interpretEntryreach earliestEntry
  rw [if_pos hd]
  by_cases h : (pendingEntries codec st d).Nonempty <;> simp [h]

theorem acceptEntry_of_pending {Nonce : Type} (crypto : Cryptosystem Nonce)
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    (hc : Codec.Invertible codec) {st : HSViewChangeNetwork.State}
    {e : EnumeratedNetwork.MessageEvent} {p : ProtocolDefinitions.ViewProof}
    (hinv : PendingMessageInvar codec st e) (he : e ∈ st.sched.pendingm)
    (hs : e.src < st.nodes.length ∧ st.nodes[e.src]!.isSome)
    (hm : e.msg = codec.enc (HSViewChangeVoteImplementation.Message.entry p))
    {nodes : List (Option AbstractHSViewChangeVote.Node)}
    {ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ}
    {pfcheck : HSViewChangeVoteAPI.CheckViewProofQ}
    (hvc : AbstractHSViewChangeVote.ValidContext nodes ccheck pfcheck)
    {s : AbstractHSViewChangeVote.Node} (hsrc : HonestNode nodes e.src s)
    (hsv : s.vproof = st.nodes[e.src]!.get!.vproof)
    {node : AbstractHSViewChangeVote.Node} (hn : node.vproof.isNone)
    (sigs : List Runtime.Signature) :
    AbstractHSViewChangeVote.AcceptEntry pfcheck
      (validator crypto codec) codec node e.msg sigs := by
  have hdec : ∀ m, codec.dec (codec.enc m) = some m := fun m => by
    simpa [Codec.invertibleFor] using hc m
  obtain ⟨hvp, hp, _⟩ := pending_entry_proof hc hinv he hs hm
  have hsome : s.vproof = some st.nodes[e.src]!.get!.vproof.get! := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hvp
    rw [hsv, hv]; rfl
  refine AbstractHSViewChangeVote.acceptEntry_of_validContext hvc hsrc hsome
    ?_ ?_ ?_ hn
  · simp [validator, hm, hdec, hp]
  · simp [hm, hdec]
  · simp [validator, decodeVoteAnyway, hm, hdec]

theorem earliestEntry_mem {pending : Finset EnumeratedNetwork.MessageEvent}
    {delay t : Time} (h : earliestEntry pending delay = some t) :
    ∃ e ∈ pending, t = e.created + delay := by
  unfold earliestEntry at h
  split_ifs at h with hne
  obtain ⟨e, he, hmin⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne.image (·.created)))
  simp only [Option.some.injEq] at h
  exact ⟨e, he, by rw [← h, ← hmin]⟩

theorem interpretEntryreach_mem
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {st : HSViewChangeNetwork.State} {d : NodeID} {t : Time}
    (h : interpretEntryreach codec st d = some t) :
    d < st.nodes.length ∧ ∃ e ∈ st.sched.pendingm, e.dest = d ∧
      t = e.created + st.sched.delay := by
  unfold interpretEntryreach at h
  split_ifs at h with hd
  · obtain ⟨e, he, ht⟩ := earliestEntry_mem h
    have hm := Finset.mem_filter.1 he
    exact ⟨hd.1, e, hm.1, hm.2.1, ht⟩

theorem interpretEntryreach_init
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (h : st.sched.pendingm = ∅) :
    interpretEntryreach codec st = fun _ => none := by
  funext d
  cases ht : interpretEntryreach codec st d with
  | none => rfl
  | some t =>
    obtain ⟨_, e, he, _⟩ := interpretEntryreach_mem ht
    rw [h] at he
    exact absurd he (Finset.notMem_empty e)

theorem entryreachOk_interpret
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (h : EnumeratedNetwork.MessageDeliveriesComplete st.sched st.nodes.length) :
    AbstractHSViewChangeVote.EntryreachOk (interpretEntryreach codec st)
      st.sched.time := by
  intro d t ht
  obtain ⟨hd, e, he, hed, rfl⟩ := interpretEntryreach_mem ht
  exact h e ⟨he, hed ▸ hd⟩

theorem interpretEntryreach_unstable
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {st : HSViewChangeNetwork.State} (hinv : PendingMessagesInvar codec st)
    (hs : st.sched.stable = false) (d : NodeID) :
    interpretEntryreach codec st d = none := by
  cases ht : interpretEntryreach codec st d with
  | none => rfl
  | some t =>
    obtain ⟨_, e, he, _⟩ := interpretEntryreach_mem ht
    have := (hinv e he).1
    rw [hs] at this
    exact absurd this (by decide)

theorem earliestEntry_union_fresh {P N : Finset EnumeratedNetwork.MessageEvent}
    {time delay : Time} (hP : ∀ e ∈ P, e.created ≤ time) (hN : N.Nonempty)
    (hNt : ∀ e ∈ N, e.created = time) :
    earliestEntry (P ∪ N) delay =
      some (AbstractHSViewChangeVote.rearm (earliestEntry P delay)
        (time + delay)) := by
  have hU : (P ∪ N).Nonempty := hN.mono Finset.subset_union_right
  obtain ⟨n, hn⟩ := hN
  have hmin : ((P ∪ N).image (·.created)).min' (hU.image (·.created)) =
      if h : P.Nonempty then (P.image (·.created)).min' (h.image (·.created))
      else time := by
    apply le_antisymm
    · split_ifs with h
      · apply Finset.min'_le
        obtain ⟨e, he, hm⟩ :=
          Finset.mem_image.1 (Finset.min'_mem _ (h.image (·.created)))
        exact Finset.mem_image.2 ⟨e, Finset.mem_union_left _ he, hm⟩
      · apply Finset.min'_le
        exact Finset.mem_image.2 ⟨n, Finset.mem_union_right _ hn, hNt n hn⟩
    · apply Finset.le_min'
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      split_ifs with h
      · rcases Finset.mem_union.1 he with he | he
        · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
        · rw [hNt e he]
          obtain ⟨p, hp⟩ := h
          exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp))
            (hP p hp)
      · rcases Finset.mem_union.1 he with he | he
        · exact absurd ⟨e, he⟩ h
        · exact (hNt e he).ge
  unfold earliestEntry
  rw [dif_pos hU, hmin]
  split_ifs with h
  · have hm : (P.image (·.created)).min' (h.image (·.created)) ≤ time := by
      obtain ⟨p, hp⟩ := h
      exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp))
        (hP p hp)
    clear hmin
    generalize (P.image (·.created)).min' (h.image (·.created)) = m at hm ⊢
    show some (m + delay) = some (if m + delay < time + delay then m + delay
      else time + delay)
    by_cases hlt : m + delay < time + delay
    · rw [if_pos hlt]
    · rw [if_neg hlt]; congr 1; omega
  · rfl

theorem witnessed_interpret
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    {st : HSViewChangeNetwork.State} (hinv : PendingMessagesInvar codec st)
    (d : NodeID) :
    AbstractHSViewChangeVote.witnessed (interpretEntryreach codec st) d
      st.sched.time st.sched.delay = interpretEntryreach codec st d := by
  unfold AbstractHSViewChangeVote.witnessed
  cases ht : interpretEntryreach codec st d with
  | none => rfl
  | some t =>
    obtain ⟨hd, e, he, hed, rfl⟩ := interpretEntryreach_mem ht
    obtain ⟨_, hc, hb, _⟩ := hinv e he
    have hb := hb (hed ▸ hd)
    have h1 : st.sched.time ≤ e.created + st.sched.delay + 1 ∧
        e.created + st.sched.delay ≤ st.sched.time + st.sched.delay :=
      ⟨by omega, by omega⟩
    simp [h1]

end HSViewChangeRemoveNetwork
