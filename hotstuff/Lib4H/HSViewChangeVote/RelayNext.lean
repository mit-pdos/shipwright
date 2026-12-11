import Lib4H.HSViewChangeVote.RelayStep
import Lib4H.HSViewChangeVote.ReachableExtra

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

theorem schedHandle_sub {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : HSViewChangeNetwork.Transition Nonce) :
    (EnumeratedNetwork.schedHandle sched tr).pendingm ⊆ sched.pendingm := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp [EnumeratedNetwork.schedHandle]
  · rcases l with _ | time | ⟨created, lsrc, msg, presigs⟩
    · simp [EnumeratedNetwork.schedHandle]
    · simp only [EnumeratedNetwork.schedHandle]
      split_ifs <;> exact subset_refl _
    · simp [EnumeratedNetwork.schedHandle]

theorem set_isSome {α : Type} (l : List (Option α)) (dest i : Nat) (x : α)
    (hs : l[dest]!.isSome = true) :
    (l.set dest (some x))[i]!.isSome = l[i]!.isSome := by
  rw [List.getElem!_set_option]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rw [hs]; rfl
  · rfl

def freshEntry (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (time d src : Nat) (p : ViewProof) : EnumeratedNetwork.MessageEvent :=
  ⟨time, d, src, codec.enc (HSViewChangeVoteImplementation.Message.entry p), []⟩

theorem pendingEntries_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (hc : Codec.Invertible codec) (st : HSViewChangeNetwork.State)
    (dest : NodeID) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (hdir : crypto.directory addr = (st.nodes[dest]!.get h.2.1).params.dir.dir)
    (d : NodeID) :
    let tr : HSViewChangeNetwork.Transition Nonce := .local_ dest ctx l
    let node := st.nodes[dest]!.get h.2.1
    let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
    let input : Runtime.Input Buffer HSViewChangeVoteAPI.Context LazySignature :=
      { sys := EnumeratedNetwork.procedures crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed time,
        env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }
    let node' := (HSViewChangeVoteImplementation.handle codec node input).1
    let sh := EnumeratedNetwork.schedHandle st.sched tr
    pendingEntries codec (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.handle codec) st tr) d =
      (pendingEntries codec st d).filter (· ∈ sh.pendingm) ∪
        (if sh.stable = true ∧ node.vproof.isNone ∧ node'.vproof.isSome ∧
            d < node'.params.size then
          {freshEntry codec sh.time d dest node'.vproof.get!.1}
        else ∅) := by
  intro tr node time input node' sh
  have key := Finset.ext_iff.1 (step_entry_events crypto addr codec hc st dest ctx l h hdir)
  have hn : (EnumeratedNetwork.nextState crypto addr
      (HSViewChangeVoteImplementation.handle codec) st tr).nodes =
      st.nodes.set dest (some node') := by
    rw [nextState_local_eq crypto _ st dest ctx l h]
  have hsub := schedHandle_sub st.sched tr
  ext e
  have ke := key e
  simp only [Finset.mem_filter, Finset.mem_union] at ke
  simp only [pendingEntries, Finset.mem_filter, Finset.mem_union, hn,
    List.length_set, set_isSome _ _ _ _ h.2.1]
  constructor
  · rintro ⟨hm, hd, hsrc, hsome, p, hp⟩
    rcases (ke.1 ⟨hm, p, hp⟩) with ⟨hsh, -⟩ | hfr
    · exact Or.inl ⟨⟨hsub hsh, hd, hsrc, hsome, p, hp⟩, hsh⟩
    · right
      by_cases hc' : sh.stable = true ∧ node.vproof.isNone ∧ node'.vproof.isSome
      · rw [if_pos hc'] at hfr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hfr
        simp only at hd
        subst hd
        rw [if_pos ⟨hc'.1, hc'.2.1, hc'.2.2, Finset.mem_range.1 hi⟩]
        exact Finset.mem_singleton_self _
      · rw [if_neg hc'] at hfr
        exact absurd hfr (Finset.notMem_empty _)
  · rintro (⟨⟨hm, hd, hsrc, hsome, p, hp⟩, hsh⟩ | hfr)
    · exact ⟨(ke.2 (Or.inl ⟨hsh, p, hp⟩)).1, hd, hsrc, hsome, p, hp⟩
    · by_cases hc' : sh.stable = true ∧ node.vproof.isNone ∧ node'.vproof.isSome ∧
          d < node'.params.size
      · rw [if_pos hc'] at hfr
        rw [Finset.mem_singleton.1 hfr]
        have hin : freshEntry codec sh.time d dest node'.vproof.get!.1 ∈
            (EnumeratedNetwork.nextState crypto addr
              (HSViewChangeVoteImplementation.handle codec) st tr).sched.pendingm := by
          have kf := key (freshEntry codec sh.time d dest node'.vproof.get!.1)
          simp only [Finset.mem_filter, Finset.mem_union] at kf
          refine (kf.2 (Or.inr ?_)).1
          rw [if_pos ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩]
          exact Finset.mem_image.2 ⟨d, Finset.mem_range.2 hc'.2.2.2, rfl⟩
        exact ⟨hin, rfl, h.1, h.2.1, _, rfl⟩
      · rw [if_neg hc'] at hfr
        exact absurd hfr (Finset.notMem_empty _)

theorem interpretNodes_getElem?
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]? =
      (st.nodes[i]?).map (Option.map (interpretNode codec cparams st i)) := by
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.interpretNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    rcases st.nodes[i] with _ | n <;> rfl
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.interpretNodes] using hi),
      List.getElem?_eq_none (by omega)]
    rfl

theorem honest_interp
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (d : Nat) :
    (∃ n, (ProofBuilder.interpretNodes interpretNode codec cparams st)[d]? =
        some (some n)) ↔ d < st.nodes.length ∧ st.nodes[d]!.isSome = true := by
  rw [interpretNodes_getElem?]
  by_cases hd : d < st.nodes.length
  · rw [List.getElem?_eq_getElem hd, getElem!_pos st.nodes d hd]
    rcases st.nodes[d] with _ | c <;> simp [hd]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hd]

theorem interp_vproof
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (s : Nat) (n : AbstractHSViewChangeVote.Node)
    (h : (ProofBuilder.interpretNodes interpretNode codec cparams st)[s]? =
        some (some n)) :
    ∃ c, st.nodes[s]? = some (some c) ∧ n.vproof = c.vproof := by
  rw [interpretNodes_getElem?] at h
  rcases hc : st.nodes[s]? with _ | (_ | c) <;> simp [hc] at h
  subst h
  exact ⟨c, rfl, rfl⟩

theorem nextNodes_getElem? {Private Nonce Message : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ast : AbstractHSViewChangeVote.State Private)
    (atr : AbstractHSViewChangeVote.Transition Private Nonce) (s : Nat)
    (n : AbstractHSViewChangeVote.Node) (h : ast.nodes[s]? = some (some n)) :
    (AbstractHSViewChangeVote.nextNodes vv crypto codec ast atr)[s]? =
      some (some (AbstractHSViewChangeVote.nextNode vv crypto codec ast atr s n)) := by
  have hlt : s < ast.nodes.length := (List.getElem?_eq_some_iff.1 h).1
  unfold AbstractHSViewChangeVote.nextNodes AbstractHSViewChangeVote.nextNode
  rcases hb : atr.base with g | ⟨dest, ctx, l⟩
  · simpa using h
  · simp only
    unfold ifHonest
    by_cases hs : s = dest
    · subst hs
      rw [h]
      simp [List.getElem?_set, hlt]
    · split <;> simp [hs, List.getElem?_set, h, Ne.symm hs]

noncomputable def EntryreachNextAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    Prop :=
  let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
  let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
      (AbstractHSViewChangeVote.ExtraTransition Private) :=
    { base := NetworkAbstraction.filterTransition st tr,
      abs := interpretTransition crypto addr codec cparams st tr }
  let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
  let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
  ast'.nodes = AbstractHSViewChangeVote.nextNodes (validator crypto codec)
      crypto codec ast atr →
  PendingMessagesInvar codec st' →
  ∀ d, interpretEntryreach codec st' d =
    AbstractHSViewChangeVote.entryreachAt (validator crypto codec) crypto codec
      (interpretEntryreach codec st) (interpretEntryreach codec st')
      st'.sched.stable ast atr d

theorem entryreach_next_global {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (g : EnumeratedNetwork.GlobalTransition)
    (hP : PendingMessagesInvar codec st) :
    EntryreachNextAt crypto addr codec cparams st (.global g) := by
  delta EntryreachNextAt
  intro ast atr st' ast' _hnodes _hP' d
  have hglob : st'.nodes = st.nodes ∧ st'.sched.pendingm = st.sched.pendingm ∧
      st'.sched.delay = st.sched.delay ∧
      (st.sched.stable = true → st'.sched.stable = true) := by
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.global g : HSViewChangeNetwork.Transition Nonce) <;>
      cases g <;>
      simp [st', EnumeratedNetwork.nextState, hok]
  have heq : interpretEntryreach codec st' d = interpretEntryreach codec st d := by
    simp only [interpretEntryreach, pendingEntries, hglob.1, hglob.2.1, hglob.2.2.1]
  obtain ⟨g', hg'⟩ := NodeStep.filter_global_n (C := HSViewChangeVoteAPI.Context)
    (NN := Nonce) st g
  have hnS : ¬ AbstractHSViewChangeVote.SendsEntry (validator crypto codec) crypto
      codec ast atr := by
    unfold AbstractHSViewChangeVote.SendsEntry
    simp [atr, hg']
  have hnD : ¬ AbstractHSViewChangeVote.DeliversEntry (validator crypto codec)
      crypto atr d := by
    unfold AbstractHSViewChangeVote.DeliversEntry
    simp [atr, hg']
  rw [heq]
  unfold AbstractHSViewChangeVote.entryreachAt
  simp only [hnD, hnS, false_and, ↓reduceIte]
  have hH := honest_interp codec cparams st d
  by_cases hd : ∃ n, HonestNode ast.nodes d n
  · rw [if_neg (not_not.2 hd)]
    by_cases hs : st.sched.stable = true
    · have : ast.stable = true ∧ st'.sched.stable = true := ⟨hs, hglob.2.2.2 hs⟩
      rw [if_neg (not_not.2 this)]
    · rw [if_pos (fun h => hs h.1)]
      exact interpretEntryreach_unstable hP (by simpa using hs) d
  · rw [if_pos hd]
    unfold interpretEntryreach
    rw [if_neg (fun h => hd (hH.2 h))]

theorem not_sendsEntry_of_nodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st st' : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hn : st'.nodes = st.nodes)
    (hnodes : (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st').nodes = AbstractHSViewChangeVote.nextNodes
        (validator crypto codec) crypto codec
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := interpretTransition crypto addr codec cparams st tr }) :
    ¬ AbstractHSViewChangeVote.SendsEntry (validator crypto codec) crypto codec
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr } := by
  unfold AbstractHSViewChangeVote.SendsEntry
  split
  · rintro ⟨n, hh, hnone, hsome⟩
    have h' := nextNodes_getElem? (validator crypto codec) crypto codec _
      ({ base := NetworkAbstraction.filterTransition st tr,
         abs := interpretTransition crypto addr codec cparams st tr } :
        AbstractHSViewChangeVote.Transition Private Nonce) _ n hh
    rw [← hnodes] at h'
    obtain ⟨c', hc', hv'⟩ := interp_vproof codec cparams st' _ _ h'
    obtain ⟨c, hc, hv⟩ := interp_vproof codec cparams st _ _ hh
    rw [hn, hc] at hc'
    cases hc'
    rw [hv'] at hsome
    rw [hv] at hnone
    simp_all
  · exact id

theorem entryreach_next_bad {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (dest : NodeID) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (hP : PendingMessagesInvar codec st) :
    EntryreachNextAt crypto addr codec cparams st (.local_ dest ctx l) := by
  delta EntryreachNextAt
  intro ast atr st' ast' hnodes _hP' d
  have hst : st' = { st with sched := (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l)) } := by
    rcases l with _ | t | ⟨c, src, m, ps⟩ <;>
      simp [st', EnumeratedNetwork.nextState, hok, EnumeratedNetwork.schedHandle]
  have hsh : (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).stable =
        st.sched.stable ∧
      (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).delay =
        st.sched.delay := by
    rcases l with _ | t | ⟨c, src, m, ps⟩ <;>
      simp only [EnumeratedNetwork.schedHandle] <;> (try split_ifs) <;> simp
  have hnS := not_sendsEntry_of_nodes crypto addr codec cparams st st'
    (.local_ dest ctx l) (by rw [hst]) hnodes
  have hH := honest_interp codec cparams st d
  have hbase : atr.base = .local_ dest ctx l := NodeStep.filter_local_n st dest ctx l
  unfold AbstractHSViewChangeVote.entryreachAt
  by_cases hd : ∃ n, HonestNode ast.nodes d n
  · have hd' := hH.1 hd
    have hnD : ¬ AbstractHSViewChangeVote.DeliversEntry (validator crypto codec)
        crypto atr d := by
      unfold AbstractHSViewChangeVote.DeliversEntry
      rw [hbase]
      rintro ⟨hdd, hm⟩
      simp only at hdd
      subst hdd
      rcases l with _ | t | ⟨c, src, m, ps⟩
      · simp [EnumeratedNetwork.transitionEvent] at hm
      · simp [EnumeratedNetwork.transitionEvent] at hm
      · exact hok ⟨hd'.1, hd'.2, trivial⟩
    have hsame : pendingEntries codec st' d = pendingEntries codec st d := by
      rw [hst]
      ext e
      simp only [pendingEntries, Finset.mem_filter]
      constructor
      · rintro ⟨hm, rest⟩
        exact ⟨schedHandle_sub _ _ hm, rest⟩
      · rintro ⟨hm, hed, rest⟩
        refine ⟨?_, hed, rest⟩
        by_contra hout
        obtain ⟨ctx', ps, htr, -⟩ := schedHandle_removes st.sched _ e hm hout
        cases htr
        exact hok ⟨hed ▸ hd'.1, hed ▸ hd'.2, trivial⟩
    have heq : interpretEntryreach codec st' d = interpretEntryreach codec st d := by
      unfold interpretEntryreach
      rw [hsame]
      rw [hst]
      simp only [hsh.2]
    simp only [hnD, hnS, false_and, ↓reduceIte]
    rw [if_neg (not_not.2 hd), heq]
    by_cases hs : st.sched.stable = true
    · have : ast.stable = true ∧ st'.sched.stable = true := ⟨hs, by rw [hst]; simp [hsh.1, hs]⟩
      rw [if_neg (not_not.2 this)]
      exact (if_neg hnS).symm
    · rw [if_pos (fun h => hs h.1)]
      exact interpretEntryreach_unstable hP (by simpa using hs) d
  · rw [if_pos hd]
    unfold interpretEntryreach
    rw [if_neg]
    rw [hst]
    exact fun h => hd (hH.2 h)

theorem entryreach_bad_same {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (dest : NodeID) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) (d : NodeID) :
    interpretEntryreach codec (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ dest ctx l)) d = interpretEntryreach codec st d := by
  have hst : EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st (.local_ dest ctx l) =
      { st with sched := (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l)) } := by
    rcases l with _ | t | ⟨c, src, m, ps⟩ <;>
      simp [EnumeratedNetwork.nextState, hok, EnumeratedNetwork.schedHandle]
  have hdl : (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).delay =
        st.sched.delay := by
    rcases l with _ | t | ⟨c, src, m, ps⟩ <;>
      simp only [EnumeratedNetwork.schedHandle] <;> (try split_ifs) <;> simp
  rw [hst]
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true
  · have hsame : pendingEntries codec { st with sched := (EnumeratedNetwork.schedHandle
        st.sched (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)) } d =
        pendingEntries codec st d := by
      ext e
      simp only [pendingEntries, Finset.mem_filter]
      constructor
      · rintro ⟨hm, rest⟩
        exact ⟨schedHandle_sub _ _ hm, rest⟩
      · rintro ⟨hm, hed, rest⟩
        refine ⟨?_, hed, rest⟩
        by_contra hout
        obtain ⟨ctx', ps, htr, -⟩ := schedHandle_removes st.sched _ e hm hout
        cases htr
        exact hok ⟨hed ▸ hd.1, hed ▸ hd.2, trivial⟩
    unfold interpretEntryreach
    rw [hsame]
    simp only [hdl]
  · unfold interpretEntryreach
    rw [if_neg hd, if_neg hd]

theorem relay_deliver_enters {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (h1 : Codec.Invertible codec) (st : HSViewChangeNetwork.State)
    (hP : PendingMessagesInvar codec st) (tdest : NodeID)
    (ctx : HSViewChangeVoteAPI.Context) (created : Nat)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (e2 : EnumeratedNetwork.MessageEvent) (he2 : e2 ∈ pendingEntries codec st tdest)
    (hcs : AbstractHSViewChangeVote.ContextStep
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      ({ base := NetworkAbstraction.filterTransition st
            (.local_ e2.dest ctx (.message created e2.src e2.msg presigs)),
         abs := interpretTransition crypto addr codec cparams st
            (.local_ e2.dest ctx (.message created e2.src e2.msg presigs)) } :
        AbstractHSViewChangeVote.Transition Private Nonce))
    (node : AbstractHSViewChangeVote.Node)
    (hnode : HonestNode (ProofBuilder.interpretNodes interpretNode codec cparams st)
      e2.dest node)
    (hnv' : node.vproof.isNone) :
    (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st)
      ({ base := NetworkAbstraction.filterTransition st
            (.local_ e2.dest ctx (.message created e2.src e2.msg presigs)),
         abs := interpretTransition crypto addr codec cparams st
            (.local_ e2.dest ctx (.message created e2.src e2.msg presigs)) } :
        AbstractHSViewChangeVote.Transition Private Nonce)
      e2.dest node).vproof.isSome := by
  have hf : NetworkAbstraction.filterTransition st
      (.local_ e2.dest ctx (.message created e2.src e2.msg presigs) :
        HSViewChangeNetwork.Transition Nonce) =
      .local_ e2.dest ctx (.message created e2.src e2.msg presigs) := by
    simp [NetworkAbstraction.filterTransition]
  have hctx := (AbstractHSViewChangeVote.contextStep_old _ _).1 hcs
  simp only [hf] at hctx
  obtain ⟨hin, -, hsl, hsp, p, hp⟩ := Finset.mem_filter.1 he2
  apply AbstractHSViewChangeVote.nextNode_relay_enters hnode
  simp only [hf, EnumeratedNetwork.transitionEvent]
  refine ⟨by first | trivial | rfl, fun node0 hnode0 => ?_⟩
  have he : node0 = node :=
    Option.some.inj (Option.some.inj (hnode0.symm.trans hnode))
  subst he
  have hnode' : (ProofBuilder.interpretNodes interpretNode codec cparams st)[e2.dest]? =
      some (some node0) := hnode0
  have hlen : e2.dest < (ProofBuilder.interpretNodes interpretNode codec cparams st).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hnode'
    simp at hnode'
  have hsm : (ProofBuilder.interpretNodes interpretNode codec cparams st)[e2.dest]! =
      some node0 := by
    rw [getElem!_pos (ProofBuilder.interpretNodes interpretNode codec cparams st) e2.dest hlen]
    rw [List.getElem?_eq_getElem hlen] at hnode'
    exact Option.some.inj hnode'
  have hvc := hctx ⟨hlen, by
    show (ProofBuilder.interpretNodes interpretNode codec cparams st)[e2.dest]!.isSome = true
    rw [hsm]; rfl⟩
  obtain ⟨s, hsrc⟩ := (honest_interp codec cparams st e2.src).2 ⟨hsl, hsp⟩
  obtain ⟨c2, hc2, hcv2⟩ := interp_vproof codec cparams st _ s hsrc
  have hsv : s.vproof = st.nodes[e2.src]!.get!.vproof := by
    rw [hcv2, getElem!_pos st.nodes _ hsl]
    rw [List.getElem?_eq_getElem hsl] at hc2
    simp only [Option.some.injEq] at hc2
    rw [hc2]; rfl
  exact acceptEntry_of_pending crypto h1 (hP e2) hin ⟨hsl, hsp⟩ hp hvc hsrc hsv
    hnv' _

theorem rearm_idem (X : Option Time) (T : Time) :
    AbstractHSViewChangeVote.rearm (some (AbstractHSViewChangeVote.rearm X T)) T =
      AbstractHSViewChangeVote.rearm X T := by
  cases X with
  | none => simp [AbstractHSViewChangeVote.rearm]
  | some p => by_cases hp : p < T <;> simp [AbstractHSViewChangeVote.rearm, hp]

theorem entryreach_next_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (hc : Codec.Invertible codec)
    (st : HSViewChangeNetwork.State) (dest : NodeID) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (hdir : crypto.directory addr = (st.nodes[dest]!.get h.2.1).params.dir.dir)
    (hsize : (st.nodes[dest]!.get h.2.1).params.size = st.nodes.length)
    (hP : PendingMessagesInvar codec st) :
    EntryreachNextAt crypto addr codec cparams st (.local_ dest ctx l) := by
  delta EntryreachNextAt
  intro ast atr st' ast' hnodes hP' d
  have hst := nextState_local_eq crypto (addr := addr)
    (HSViewChangeVoteImplementation.program.handle codec) st dest ctx l h
  have hsh : (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).stable =
        st.sched.stable ∧
      (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).time =
        st.sched.time ∧
      (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).delay =
        st.sched.delay := by
    rcases l with _ | t | ⟨c, src, m, ps⟩ <;>
      simp only [EnumeratedNetwork.schedHandle] <;> (try split_ifs) <;> simp
  obtain ⟨node, node', hnd, hn', hsz', hstab, htime, hdel, hE⟩ :
      ∃ node node' : HSViewChangeVoteImplementation.Node LazySignature,
      st.nodes[dest]? = some (some node) ∧ st'.nodes = st.nodes.set dest (some node') ∧
      node'.params.size = node.params.size ∧
      st'.sched.stable = st.sched.stable ∧ st'.sched.time = st.sched.time ∧
      st'.sched.delay = st.sched.delay ∧
      pendingEntries codec st' d =
        (pendingEntries codec st d).filter (· ∈ (EnumeratedNetwork.schedHandle st.sched
          (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).pendingm) ∪
        (if st.sched.stable = true ∧ node.vproof.isNone ∧ node'.vproof.isSome ∧
            d < node'.params.size then
          {freshEntry codec st.sched.time d dest node'.vproof.get!.1}
        else ∅) := by
    have hE0 := pendingEntries_local crypto addr codec hc st dest ctx l h hdir d
    simp only [hsh] at hE0
    refine ⟨st.nodes[dest]!.get h.2.1, _, ?_, congrArg EnumeratedNetwork.State.nodes hst,
      ?_, ?_, ?_, ?_, hE0⟩
    · rw [List.getElem?_eq_getElem h.1]
      simp [getElem!_pos st.nodes dest h.1]
    · show (HSViewChangeVoteImplementation.handleHelper codec _ _).1.params.size = _
      rw [handleHelper_params]
    all_goals
      simp only [st']
      rw [hst]
      simp only [EnumeratedNetwork.schedTransmit]
      split_ifs <;> simp [hsh]
  have hbase : atr.base = .local_ dest ctx l := NodeStep.filter_local_n st dest ctx l
  have hH := honest_interp codec cparams st d
  have hS : AbstractHSViewChangeVote.SendsEntry (validator crypto codec) crypto codec
      ast atr ↔ node.vproof.isNone ∧ node'.vproof.isSome := by
    unfold AbstractHSViewChangeVote.SendsEntry
    rw [hbase]
    dsimp only
    constructor
    · rintro ⟨n, hh, hnone, hsome⟩
      have h' := nextNodes_getElem? (validator crypto codec) crypto codec _ atr _ n hh
      rw [← hnodes] at h'
      obtain ⟨c', hc', hv'⟩ := interp_vproof codec cparams st' _ _ h'
      obtain ⟨c, hc0, hv⟩ := interp_vproof codec cparams st _ _ hh
      rw [hnd] at hc0
      cases hc0
      rw [hn'] at hc'
      simp [List.getElem?_set, h.1] at hc'
      subst hc'
      exact ⟨hv ▸ hnone, hv' ▸ hsome⟩
    · rintro ⟨hnone, hsome⟩
      have hh : HonestNode ast.nodes dest (interpretNode codec cparams st dest node) := by
        show (ProofBuilder.interpretNodes interpretNode codec cparams st)[dest]? = _
        rw [interpretNodes_getElem?, hnd]
        rfl
      refine ⟨_, hh, hnone, ?_⟩
      have h' := nextNodes_getElem? (validator crypto codec) crypto codec _ atr _ _ hh
      rw [← hnodes] at h'
      obtain ⟨c', hc', hv'⟩ := interp_vproof codec cparams st' _ _ h'
      rw [hn'] at hc'
      simp [List.getElem?_set, h.1] at hc'
      subst hc'
      rw [hv']
      exact hsome
  have hhon' : (d < st'.nodes.length ∧ st'.nodes[d]!.isSome = true) ↔
      (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
    rw [hn', List.length_set, set_isSome _ _ _ _ h.2.1]
  unfold AbstractHSViewChangeVote.entryreachAt
  by_cases hd : ∃ n, HonestNode ast.nodes d n
  · have hd' := hH.1 hd
    rw [if_neg (not_not.2 hd)]
    by_cases hs : st.sched.stable = true
    · have hs2 : ast.stable = true ∧ st'.sched.stable = true := ⟨hs, by rw [hstab]; exact hs⟩
      rw [if_neg (not_not.2 hs2)]
      have hI' : interpretEntryreach codec st' d =
          earliestEntry (pendingEntries codec st' d) st.sched.delay := by
        unfold interpretEntryreach
        rw [if_pos (hhon'.2 hd'), hdel]
      have hI0 : interpretEntryreach codec st d =
          earliestEntry (pendingEntries codec st d) st.sched.delay := by
        unfold interpretEntryreach
        rw [if_pos hd']
      have hnd' : (st.nodes[dest]!.get h.2.1) = node := by
        rw [List.getElem?_eq_getElem h.1] at hnd
        simp only [getElem!_pos st.nodes dest h.1, Option.some.injEq] at hnd ⊢
        simp [hnd]
      have hdsz : d < node'.params.size := by
        rw [hsz', ← hnd', hsize]; exact hd'.1
      have hcr : ∀ e ∈ (pendingEntries codec st d).filter (· ∈ (EnumeratedNetwork.schedHandle
          st.sched (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).pendingm),
          e.created ≤ st.sched.time := fun e he =>
        ((hP e) (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1).2.1
      have hfr : ∀ e ∈ ({freshEntry codec st.sched.time d dest node'.vproof.get!.1} :
          Finset EnumeratedNetwork.MessageEvent), e.created = st.sched.time := by
        intro e he
        rw [Finset.mem_singleton.1 he]
        rfl
      by_cases hDel : AbstractHSViewChangeVote.DeliversEntry (validator crypto codec)
          crypto atr d ∧ (interpretEntryreach codec st d).isSome
      · rw [if_pos hDel]
        have hw := witnessed_interpret hP' d
        rw [htime, hdel] at hw
        have hw' : AbstractHSViewChangeVote.witnessed (interpretEntryreach codec st') d
            ast.time ast.delay = interpretEntryreach codec st' d := hw
        rw [hw']
        have hKey : AbstractHSViewChangeVote.ContextStep ast atr →
            (∃ e ∈ pendingEntries codec st d, e ∉ (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).pendingm) →
            ∃ n, HonestNode ast.nodes d n ∧
              (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec
                ast atr d n).vproof.isSome := by
          rintro hcs ⟨e, he, hout⟩
          have hdd : dest = d := by
            have h0 := hDel.1.1
            rw [hbase] at h0
            exact h0
          subst hdd
          obtain ⟨n, hn⟩ := hd
          refine ⟨n, hn, ?_⟩
          obtain ⟨c, hc0, hv⟩ := interp_vproof codec cparams st _ _ hn
          rw [hnd] at hc0
          cases hc0
          by_cases hpre : node.vproof.isSome
          · have h' := nextNodes_getElem? (validator crypto codec) crypto codec _ atr _ _ hn
            rw [← hnodes] at h'
            obtain ⟨c', hc', hv'⟩ := interp_vproof codec cparams st' _ _ h'
            rw [hn'] at hc'
            simp [List.getElem?_set, h.1] at hc'
            subst hc'
            rw [hv']
            have hm : st.nodes[dest]!.get!.vproof.isSome →
                st'.nodes[dest]!.get!.vproof.isSome :=
              (nextNode_monotone crypto (addr := addr) codec st
                (.local_ dest ctx l) dest h.1 h.2.1).2.2.2.2.1
            have hget : st.nodes[dest]!.get! = node := by
              simp [getElem!_def, hnd]
            have hget' : st'.nodes[dest]!.get! = node' := by
              rw [hn']
              simp [getElem!_def, List.getElem?_set, h.1]
            rw [hget, hget'] at hm
            exact hm hpre
          · have hnv : n.vproof.isNone := by rw [hv]; simpa using hpre
            obtain ⟨ctx', presigs, htr, -⟩ := schedHandle_removes st.sched _ e
              (Finset.mem_filter.1 he).1 hout
            cases htr
            exact relay_deliver_enters crypto codec cparams hc st hP _ _ _
              _ e he hcs n hn hnv
        have hKept : (if (∃ n, HonestNode ast.nodes d n ∧
              (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec
                ast atr d n).vproof.isSome) ∨ ¬ AbstractHSViewChangeVote.ContextStep ast atr
            then interpretEntryreach codec st' d else interpretEntryreach codec st d) =
            interpretEntryreach codec st' d := by
          by_cases hC : (∃ n, HonestNode ast.nodes d n ∧
              (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec
                ast atr d n).vproof.isSome) ∨ ¬ AbstractHSViewChangeVote.ContextStep ast atr
          · rw [if_pos hC]
          rw [if_neg hC]
          have hcs : AbstractHSViewChangeVote.ContextStep ast atr :=
            Classical.byContradiction fun hn => hC (Or.inr hn)
          have hdd : dest = d := by
            have h0 := hDel.1.1
            rw [hbase] at h0
            exact h0
          have hkeep' : (pendingEntries codec st d).filter (· ∈ (EnumeratedNetwork.schedHandle
              st.sched (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).pendingm) =
              pendingEntries codec st d := by
            apply Finset.filter_true_of_mem
            intro e he
            by_contra hout
            exact hC (Or.inl (hKey hcs ⟨e, he, hout⟩))
          have hfresh : ¬ (st.sched.stable = true ∧ node.vproof.isNone ∧ node'.vproof.isSome ∧
              d < node'.params.size) := by
            rintro ⟨-, h1, h2, -⟩
            have hG := hS.2 ⟨h1, h2⟩
            unfold AbstractHSViewChangeVote.SendsEntry at hG
            rw [hbase] at hG
            try dsimp only at hG
            obtain ⟨n, hn, -, hn2⟩ := hG
            subst hdd
            exact hC (Or.inl ⟨n, hn, hn2⟩)
          rw [hI', hI0, hE, hkeep', if_neg hfresh, Finset.union_empty]
        rw [hKept]
        by_cases hG : AbstractHSViewChangeVote.SendsEntry (validator crypto codec) crypto
            codec ast atr
        · rw [if_pos hG]
          have hG' := hS.1 hG
          rw [hI', hE, if_pos ⟨hs, hG'.1, hG'.2, hdsz⟩,
            earliestEntry_union_fresh hcr (Finset.singleton_nonempty _) hfr]
          exact congrArg some (rearm_idem _ _).symm
        · rw [if_neg hG]
      · rw [if_neg hDel]
        have hkeep : (pendingEntries codec st d).filter (· ∈ (EnumeratedNetwork.schedHandle
            st.sched (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce)).pendingm) =
            pendingEntries codec st d := by
          apply Finset.filter_true_of_mem
          intro e he
          by_contra hout
          apply hDel
          obtain ⟨hm, hed, -, -, p, hp⟩ := Finset.mem_filter.1 he
          refine ⟨?_, ?_⟩
          · have := deliversEntry_of_removed (validator crypto codec) crypto codec
              (validator_entry_enc crypto codec hc) atr st.sched e hm
              (by rw [hbase]; exact hout) hp
            rwa [hed] at this
          · rw [interpretEntryreach_isSome hd']
            exact ⟨e, he⟩
        rw [hkeep] at hcr
        by_cases hG : AbstractHSViewChangeVote.SendsEntry (validator crypto codec) crypto
            codec ast atr
        · rw [if_pos hG]
          have hG' := hS.1 hG
          rw [hI', hE, hkeep, if_pos ⟨hs, hG'.1, hG'.2, hdsz⟩,
            earliestEntry_union_fresh hcr (Finset.singleton_nonempty _) hfr, hI0]
          rfl
        · rw [if_neg hG, hI', hE, hkeep,
            if_neg (fun hc => hG (hS.2 ⟨hc.2.1, hc.2.2.1⟩)), Finset.union_empty, hI0]
    · rw [if_pos (fun h => hs h.1)]
      exact interpretEntryreach_unstable hP' (by rw [hstab]; simpa using hs) d
  · rw [if_pos hd]
    unfold interpretEntryreach
    rw [if_neg]
    exact fun h' => hd (hH.2 (hhon'.1 h'))

theorem entryreach_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hc : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    EntryreachNextAt crypto addr codec cparams st tr := by
  have hP : PendingMessagesInvar codec st := h2.2.2.1
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact entryreach_next_global crypto addr codec cparams st g hP
  · by_cases h : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
    · have hn : HonestNode st.nodes dest (st.nodes[dest]!.get h.2.1) := by
        show st.nodes[dest]? = _
        rw [List.getElem?_eq_getElem h.1]
        simp [getElem!_pos st.nodes dest h.1]
      have hdd := hD dest _ hn
      refine entryreach_next_ok crypto addr codec cparams hc st dest ctx l h hdd.1.symm ?_ hP
      have hni := h2.1 dest ⟨h.1, h.2.1⟩
      have hg : ∀ (o : Option (HSViewChangeVoteImplementation.Node LazySignature))
          (hs : o.isSome = true), o.get hs = o.get! := by
        intro o hs
        cases o
        · simp at hs
        · rfl
      rw [hg]
      exact hni.2.2.1
    · exact entryreach_next_bad crypto addr codec cparams st dest ctx l h hP

theorem interpretEntryreach_global {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (g : EnumeratedNetwork.GlobalTransition) :
    interpretEntryreach codec (EnumeratedNetwork.nextState crypto addr
      (HSViewChangeVoteImplementation.program.handle codec) st (.global g)) =
    interpretEntryreach codec st := by
  have hglob : (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st (.global g)).nodes =
          st.nodes ∧
      (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st
          (.global g)).sched.pendingm = st.sched.pendingm ∧
      (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st
          (.global g)).sched.delay = st.sched.delay := by
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.global g : HSViewChangeNetwork.Transition Nonce) <;>
      cases g <;>
      simp [EnumeratedNetwork.nextState, hok]
  funext d
  simp only [interpretEntryreach, pendingEntries, hglob.1, hglob.2.1, hglob.2.2]

theorem local_stable_r {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (d : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) : (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ d ctx l)).sched.stable = st.sched.stable := by
  unfold EnumeratedNetwork.nextState
  split
  · rcases l with _ | t | _ <;> simp [EnumeratedNetwork.schedHandle]; split_ifs <;> rfl
  · simp only [EnumeratedNetwork.schedTransmit]
    rcases
        l with _
                | t | _ <;> simp [EnumeratedNetwork.schedHandle] <;> (try split_ifs) <;> rfl

theorem reachable_extra_entryreach {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    ast'.nodes = AbstractHSViewChangeVote.nextNodes (validator crypto codec)
        crypto codec ast atr →
    PendingMessagesInvar codec st' →
    ast'.extra.entryreach = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.entryreach := by
  have hE := entryreach_next crypto (addr := addr) codec cparams st tr h1 h2 hD
  cases tr with
  | global g =>
    intro ast ftr atr st' ast' _hnodes _hP'
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    obtain ⟨g', hg'⟩ := NodeStep.filter_global_n (C := HSViewChangeVoteAPI.Context)
      (NN := Nonce) st g
    have hb : atr.base = .global g' := hg'
    rw [AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hb]
    exact interpretEntryreach_global crypto addr codec st g
  | local_ dest ctx l =>
    intro ast ftr atr st' ast' hnodes hP'
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    have hb : atr.base = .local_ dest ctx l := NodeStep.filter_local_n st dest ctx l
    have hs := local_stable_r crypto (addr := addr) codec st dest ctx l
    funext d
    by_cases hdh : ∃ n, HonestNode ast.nodes dest n
    · have hEd := hE hnodes hP' d
      rw [hs] at hEd
      show interpretEntryreach codec st' d = _
      rw [hEd]
      unfold AbstractHSViewChangeVote.nextBase
      simp only [hb]
      rw [if_pos hdh]
      rfl
    · have hok : ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) :=
        fun h => hdh ((honest_interp codec cparams st dest).2 ⟨h.1, h.2.1⟩)
      show interpretEntryreach codec st' d = _
      rw [entryreach_bad_same crypto addr codec st dest ctx l hok d]
      unfold AbstractHSViewChangeVote.nextBase
      simp only [hb]
      rw [if_neg hdh]
      rfl

end HSViewChangeRemoveNetwork
