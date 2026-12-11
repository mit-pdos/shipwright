import Lib4.ViewChangeVote.Deadline

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ViewChangeRemoveNetwork

theorem handle_monotone_message_e
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (node : ViewChangeVoteImplementation.Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : ViewChangeVoteAPI.Context) (emsg : Runtime.Message)
    (esigs : List Signature)
    (res : ViewChangeVoteImplementation.Node LazySignature × Buffer)
    (hres : ViewChangeVoteImplementation.handleHelper codec node
      ⟨sys, env, ctx, .message emsg esigs⟩ = res) :
    res.1.params = node.params ∧ (node.send.isSome → res.1.send.isSome) ∧
    (node.vproof.isSome → res.1.vproof.isSome) ∧
      (∀ k, k ∈ node.votes → k ∈ res.1.votes) := by
  unfold ViewChangeVoteImplementation.handleHelper at hres
  dsimp only at hres
  split at hres
  · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  split at hres
  · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rename_i src raw proof hdec
  by_cases c1 : src ∈ node.votes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)] at hres
    subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)] at hres
  by_cases c2 : src ≥ node.params.size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)] at hres
    subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)] at hres
  by_cases c3 : esigs.length ≠ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)] at hres
    subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)] at hres
  split at hres
  next pcert hraw =>
    generalize (sys.verify src raw esigs[0]! () &&
      (if node.vproof.isSome = true then RuntimeLibrary.futureTrue
        else ctx.checkViewProof proof) ()) = b1 at hres
    cases b1
    · rw [ite_eq_right_of_eq_false _ _ (by simp)] at hres
      subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hres
    generalize (!(!pcert.isSome || ((if pcert.isSome = true then ctx.checkPrepareCertificate
      pcert.get! else RuntimeLibrary.futureNone) ()).isSome)) = b2 at hres
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hres
      generalize (Quorum.superminority node.params.size
        (node.voters ++
          [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
          ViewChangeVoteImplementation.Record))]).length &&
          node.send.isNone) = b3 at hres
      cases b3
      · simp only [Bool.false_eq_true, ↓reduceIte] at hres
        subst hres
        exact ⟨rfl, id, fun h => by simp only [h, ite_true],
          fun k hk => (Dafny.Map.mem_insert _ _ _ _).2 (Or.inr hk)⟩
      · simp only [↓reduceIte] at hres
        subst hres
        exact ⟨rfl, fun _ => rfl, fun h => by simp only [h, ite_true],
          fun k hk => (Dafny.Map.mem_insert _ _ _ _).2 (Or.inr hk)⟩
    · simp only [↓reduceIte] at hres
      subst hres
      exact ⟨rfl, id, fun h => by simp only [h, ite_true], fun _ h => h⟩
  · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩

theorem handle_monotone_aux_e
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (node : ViewChangeVoteImplementation.Node LazySignature)
    (rt : NodeRuntime.Input Buffer ViewChangeVoteAPI.Context LazySignature)
    (res : ViewChangeVoteImplementation.Node LazySignature × Buffer)
    (hres : ViewChangeVoteImplementation.handleHelper codec node rt = res) :
    res.1.params = node.params ∧ (node.send.isSome → res.1.send.isSome) ∧
    (node.vproof.isSome → res.1.vproof.isSome) ∧
      (∀ k, k ∈ node.votes → k ∈ res.1.votes) := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · unfold ViewChangeVoteImplementation.handleHelper at hres
    dsimp only at hres
    split at hres
    · split_ifs at hres <;> subst hres
      · exact ⟨rfl, id, fun _ => rfl, fun _ h => h⟩
      · exact ⟨rfl, id, fun _ => rfl, fun _ h => h⟩
      · exact ⟨rfl, id, id, fun _ h => h⟩
    · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  · subst hres
    unfold ViewChangeVoteImplementation.handleHelper
    dsimp only
    generalize
      (node.send.isNone && ProtocolDefinitions.expired node.params.duration0
      node.params.size node.params.view (if node.vproof.isNone = true then
        if etime > node.time then etime else node.time else node.start)
        (if etime > node.time then etime else node.time) &&
            node.vproof.isSome) = b1
    generalize
      (node.send.isSome && ProtocolDefinitions.expired node.params.duration0
      node.params.size node.params.view node.sent
        (if etime > node.time then etime else node.time)
        && node.vproof.isSome) = b2
    cases h0 : node.vproof.isSome <;> cases b1 <;> cases b2 <;> simp [h0]
  · exact handle_monotone_message_e codec node sys env ctx emsg esigs res hres

theorem node_step_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State)
    (tr : ViewChangeNetwork.Transition Nonce) (i : Nat)
    (n : ViewChangeVoteImplementation.Node LazySignature)
    (hn : st.nodes[i]! = some n) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (ViewChangeVoteImplementation.program.handle codec) st tr
    ∃ n', st'.nodes[i]! = some n' ∧ n'.params = n.params ∧
      (n.send.isSome = true → n'.send.isSome = true) ∧
      (n.vproof.isSome = true → n'.vproof.isSome = true) ∧
      (∀ k, k ∈ n.votes → k ∈ n'.votes) := by
  intro st'
  by_cases hloc : ∃ ctx l, tr = .local_ i ctx l ∧ EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨ctx, l, rfl, hok⟩ := hloc
    refine ⟨_, NodeStep.local_step_handle_n crypto (addr := addr) codec st i ctx l n hok.1 hn
      hok,
      ?_⟩
    exact handle_monotone_aux_e codec n _ _ rfl
  · refine ⟨n, ?_, rfl, id, id, fun _ h => h⟩
    rcases tr with g | ⟨dest, ctx, l⟩
    · rw [(NodeStep.other_step_n crypto (addr := addr) codec st (.global g) i trivial).1, hn]
    · by_cases hid : i = dest
      · subst hid
        have hnok : ¬ EnumeratedNetwork.TransitionOk st (.local_ i ctx l) :=
            fun h => hloc ⟨ctx, l, rfl, h⟩
        have : st'.nodes = st.nodes := by
          simp only [st']
          unfold EnumeratedNetwork.nextState
          rw [dite_eq_left_of_eq_true (eq_true hnok)]
          split <;> rfl
        rw [this, hn]
      · rw [(NodeStep.other_step_n crypto (addr := addr) codec st
            (.local_ dest ctx l) i hid).1, hn]

theorem honestNodes_step_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (ViewChangeVoteImplementation.program.handle codec) st tr
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes := by
  intro st'
  have hl := NodeStep.ns_length_n (addr := addr) crypto codec st tr
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, st', hl]
  · intro i h1 h2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    have hi : i < st.nodes.length := by simpa [EnumeratedNetwork.honestNodes] using h2
    have := NodeStep.ns_is_some_n (addr := addr) crypto codec st tr i
    rw [getElem!_pos _ i (by rw [hl]; exact hi), getElem!_pos _ i hi] at this
    exact this

theorem signed_step_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce) :
    st.sched.signed ⊆ (EnumeratedNetwork.nextState crypto
          addr (ViewChangeVoteImplementation.program.handle codec) st
          tr).sched.signed := by
  have hh : ∀ t : ViewChangeNetwork.Transition Nonce,
      (EnumeratedNetwork.schedHandle st.sched t).signed = st.sched.signed := by
    intro t
    unfold EnumeratedNetwork.schedHandle
    split
    · rfl
    · split_ifs <;> rfl
    · rfl
  rcases NetworkSimplification.next_sched crypto
    addr (ViewChangeVoteImplementation.program.handle codec)
    st tr with h | ⟨buf, src, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · simp only [EnumeratedNetwork.next] at h; rw [h, hh]
  · simp only [EnumeratedNetwork.next] at h; rw [h]
    unfold EnumeratedNetwork.schedTransmit
    split
    · simp only [hh]; exact Finset.subset_union_left
    · simp only [hh]; exact Finset.subset_union_left
  · simp only [EnumeratedNetwork.next] at h; rw [h]
  · simp only [EnumeratedNetwork.next] at h; rw [h]

theorem params_step_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (ViewChangeVoteImplementation.program.handle codec) st tr
    interpretParams st'.nodes = interpretParams st.nodes := by
  intro st'
  have hs : AbstractViewChangeVote.seqHonest st'.nodes =
      AbstractViewChangeVote.seqHonest st.nodes :=
    honestNodes_step_e crypto (addr := addr) codec st tr
  have hl : st'.nodes.length = st.nodes.length :=
      NodeStep.ns_length_n crypto (addr := addr) codec st tr
  unfold interpretParams
  simp only [hs, hl]
  generalize SeqUtil.find (AbstractViewChangeVote.seqHonest st.nodes) = id
  have hsome := NodeStep.ns_is_some_n (addr := addr) crypto codec st tr id
  simp only [st'] at hsome ⊢
  rw [hsome]
  by_cases hc : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.2
    obtain ⟨n', hn', hp, -⟩ := node_step_e crypto (addr := addr) codec st tr id n hn
    simp only [hc, hn, hn', Option.get!_some, hp]
  · simp only [hc, ↓reduceIte]

theorem extract_mono_e {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (priv priv' : Private) (pcertx : ValueCertificate → Option ViewValue)
    (vproof : ViewProof) (hl : priv'.nodes.length = priv.nodes.length)
    (hok : ∀ cert, ExtractPrepareCertificateAllVotersOk crypto
      priv pcertx cert →
      ExtractPrepareCertificateAllVotersOk crypto priv' pcertx cert)
    (h : (extractPrepareCertificateHelper crypto codec priv pcertx
        vproof).isSome) :
    extractPrepareCertificateHelper crypto codec priv pcertx vproof =
      extractPrepareCertificateHelper crypto codec priv' pcertx vproof := by
  unfold extractPrepareCertificateHelper at h ⊢
  rw [hl]
  generalize ViewChangeVoteImplementation.decodeCertificate codec vproof =
      oc at h ⊢
  rcases oc with _ | cert
  · simp at h
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.get!_some] at h ⊢
  by_cases c2 : Quorum.supermajority priv.nodes.length
      (ViewChangeVoteImplementation.voterIDs cert.voters).card = true
  · simp only [c2, not_true_eq_false, ↓reduceIte] at h ⊢
    by_cases c3 :
        ViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
        cert.voters ≥ cert.voters.length
    · simp [c3] at h
    simp only [c3, ↓reduceIte] at h ⊢
    by_cases c4 : ExtractPrepareCertificateAllVotersOk crypto priv pcertx cert
    · simp only [c4, hok _ c4, true_and]
    · simp [c4] at h
  · simp [c2] at h

theorem priv_mono_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (ViewChangeVoteImplementation.program.handle codec) st tr
    AbstractViewChangeVote.CheckCertificateMonotonic
      (extractPrepareCertificate crypto codec)
      (interpretPrivate st.nodes st.sched.signed)
        (interpretPrivate st'.nodes st'.sched.signed) := by
  intro st' pcertx vproof h
  have hl : st'.nodes.length = st.nodes.length :=
      NodeStep.ns_length_n crypto (addr := addr) codec st tr
  have hh : EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes :=
    honestNodes_step_e crypto (addr := addr) codec st tr
  have hsg := signed_step_e (addr := addr) crypto codec st tr
  apply extract_mono_e crypto codec _ _ pcertx vproof
      (by simp [interpretPrivate, hl]) _ h
  intro cert hc idx hidx
  obtain ⟨a, b, c⟩ := hc idx hidx
  refine ⟨by simp only [interpretPrivate] at a ⊢; rw [hl]; exact a, ?_, c⟩
  have b' := of_decide_eq_true b
  simp only [interpretPrivate, EnumeratedNetwork.verify] at b' ⊢
  apply decide_eq_true
  rw [hh]
  exact ⟨b'.1, fun hx => hsg (b'.2 hx)⟩

theorem abs_nodes_bridge_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (cparams : List (Option ViewChangeVoteAPI.Parameters))
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition ViewChangeVoteAPI.Context Nonce
        (AbstractViewChangeVote.ExtraTransition Private) :=
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractViewChangeVote.TickOk
      (AbstractViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).nodes =
      AbstractViewChangeVote.nextNodes (validator crypto codec) crypto
        codec ast atr := by
  intro ast atr
  rw [NodeStep.abs_nextNodes_n]
  rcases tr with g | ⟨dest, ctx, l⟩
  · obtain ⟨g', hg'⟩ :=
        NodeStep.filter_global_n (C := ViewChangeVoteAPI.Context)
        (NN := Nonce) st g
    simp only [atr, hg', AbstractViewChangeVote.nextNodes_old]
  · simp only [atr, NodeStep.filter_local_n,
        AbstractViewChangeVote.nextNodes_old]
    apply List.ext_getElem!_option
    · split_ifs <;> simp [ProofBuilder.nextNodes]
    intro i hi
    have hi' :
        i < ast.nodes.length := by simpa [ProofBuilder.nextNodes] using hi
    rw [NodeStep.abs_nextNodes_get_n _ _ _ i hi']
    split_ifs with hv
    · rw [List.getElem!_set_option]
      by_cases hid : dest = i
      · subst hid
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv.2
        simp only [hi', and_self, ↓reduceIte, ha, Option.get!_some,
          AbstractViewChangeVote.nextNode]
      · simp only [hid, false_and, ↓reduceIte]
        rcases ast.nodes[i]! with _ | a
        · rfl
        · simp [AbstractViewChangeVote.nextNode, Ne.symm hid]
    · rcases ha : ast.nodes[i]! with _ | a
      · rfl
      · have hid : i ≠ dest := by rintro rfl; exact hv ⟨hi', by simp [ha]⟩
        simp [AbstractViewChangeVote.nextNode, hid]

theorem no_step_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce)
    (h : ∀ dest ctx l, tr = .local_ dest ctx l →
      ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (ViewChangeVoteImplementation.program.handle codec) st tr
    st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
  intro st'
  unfold st' EnumeratedNetwork.nextState
  split
  · split
    · exact ⟨rfl, by simp [EnumeratedNetwork.schedHandle]⟩
    · exact ⟨rfl, by simp only [EnumeratedNetwork.schedHandle]; split_ifs <;> rfl⟩
    · exact ⟨rfl, rfl⟩
  next hok =>
    split
    next g _ _ => rcases g <;> exact ⟨rfl, rfl⟩
    next dest ctx l _ hok' =>
      have hok'' := of_not_not hok'
      exact absurd ⟨hok''.1, hok''.2.1⟩ (h dest ctx l rfl)

theorem nextExtra_eq_e {ES ET N C NN : Type}
    (tickOk : ProofBuilder.AbstractState ES N → Prop)
    (ne : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → ES)
    (nn : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (ast : ProofBuilder.AbstractState ES N)
    (atr : AbstractNetwork.Transition C NN ET)
    (hg : ∀ g, atr.base = .global g → ne ast atr = ast.extra) :
    (ProofBuilder.next tickOk ne nn ast atr).extra = ne ast atr := by
  unfold ProofBuilder.next
  rcases h : atr.base with g | ⟨dest, ctx, l⟩
  · have := hg g h
    split_ifs
    · exact this.symm
    · rcases g <;> simp [this]
  · simp

theorem mem_ipce (nodes : List
        (Option (ViewChangeVoteImplementation.Node LazySignature)))
    (x : ValueCertificate × ViewValue) :
    x ∈ interpretPrepareCertificates nodes ↔
      ∃ id src, id < nodes.length ∧ nodes[id]!.isSome = true ∧
        src ∈ nodes[id]!.get!.votes ∧
        (nodes[id]!.get!.votes.get! src).1.pcert.isSome = true ∧
        x = ((nodes[id]!.get!.votes.get! src).1.pcert.get!,
            (nodes[id]!.get!.votes.get! src).2) := by
  simp only [interpretPrepareCertificates, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_range, Finset.mem_image, Dafny.Map.mem_keys]
  constructor
  · rintro ⟨id, ⟨-, hid, hs⟩, src, ⟨-, hsrc, hp⟩, rfl⟩
    exact ⟨id, src, hid, hs, hsrc, hp, rfl⟩
  · rintro ⟨id, src, hid, hs, hsrc, hp, rfl⟩
    exact ⟨id, ⟨hid, hid, hs⟩, src, ⟨hsrc, hsrc, hp⟩, rfl⟩

theorem ipc_set_e (nodes : List
        (Option (ViewChangeVoteImplementation.Node LazySignature)))
    (dest : Nat) (n r : ViewChangeVoteImplementation.Node LazySignature)
    (hd : dest < nodes.length) (hn : nodes[dest]! = some n) (src : Nat)
    (v : ViewChangeVoteImplementation.Record × ViewValue)
    (hv : r.votes = n.votes ∨
        (src ∉ n.votes ∧ r.votes = n.votes.insert src v)) :
    interpretPrepareCertificates (nodes.set dest (some r)) =
      interpretPrepareCertificates nodes ∪
        (if r.votes ≠ n.votes ∧
            v.1.pcert.isSome then {(v.1.pcert.get!, v.2)} else ∅) := by
  ext x
  rw [Finset.mem_union, mem_ipce, mem_ipce]
  simp only [List.length_set, List.getElem!_set_option]
  constructor
  · rintro ⟨id, s, hid, hs, hsrc, hp, rfl⟩
    by_cases hi : dest = id
    · subst hi
      simp only [hid, and_self, ↓reduceIte, Option.isSome_some,
          Option.get!_some] at hs hsrc hp ⊢
      rcases hv with hv | ⟨hnot, hv⟩
      · left
        refine ⟨dest, s, hid, by simp [hn], ?_⟩
        rw [hn, Option.get!_some, ← hv]
        exact ⟨hsrc, hp, rfl⟩
      · by_cases hs' : s = src
        · subst hs'
          right
          have hne : r.votes ≠ n.votes := by
            rw [hv]; intro h; apply hnot; rw [← h]; simp [Dafny.Map.mem_insert]
          have hget : r.votes.get! s = v := by rw [hv]; simp [Dafny.Map.get!]
          rw [hget] at hp ⊢
          simp [hne, hp]
        · left
          have hget : r.votes.get! s = n.votes.get! s := by
            rw [hv]; simp
                only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hs']
          rw [hv, Dafny.Map.mem_insert] at hsrc
          rcases hsrc with hsrc | hsrc
          · exact absurd hsrc hs'
          refine ⟨dest, s, hid, by simp [hn], ?_⟩
          rw [hn, Option.get!_some]
          rw [hget] at hp ⊢
          exact ⟨hsrc, hp, rfl⟩
    · simp only [hi, false_and, ↓reduceIte] at hs hsrc hp ⊢
      exact Or.inl ⟨id, s, hid, hs, hsrc, hp, rfl⟩
  · rintro (⟨id, s, hid, hs, hsrc, hp, rfl⟩ | hx)
    · by_cases hi : dest = id
      · subst hi
        rw [hn, Option.get!_some] at hsrc hp ⊢
        refine ⟨dest, s, hid, by simp [hid], ?_⟩
        simp only [hid, and_self, ↓reduceIte, Option.get!_some]
        rcases hv with hv | ⟨hnot, hv⟩
        · rw [hv]; exact ⟨hsrc, hp, rfl⟩
        · have hs' : s ≠ src := fun h => hnot (h ▸ hsrc)
          have hget : r.votes.get! s = n.votes.get! s := by
            rw [hv]; simp
                only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hs']
          rw [hget, hv, Dafny.Map.mem_insert]
          exact ⟨Or.inr hsrc, hp, rfl⟩
      · refine ⟨id, s, hid, ?_⟩
        simp only [hi, false_and, ↓reduceIte]
        exact ⟨hs, hsrc, hp, by trivial⟩
    · split_ifs at hx with hc
      · simp only [Finset.mem_singleton] at hx
        subst hx
        rcases hv with hv | ⟨hnot, hv⟩
        · exact absurd hv hc.1
        refine ⟨dest, src, hd, by simp [hd], ?_⟩
        simp only [hd, and_self, ↓reduceIte, Option.get!_some]
        have hget : r.votes.get! src = v := by rw [hv]; simp [Dafny.Map.get!]
        rw [hget, hv, Dafny.Map.mem_insert]
        exact ⟨Or.inl rfl, hc.2, rfl⟩
      · simp at hx

theorem handle_votes_non_msg_e {Env LazySig : Type}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (n : ViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env ViewChangeVoteAPI.Context LazySig)
    (he : match rt.evt with | .message _ _ => False | _ => True) :
    (ViewChangeVoteImplementation.handleHelper codec n rt).1.votes =
      n.votes := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases evt with _ | t | ⟨m, sg⟩
  · simp only [ViewChangeVoteImplementation.handleHelper]
    split
    · split <;> rfl
    · rfl
  · simp only [ViewChangeVoteImplementation.handleHelper]
    generalize (n.send.isNone && ProtocolDefinitions.expired n.params.duration0
      n.params.size n.params.view (if n.vproof.isNone = true then
        if t > n.time then t else n.time else n.start)
        (if t > n.time then t else n.time) && n.vproof.isSome) = b1
    generalize (n.send.isSome && ProtocolDefinitions.expired n.params.duration0
      n.params.size n.params.view n.sent (if t > n.time then t else n.time)
        && n.vproof.isSome) = b2
    generalize n.vproof.isSome = b0
    cases b0 <;> cases b1 <;> cases b2 <;> rfl
  · exact he.elim

theorem step_nodes_e {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State)
    (dest : Nat) (ctx : ViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ViewChangeVoteImplementation.Node LazySignature)
    (hn : st.nodes[dest]! = some n)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (hD : NodesAtDir crypto addr st) : (EnumeratedNetwork.nextState crypto
      addr (ViewChangeVoteImplementation.program.handle codec) st
      (.local_ dest ctx l)).nodes =
      st.nodes.set dest (some (ViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1) := by
  rw [nextState_local_eq crypto (addr := addr) _ st dest ctx l hok]
  have : st.nodes[dest]!.get hok.2.1 = n := by simp [hn]
  simp only [this, ViewChangeVoteImplementation.program,
    handle_procedures_at crypto (addr := addr) codec st hD dest n hn]

theorem reachable_extra_nextPrepareCertificates {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (cparams : List (Option ViewChangeVoteAPI.Parameters))
    (st : ViewChangeNetwork.State) (tr : ViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition ViewChangeVoteAPI.Context Nonce
        (AbstractViewChangeVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr (ViewChangeVoteImplementation.program.handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.nodes = AbstractViewChangeVote.nextNodes (validator crypto codec)
        crypto codec ast atr
    →
    ast'.extra.pcerts = (ProofBuilder.next AbstractViewChangeVote.TickOk
      (AbstractViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.pcerts := by
  have _h1 := h1
  have _h2 := h2
  intro ast ftr atr st' ast' _hnodes
  have hext : (ProofBuilder.next AbstractViewChangeVote.TickOk
      (AbstractViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra =
      AbstractViewChangeVote.nextBaseHelper (validator crypto codec) crypto
        codec ast atr := by
    apply nextExtra_eq_e
    intro g hg
    simp only [AbstractViewChangeVote.nextBase,
        AbstractViewChangeVote.nextBaseHelper_old, hg]
  rw [hext]
  have hl : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  by_cases hv : ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, rfl, hd, hs⟩ := hv
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hav : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
      refine ⟨by rw [hl]; exact hd, ?_⟩
      simp only [ast, ProofBuilder.interpretStateExtra]
      rw [NodeStep.interpretNodes_get_n codec cparams st dest hd, hn]; rfl
    have hanode :
        ast.nodes[dest]!.get! = interpretNode codec cparams st dest n := by
      simp only [ast, ProofBuilder.interpretStateExtra]
      rw [NodeStep.interpretNodes_get_n codec cparams st dest hd, hn]; rfl
    simp only [AbstractViewChangeVote.nextBaseHelper_old, atr, ftr,
      NodeStep.filter_local_n, hav,
      and_self, ↓reduceIte, AbstractViewChangeVote.nextExtra, hanode]
    have hipc : ast.extra.pcerts = interpretPrepareCertificates st.nodes := rfl
    rcases l with _ | etime | ⟨created, src0, msg, presigs⟩
    · have hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx .interrupt : ViewChangeNetwork.Transition Nonce) :=
            ⟨hd, hs, trivial⟩
      have hst := step_nodes_e crypto (addr := addr) codec st dest ctx _ n hn hok hD
      have hvo := handle_votes_non_msg_e codec n
        ({ sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
           env := ∅, ctx := ctx,
           evt := EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx
                (EnumeratedNetwork.LocalTransition.interrupt (Nonce := Nonce))) } :
          NodeRuntime.Input Buffer ViewChangeVoteAPI.Context LazySignature)
        trivial
      have hI := ipc_set_e st.nodes dest n _ hd hn 0 default (Or.inl hvo)
      simp only [hvo, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
          Finset.union_empty] at hI
      show interpretPrepareCertificates st'.nodes = _
      simp only [st']
      rw [hst, hI]
      simp only [AbstractViewChangeVote.updatePrepareCertificates,
        AbstractViewChangeVote.proxy, EnumeratedNetwork.transitionEvent, hipc]
    · have habs : AbstractViewChangeVote.updatePrepareCertificates
          (validator crypto codec) crypto
          (AbstractViewChangeVote.proxy (validator crypto codec) ast
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx (.timeout etime)))
            (interpretNode codec cparams st dest n))
          { base := .local_ dest ctx (.timeout etime),
            abs := interpretTransition crypto addr codec cparams st
              (.local_ dest ctx (.timeout etime)) } =
          interpretPrepareCertificates st.nodes := by
        simp only [AbstractViewChangeVote.updatePrepareCertificates,
          AbstractViewChangeVote.proxy, EnumeratedNetwork.transitionEvent, hipc]
      rw [habs]
      show interpretPrepareCertificates st'.nodes = _
      by_cases hle : etime ≤ st.sched.time
      · have hok : EnumeratedNetwork.TransitionOk st
            (.local_ dest ctx (.timeout etime) :
                ViewChangeNetwork.Transition Nonce) :=
          ⟨hd, hs, hle⟩
        have hst := step_nodes_e crypto (addr := addr) codec st dest ctx _ n hn hok hD
        have hvo := handle_votes_non_msg_e codec n
          ({ sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
                st.sched.signed
                (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
             env := ∅, ctx := ctx,
             evt := EnumeratedNetwork.transitionEvent crypto
              (.local_ dest ctx
                  (EnumeratedNetwork.LocalTransition.timeout (Nonce := Nonce) etime)) } :
            NodeRuntime.Input Buffer ViewChangeVoteAPI.Context
              LazySignature) trivial
        have hI := ipc_set_e st.nodes dest n _ hd hn 0 default (Or.inl hvo)
        simp only [hvo, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            Finset.union_empty] at hI
        simp only [st']
        rw [hst, hI]
      · have hnok : ¬ EnumeratedNetwork.TransitionOk st
            (.local_ dest ctx (.timeout etime) :
                ViewChangeNetwork.Transition Nonce) :=
          fun h => hle h.2.2
        have : st'.nodes = st.nodes := by
          simp only [st']
          unfold EnumeratedNetwork.nextState
          rw [dite_eq_left_of_eq_true (eq_true hnok)]
        rw [this]
    ·
      have hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx (.message created src0 msg presigs) :
          ViewChangeNetwork.Transition Nonce) := ⟨hd, hs, trivial⟩
      have hst := step_nodes_e crypto (addr := addr) codec st dest ctx _ n hn hok hD
      show interpretPrepareCertificates st'.nodes = _
      simp only [st']
      rw [hst]
      simp only [AbstractViewChangeVote.updatePrepareCertificates,
        AbstractViewChangeVote.proxy, EnumeratedNetwork.transitionEvent, hipc]
      set sigs := EnumeratedNetwork.signMessages crypto presigs src0 with hsigs
      set dd :=
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) with
        hdd
      have hvote : ∀ src raw proof, codec.dec msg = some (.vote src raw proof) →
          (validator crypto codec).vote msg sigs =
            if sigs.length = 1 ∧ EnumeratedNetwork.ValidSig crypto src raw sigs[0]! then
              (match codec.dec raw with
                | some (.rawVote pcert) =>
                  some
                      { src := src, raw := raw, pcert := pcert, proof := proof }
                | _ => none)
            else none := by
        intro src raw proof hdec
        simp only [validator, decodeVoteAnyway, hdec]
        by_cases c3 : sigs.length = 1
        · simp only [c3, ↓reduceIte, true_and]
          by_cases hvs : EnumeratedNetwork.ValidSig crypto src raw sigs[0]!
          · rcases codec.dec raw with _ | ⟨pc | _⟩ <;> simp
          · simp only [hvs, false_and, ↓reduceIte]
        · simp [c3]
      have hsame : interpretPrepareCertificates (st.nodes.set dest (some n)) =
          interpretPrepareCertificates st.nodes := by
        have := ipc_set_e st.nodes dest n n hd hn 0 default (Or.inl rfl)
        simpa using this
      have hpriv : ast.extra.priv = interpretPrivate st.nodes st.sched.signed :=
          rfl
      rcases hdec : codec.dec msg with _ | ⟨pc0 | ⟨src, raw, proof⟩⟩
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
            (by rw [hdec]; trivial), hsame]
        simp [validator, decodeVoteAnyway, hdec]
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
            (by rw [hdec]; trivial), hsame]
        simp [validator, decodeVoteAnyway, hdec]
      rw [hvote src raw proof hdec]
      by_cases c3 : sigs.length = 1
      swap
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; exact Or.inr (Or.inr (Or.inl c3))), hsame]
        simp [c3]
      rcases hraw : codec.dec raw with _ | ⟨pcert | _⟩
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; simp only [hraw]; exact Or.inr
               (Or.inr (Or.inr trivial))), hsame]
        simp
      swap
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; simp only [hraw]; exact Or.inr
               (Or.inr (Or.inr trivial))), hsame]
        simp
      have hadd : (validator crypto codec).Pcert' ast.extra.priv dest msg sigs
          ctx.checkPrepareCertificate ctx.checkViewProof ↔
          (src ∉ n.votes ∧ src < n.params.size ∧
            EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
              src raw sigs[0]! () = true ∧
            (pcert.isSome = true →
                (ctx.checkPrepareCertificate pcert.get! ()).isSome = true) ∧
            (n.vproof.isNone = true → ctx.checkViewProof proof () = true)) := by
        simp only [hpriv, validator, AddPrepareCertificate,
          interpretPrivate, hd, hn,
          Option.isSome_some, Option.get!_some, hdec, hraw, c3, true_and]
      have hne : ∀ v, src ∉ n.votes → n.votes.insert src v ≠ n.votes := by
        intro v hnot h; apply hnot; rw [← h, Dafny.Map.mem_insert];
            exact Or.inl rfl
      by_cases hvs : EnumeratedNetwork.ValidSig crypto src raw sigs[0]!
      swap
      · simp only [c3, hvs, and_false, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true, false_and]
        by_cases c1 : src ∈ n.votes
        · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
            (by rw [hdec]; exact Or.inl c1), hsame]
        by_cases c2 : src < n.params.size
        · rw [(NodeStep.handle_message_vote_n codec n _ msg sigs src raw proof
            pcert rfl hdec c1 c2 c3
            hraw).1 (fun hok => hvs (by
              have := hok.1
              simp only [idProcedures, EnumeratedNetwork.verify, decide_eq_true_eq]
                  at this
              exact this.1)), hsame]
        · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
            (by rw [hdec]; exact Or.inr (Or.inl (Nat.le_of_not_lt c2))), hsame]
      simp only [c3, hvs, and_self, ↓reduceIte, Option.isSome_some,
        Option.get!_some, true_and, hadd]
      by_cases c1 : src ∈ n.votes
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; exact Or.inl c1), hsame]
        simp [c1]
      by_cases c2 : src < n.params.size
      swap
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; exact Or.inr (Or.inl (Nat.le_of_not_lt c2))), hsame]
        simp [c2]
      have hV := NodeStep.handle_message_vote_n codec n
        ({ sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed dd,
           env := ∅, ctx := ctx, evt := Runtime.Event.message msg sigs } :
          NodeRuntime.Input Buffer ViewChangeVoteAPI.Context LazySignature)
        msg sigs src raw proof pcert rfl hdec c1 c2 c3 hraw
      have hvf : (idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          dd).verify = EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed := rfl
      simp only [hvf] at hV
      by_cases hok : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed src raw sigs[0]! () = true ∧
            (n.vproof.isSome = true ∨ ctx.checkViewProof proof () = true)
      swap
      · rw [hV.1 hok, hsame]
        have : ¬ (EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed src raw sigs[0]! () = true ∧
              (n.vproof.isNone = true → ctx.checkViewProof proof
                () = true)) := by
          rintro ⟨a, b⟩; apply hok; refine ⟨a, ?_⟩
          rcases hvp : n.vproof with _ | x
          · exact Or.inr (b (by rw [hvp]; rfl))
          · exact Or.inl rfl
        simp only [c1, not_false_eq_true, c2, true_and]
        split_ifs with hh <;> first | rfl | exact absurd ⟨hh.2.1, hh.2.2.2⟩ this
      obtain ⟨-, -, r3, r4⟩ := hV.2 hok
      have hokv :
          (n.vproof.isNone = true → ctx.checkViewProof proof () = true) := by
        intro h; rcases hok.2 with h' | h'
        · rw [Option.isNone_iff_eq_none] at h
          simp only [h, Option.isSome_none, Bool.false_eq_true] at h'
        · exact h'
      by_cases hcnt : pcert.isNone = true ∨
          (ctx.checkPrepareCertificate pcert.get! ()).isSome = true
      · have hvo := (r4 hcnt).2.2
        rw [ipc_set_e st.nodes dest n _ hd hn src _ (Or.inr ⟨c1, hvo⟩), hvo]
        simp only [ne_eq, hne _ c1, not_false_eq_true, true_and, c1, c2, hok.1]
        rcases hp : pcert with _ | pc
        · simp
        · have hcc : (ctx.checkPrepareCertificate pc ()).isSome = true := by
            rw [hp] at hcnt; simpa using hcnt
          simp only [hcc, Option.isSome_some, Option.get!_some,
              forall_const, ↓reduceIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨trivial, trivial, hokv⟩)]
      · have hvo := (r3 hcnt).2.2.2
        rw [ipc_set_e st.nodes dest n _ hd hn 0 default (Or.inl hvo), hvo]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            Finset.union_empty]
        have : ¬ (pcert.isSome = true →
            (ctx.checkPrepareCertificate pcert.get! ()).isSome = true) := by
          intro h; apply hcnt; rcases hp : pcert with _ | pc
          · simp
          · right; rw [hp] at h; exact h (by simp)
        simp only [this, false_and, and_false, ↓reduceIte]
  · have hns : ∀ dest ctx l, tr = .local_ dest ctx l →
        ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :=
      fun dest ctx l h hc => hv ⟨dest, ctx, l, h, hc⟩
    obtain ⟨hn1, -⟩ := no_step_e crypto (addr := addr) codec st tr hns
    have : ast'.extra.pcerts = ast.extra.pcerts := by
      simp only [ast', ast, ProofBuilder.interpretStateExtra, interpretExtra]
      simp only [st'] at hn1 ⊢
      rw [hn1]
    rw [this]
    rcases tr with g | ⟨dest, ctx, l⟩
    · obtain ⟨g', hg'⟩ :=
        NodeStep.filter_global_n (C := ViewChangeVoteAPI.Context)
        (NN := Nonce) st g
      simp only [AbstractViewChangeVote.nextBaseHelper_old, atr, ftr, hg']
    · have hnv :
          ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
        rintro ⟨hd, hs⟩
        apply hns dest ctx l rfl
        refine ⟨by rw [← hl]; exact hd, ?_⟩
        simp only [ast, ProofBuilder.interpretStateExtra] at hs
        rw [NodeStep.interpretNodes_get_n codec cparams st dest
            (by rw [← hl]; exact hd)] at hs
        rcases hn : st.nodes[dest]! with _ | n
        · rw [hn] at hs; simp at hs
        · simp
      simp only [AbstractViewChangeVote.nextBaseHelper_old, atr, ftr,
        NodeStep.filter_local_n, hnv, ↓reduceIte]

end ViewChangeRemoveNetwork
