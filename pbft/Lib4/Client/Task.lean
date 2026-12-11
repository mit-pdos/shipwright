import Framework.Link.Spec
import Lib4.Client.Query
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ClientRemoveNetwork

theorem tr_pending_new {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    ∀ mevt ∈ st'.sched.pendingm, mevt ∈ st.sched.pendingm ∨
      mevt.created = st.sched.time := by
  intro st' mevt h
  rcases (nextState_new crypto (addr := addr) codec st tr).1 mevt
      h with h | ⟨_, _, _, _, _, _, tx, _, _, -, rfl⟩
  · exact Or.inl h
  · exact Or.inr rfl

theorem tr_removed {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) (e : EnumeratedNetwork.MessageEvent)
    (h1 : e ∈ st.sched.pendingm)
    (h2 : e ∉ (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm) :
    SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF e) st tr := by
  have key : e ∉ (EnumeratedNetwork.schedHandle st.sched tr).pendingm := by
    intro hm; apply h2
    unfold EnumeratedNetwork.nextState
    split
    · split
      · exact hm
      · exact hm
      · exact h1
    · split
      next g _ _ => cases g <;> exact h1
      · rw [(schedTransmit_eq _ _ _ _).2.2.2.2.2]
        exact Finset.mem_union_left _ hm
  intro _
  unfold EnumeratedNetwork.schedHandle at key
  split at key
  · simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at key
    have := key h1
    subst this
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at key <;> (try split at key) <;> exact absurd h1 key
  · exact absurd h1 key

theorem tr_dget {K V : Type} [DecidableEq K]
    (m : Dafny.Map K (List V)) (d : K) :
    (if h : d ∈ m then m.get d h else []) = (m.get? d).getD [] := by
  split
  · rename_i h; simp [Dafny.Map.get_eq_get? m d h]
  · rename_i h; simp [(Dafny.Map.get?_eq_none_iff m d).2 h]

theorem tr_voters_prefix {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (i : Nat)
    (d : Runtime.Message) (hN : NodesInvar crypto addr codec st) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    ∃ sfx, (st'.nodes[i]!.get!.voters.get? d).getD [] =
      (st.nodes[i]!.get!.voters.get? d).getD [] ++ sfx := by
  intro st'
  rcases client_nextState_cases crypto (addr := addr) codec st
      tr with ⟨h, -, -⟩ | ⟨dest, ctx, l, rfl, hok, h⟩
  · exact ⟨[], by simp only [st', h, List.append_nil]⟩
  · simp only [st', h, getElem!_set_eq]
    split
    · rename_i hd; obtain ⟨rfl, -⟩ := hd
      simp only [Option.get!_some]
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0)
          st.nodes[dest]!.get! ctx
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        (hN dest ⟨hok.1, hok.2.1⟩).named with
        ⟨_, h, -⟩
            | ⟨_, _, -, -, -, -, h⟩ | ⟨_, _, -, -, -, h⟩ | ⟨_, -, -, -, -, h⟩ |
        ⟨_, -, -, -, h⟩ |
        ⟨_, _, _, -, -, -, -, h⟩
            | ⟨_, _, raw, _, _, -, -, -, -, -, -, -, -, h⟩ <;> rw [h]
      · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
      · simp only [Dafny.Map.get?_insert_eq, tr_dget]
        split
        · rename_i hr; subst hr; simp only [Option.getD_some]; exact ⟨_, rfl⟩
        · exact ⟨[], by simp⟩
    · exact ⟨[], by simp⟩

theorem tr_resp_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st)
    (s c : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (hs : s < st.nodes.length) (hsome : st.nodes[s]!.isSome = true)
    (he : e ∈ pendingResponsesBetween codec st.sched.pendingm s c) :
    e ∈ st.sched.pendingm ∧ e.src = s ∧ e.dest = c ∧ e.created ≤ st.sched.time ∧
    st.nodes[s]!.get!.sendrespval.isSome = true ∧
    let raw := codec.enc (.rawResponse st.nodes[s]!.get!.sendrespval.get!)
    codec.dec e.msg = some (.response s raw) ∧
    e.msg = codec.enc (.response s raw) ∧ e.sigs = [raw] ∧
    ({ src := s, msg := raw } : EnumeratedNetwork.Envelope) ∈ st.sched.signed := by
  simp only [pendingResponsesBetween, Finset.mem_filter] at he
  obtain ⟨hm, hsrc, hdst, -, hmatch⟩ := he
  subst hsrc
  have hp := hinv.2.2.2.1 e ⟨hm, hs, hsome⟩
  rcases hd : codec.dec
      e.msg with _ | ⟨val⟩ | ⟨msrc, raw⟩ | ⟨ov⟩ <;> rw [hd] at hmatch hp
  · exact absurd hmatch id
  · exact absurd hmatch id
  · obtain ⟨-, -, hr, hmsrc, hmsg, hsigs, hsig, hcr⟩ := hp
    have hv := hinv.2.2.1 ⟨e.src, raw⟩ ⟨hsig, hs, hsome⟩
    simp only at hv
    rcases hdr :
        codec.dec raw with _ | ⟨_⟩ | ⟨_, _⟩ | ⟨ov⟩ <;> rw [hdr] at hr hv
    all_goals try exact absurd hr id
    obtain ⟨-, hsr, hraw⟩ := hv
    subst hmsrc
    refine ⟨hm, rfl, hdst, hcr, hsr, ?_, ?_, ?_, ?_⟩
    · rw [← hraw]
    · rw [← hraw]; exact hmsg
    · rw [← hraw]; exact hsigs
    · rw [← hraw]; exact hsig
  · exact absurd hmatch id

theorem tr_nv_get (nodes : List (Option ClientImplementation.Node))
    (voters : List (NodeID × Signature)) :
    let hpart := AbstractClient.seqHonest nodes
    let vpart := voterPartition nodes.length voters
    let nv := Partition.compl_ (Partition.and_ hpart vpart) hpart
    nv.length = nodes.length ∧
    ∀ i, i < nodes.length →
      (nv[i]! = true ↔ nodes[i]!.isSome = true ∧ i ∉ voterIDs voters) := by
  intro hpart vpart nv
  have hl1 : hpart.length = nodes.length :=
      (AbstractClient.seqHonest_spec nodes).symm
  have hl2 : vpart.length = nodes.length := (voterPartition_spec _ _).symm
  have hsub := (Partition.and_sub hpart vpart (by rw [hl1, hl2])).1
  have hnv : nv = List.zipWith (fun a b => !a && b)
      (List.zipWith (· && ·) hpart vpart) hpart := by
    simp only [nv]
    rw [Partition.compl_eq hsub, Partition.and_eq (by rw [hl1, hl2])]
  refine ⟨by simp [hnv, hl1, hl2], fun i hi => ?_⟩
  rw [getElem!_pos nv i (by simp [hnv, hl1, hl2, hi]), getElem!_pos nodes i hi]
  simp only [hnv, List.getElem_zipWith]
  simp [hpart, vpart, EnumeratedNetwork.honestNodes, voterPartition,
      Dafny.Seq.getElem_gen, List.getElem_map]
  cases nodes[i] <;> simp

theorem tr_handle_response {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node)
    (ctx : ClientAPI.Context) (emsg : Runtime.Message) (esigs : List Signature)
    (src : NodeID) (raw : Runtime.Message) (ov : ViewValue)
    (hd : codec.dec emsg = some (.response src raw))
    (hr : codec.dec raw = some (.rawResponse ov))
    (hid : node.params.id = node.params.client)
    (hrec : src ∉ node.recvresp) (hsz : src < node.params.size)
    (hlen : esigs.length = 1)
    (hv : EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () = true)
    (hp : NodeNamed crypto addr honest node) :
    (ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := .message emsg esigs }).1.voters =
      node.voters.insert raw
        ((if h : raw ∈ node.voters then node.voters.get raw h else []) ++
            [(src, esigs[0]!)]) := by
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  have hs : src < honest.length := hp.2.1 ▸ hsz
  rw [hp.procedures]
  simp only [ClientImplementation.handleHelper, hd, hr, hid, hrec, hsz',
    hlen, ↓reduceIte, EnumeratedNetwork.nodeProcedures,
    EnumeratedNetwork.nodeVerify_of_lt crypto honest signed hs, hv, ne_eq,
    not_true_eq_false]

theorem tr_delivered_sig {Nonce : Type} (crypto : Cryptosystem Nonce)
    (presigs : List (EnumeratedNetwork.Message × Nonce)) (s : Nat) (m : EnumeratedNetwork.Message)
    (h : EnumeratedNetwork.presigsMessages presigs = [m]) :
    (EnumeratedNetwork.signMessages crypto presigs s).length = 1 ∧
    EnumeratedNetwork.ValidSig crypto s m
      (EnumeratedNetwork.signMessages crypto presigs s)[0]! := by
  have hl : presigs.length = 1 := by
    have := congrArg List.length h
    rw [EnumeratedNetwork.presigsMessages_spec] at this; simpa using this
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl
  simp only [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] at h
  simp at h
  refine ⟨by simp [EnumeratedNetwork.signMessages], p.2, ?_⟩
  simp [EnumeratedNetwork.signMessages, Dafny.Seq.gen, h]

theorem on_receive_response {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (oval : ViewValue) (evt : EnumeratedNetwork.MessageEvent)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) (h3 :
      let client := (interpretParams st.nodes).client
      client < st.nodes.length ∧
      st.nodes[client]!.isSome = true ∧
      st.nodes[client]!.get!.sendreqval.isSome = true)
    (h4 : SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF evt) st tr) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr

    let params := interpretParams st.nodes
    let client := params.client

    let rmsg := ClientImplementation.Message.rawResponse (oval := oval)
    let data := codec.enc rmsg

    let cnode := st.nodes[client]!.get!
    let cnode' := st'.nodes[client]!.get!

    let voters :=
        if h : data ∈ cnode.voters then cnode.voters.get data h else []
    let voters' :=
        if h : data ∈ cnode'.voters then cnode'.voters.get data h else []

    let hpart := AbstractClient.seqHonest st.nodes
    let hpart' := AbstractClient.seqHonest st'.nodes

    let vpart := voterPartition st.nodes.length voters
    let vpart' := voterPartition st'.nodes.length voters'

    let hvpart := Partition.and_ hpart vpart
    let hvpart' := Partition.and_ hpart' vpart'

    let nvpart := Partition.compl_ hvpart hpart
    let nvpart' := Partition.compl_ hvpart' hpart'

    let earliest := SeqUtil.find nvpart
    let earliest' := SeqUtil.find nvpart'

    (earliest = earliest' ∧ earliest < nvpart.length ∧
     nvpart[earliest]! = true ∧
     earliest < st.nodes.length ∧
     st.nodes[earliest]!.isSome = true ∧
     st.nodes[earliest]!.get!.sendrespval = some oval ∧
     evt ∈ pendingResponsesBetween codec st.sched.pendingm earliest client)
    →
    earliest ∈ voterIDs voters' := by
  intro st' params client rmsg data cnode cnode' voters voters' hpart hpart'
    vpart vpart' hvpart hvpart' nvpart nvpart' earliest earliest' hx
  obtain ⟨-, -, hnv, hen, hes, hresp, hevt⟩ := hx
  have hnotv : earliest ∉ voterIDs voters :=
    (((tr_nv_get st.nodes voters).2 earliest hen).1 hnv).2
  obtain ⟨hm, hsrc, hdst, -, -, hdec, hmsg, hsigs, hsigned⟩ :=
    tr_resp_facts crypto (addr := addr) codec cparams st h2 earliest client evt hen hes hevt
  simp only [hresp, Option.get!_some] at hdec hmsg hsigs hsigned
  have hddata : codec.dec data = some (.rawResponse oval) := dec_enc codec h1 _
  obtain ⟨hcl, hcs, hcp⟩ := h3
  have hci := h2.2.1 client ⟨hcl, hcs⟩
  have hcnm := hci.named
  obtain ⟨hc1, -, hc3, hc4, -, -, -, -, -, -, -, -, hc13, hc14, -⟩ := hci
  simp only [SimpleNetwork.Fair] at h4
  have hf := h4 hm
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hf.elim
  rcases l with _ | t | ⟨created, src, msg, presigs⟩
  · exact hf.elim
  · exact hf.elim
  obtain ⟨hdest, -, hsrc', hmsg', hpre⟩ := hf
  rw [hsigs] at hpre
  obtain ⟨hlen, hvalid⟩ := tr_delivered_sig crypto presigs src data hpre
  have hdc : dest = client := hdest.trans hdst
  subst hdc
  have hsrc'' : src = earliest := hsrc'.trans hsrc
  subst hsrc''
  have hok : EnumeratedNetwork.TransitionOk st
      (.local_ client ctx (.message created earliest msg presigs)) :=
    ⟨hcl, hcs, trivial⟩
  have hnode := nextState_local_node (addr := addr) crypto codec st client ctx _ hok
  have hrec : earliest ∉ cnode.recvresp := by
    intro hin
    obtain ⟨hdin, hvin⟩ := hc13 earliest hin
    obtain ⟨-, -, hnvi⟩ := hc14 _ hdin
    obtain ⟨p, hp, hp1⟩ := (voterIDs_mem _ _).1 hvin
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    have hfor := hnvi idx hidx
    obtain ⟨-, hraw, hver, -⟩ := hfor
    rw [getElem!_pos (cnode.voters.get! (cnode.recvresp.get! earliest).1) idx
        hidx, hp1] at hver
    have hsg :=
        verify_honest_signed crypto st.nodes st.sched.signed _ _ _ hver hen hes
    have hsv := h2.2.2.1 _ ⟨hsg, hen, hes⟩
    simp only at hsv
    obtain ⟨-, hsv⟩ := hsv
    revert hraw hsv
    rcases codec.dec (cnode.recvresp.get! earliest).1 with _ | ⟨_⟩ | ⟨_, _⟩ | ⟨ov'⟩ <;>
      simp only [IsEmpty.forall_iff]
    intro _ hsv
    rw [hresp, Option.get!_some] at hsv
    apply hnotv
    simp only [voters, tr_dget]
    rw [show data = (cnode.recvresp.get! earliest).1 from hsv.2.symm]
    have hmem : (cnode.voters.get? (cnode.recvresp.get! earliest).1).isSome :=
      (Dafny.Map.mem_iff_get?_isSome _ _).1 hdin
    rw [Option.isSome_iff_exists] at hmem
    obtain ⟨vs, hvs⟩ := hmem
    generalize (cnode.recvresp.get! earliest).1 = k at hvs hvin ⊢
    simp only [cnode] at hvs ⊢
    simp only [Dafny.Map.get!, hvs, Option.get!_some, Option.getD_some]
        at hvin ⊢
    exact hvin
  have hv : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed earliest data
      (EnumeratedNetwork.signMessages crypto presigs earliest)[0]! () = true := by
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq]
    exact ⟨hvalid, fun _ => hsigned⟩
  have hd' : codec.dec msg = some (.response earliest data) := by
    rw [hmsg']; exact hdec
  have hvoters := tr_handle_response crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
    st.sched.signed
    (if client ∈ st.sched.donet then st.sched.donet.get! client else 0) cnode
      ctx msg
    (EnumeratedNetwork.signMessages crypto presigs earliest) earliest data oval hd' hddata
    (hc4.trans hc1.symm) hrec (by rw [hc3]; exact hen) hlen hv hcnm
  have hcn : cnode' = _ := hnode
  simp only [voters', tr_dget, hcn]
  simp only [EnumeratedNetwork.transitionEvent] at hvoters ⊢
  rw [hvoters, Dafny.Map.get?_insert, Option.getD_some, voterIDs_mem]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

theorem tr_min_eq_of (xs : Finset Nat) (x : Nat) (hx : x ∈ xs)
    (hle : ∀ y ∈ xs, x ≤ y) : Set_.min_ xs = x := by
  have hc : xs.card ≠ 0 := Finset.card_ne_zero.mpr ⟨x, hx⟩
  have hs := Set_.min_spec xs
  simp only [hc, ↓reduceIte, Set_.boundedLess, decide_eq_true_eq] at hs
  exact le_antisymm (hs.2 x hx) (hle _ hs.1)

theorem tr_pick_mem {T : Type} (xs : Finset T) (y : T)
    (h : Set_.pick xs = some y) : y ∈ xs := by
  unfold Set_.pick at h
  split at h
  next hc =>
    cases h
    exact Classical.choose_spec (Finset.card_pos.mp hc)
  · cases h

theorem tr_pick_unique {T : Type} (xs : Finset T) (x : T) (hx : x ∈ xs)
    (hu : ∀ y ∈ xs, y = x) : Set_.pick xs = some x := by
  unfold Set_.pick
  have hc : xs.card > 0 := Finset.card_pos.mpr ⟨x, hx⟩
  simp only [hc, ↓reduceDIte]
  exact congrArg some (hu _ (Classical.choose_spec (Finset.card_pos.mp hc)))

theorem tr_pick_isSome {T : Type} (xs : Finset T) (x : T) (hx : x ∈ xs) :
    (Set_.pick xs).isSome = true := by
  unfold Set_.pick
  have hc : xs.card > 0 := Finset.card_pos.mpr ⟨x, hx⟩
  simp [hc]

theorem tr_mem_eventsCreatedAt (evts : Finset EnumeratedNetwork.MessageEvent) (m : Nat)
    (e : EnumeratedNetwork.MessageEvent) :
    e ∈ eventsCreatedAt evts m ↔ e ∈ evts ∧ e.created = m := by
  simp [eventsCreatedAt]

theorem tr_first_stays (evts evts' : Finset EnumeratedNetwork.MessageEvent) (t : Nat)
    (hsub : evts ⊆ evts') (hnew : ∀ e ∈ evts', e ∈ evts ∨ e.created = t)
    (hle : ∀ e ∈ evts, e.created ≤ t) (e : EnumeratedNetwork.MessageEvent)
    (he : e ∈ eventsCreatedAt evts (Set_.min_ (eventsCreated evts))) :
    e ∈ eventsCreatedAt evts' (Set_.min_ (eventsCreated evts')) := by
  rw [tr_mem_eventsCreatedAt] at he ⊢
  obtain ⟨he, hm⟩ := he
  refine ⟨hsub he, ?_⟩
  rw [hm]
  have hmin := Set_.min_mem_and_le (eventsCreated evts)
      ⟨e.created, Finset.mem_image_of_mem _ he⟩
  symm
  apply tr_min_eq_of
  · rw [← hm]; exact Finset.mem_image_of_mem _ (hsub he)
  · intro y hy
    simp only [eventsCreated, Finset.mem_image] at hy
    obtain ⟨e', he', rfl⟩ := hy
    rcases hnew e' he' with h | h
    · exact hmin.2 _ (Finset.mem_image_of_mem _ h)
    · rw [h, ← hm]; exact hle e he

theorem tr_resp_unique {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st)
    (s c : NodeID) (hs : s < st.nodes.length)
    (hsome : st.nodes[s]!.isSome = true) (e1 e2 : EnumeratedNetwork.MessageEvent)
    (he1 : e1 ∈ pendingResponsesBetween codec st.sched.pendingm s c)
    (he2 : e2 ∈ pendingResponsesBetween codec st.sched.pendingm s c)
    (hc : e1.created = e2.created) : e1 = e2 := by
  obtain ⟨-, hs1, hd1, -, -, -, hm1, hg1, -⟩ :=
    tr_resp_facts crypto (addr := addr) codec cparams st hinv s c e1 hs hsome he1
  obtain ⟨-, hs2, hd2, -, -, -, hm2, hg2, -⟩ :=
    tr_resp_facts crypto (addr := addr) codec cparams st hinv s c e2 hs hsome he2
  cases e1; cases e2
  simp only at *
  subst_vars
  rfl

theorem no_response_received {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (oval : ViewValue) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (h3 :
      let client := (interpretParams st.nodes).client
      client < st.nodes.length ∧
      st.nodes[client]!.isSome = true ∧
      st.nodes[client]!.get!.sendreqval.isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr

    let params := interpretParams st.nodes
    let client := params.client

    let rmsg := ClientImplementation.Message.rawResponse (oval := oval)
    let data := codec.enc rmsg

    let cnode := st.nodes[client]!.get!
    let cnode' := st'.nodes[client]!.get!

    let voters :=
        if h : data ∈ cnode.voters then cnode.voters.get data h else []
    let voters' :=
        if h : data ∈ cnode'.voters then cnode'.voters.get data h else []

    let hpart := AbstractClient.seqHonest st.nodes
    let hpart' := AbstractClient.seqHonest st'.nodes

    let vpart := voterPartition st.nodes.length voters
    let vpart' := voterPartition st'.nodes.length voters'

    let hvpart := Partition.and_ hpart vpart
    let hvpart' := Partition.and_ hpart' vpart'

    let nvpart := Partition.compl_ hvpart hpart
    let nvpart' := Partition.compl_ hvpart' hpart'

    let earliest := SeqUtil.find nvpart
    let earliest' := SeqUtil.find nvpart'

    let evt := pickFirstResponse codec st.nodes st.sched.pendingm earliest

    (earliest = earliest' ∧ earliest < nvpart.length ∧
     nvpart[earliest]! = true ∧
     earliest < st.nodes.length ∧
     st.nodes[earliest]!.isSome = true ∧
     st.nodes[earliest]!.get!.sendrespval = some oval ∧
     evt.isSome = true)
    →
    ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF
            (pickFirstResponse codec st.nodes st.sched.pendingm earliest).get!)
        st tr ∧
    pickFirstResponse codec st.nodes st.sched.pendingm earliest =
      pickFirstResponse codec st'.nodes st'.sched.pendingm earliest' := by
  intro st' params client rmsg data cnode cnode' voters voters' hpart hpart'
    vpart vpart' hvpart hvpart' nvpart nvpart' earliest earliest' evt hx
  obtain ⟨heq, hlt, hnv, hen, hes, hresp, hevt⟩ := hx
  have hinv' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
  obtain ⟨hlen, -, hsome', -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hparams := interpretParams_next (addr := addr) crypto codec st tr
  have hnotv' : earliest ∉ voterIDs voters' := by
    have hl' := (tr_nv_get st'.nodes voters').1
    have hlt' : earliest' < nvpart'.length := by
      rw [hl', hlen, ← heq]; exact hen
    have h' : nvpart'[earliest']! = true := by
      rw [getElem!_pos nvpart' earliest' hlt']; exact
          (SeqUtil.find_spec nvpart').2 hlt'
    rw [← heq] at h'
    exact
        (((tr_nv_get st'.nodes voters').2 earliest (by rw [hlen]; exact hen)).1
        h').2
  have hfair :
      ∀ x ∈ pendingResponsesBetween codec st.sched.pendingm earliest client,
      ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF x) st tr := by
    intro x hx hf
    exact hnotv'
      (on_receive_response crypto (addr := addr) codec cparams st tr oval x h1 h2 h3 hf
      ⟨heq, hlt, hnv, hen, hes, hresp, hx⟩)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hevt
  have heA := tr_pick_mem _ _ he
  have heE := ((tr_mem_eventsCreatedAt _ _ _).1 heA).1
  refine ⟨?_, ?_⟩
  · show ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF evt.get!) st tr
    rw [he, Option.get!_some]
    exact hfair e heE
  · show evt = _
    rw [he, ← heq]
    simp only [pickFirstResponse]
    rw [show interpretParams st'.nodes = interpretParams st.nodes from hparams]
    have hen' : earliest < st'.nodes.length := by rw [hlen]; exact hen
    have hes' : st'.nodes[earliest]!.isSome = true := by rw [hsome']; exact hes
    by_cases hsub :
        pendingResponsesBetween codec st.sched.pendingm earliest client ⊆
        pendingResponsesBetween codec st'.sched.pendingm earliest client
    · have hnew : ∀ x ∈ pendingResponsesBetween codec st'.sched.pendingm
          earliest client,
          x ∈ pendingResponsesBetween codec st.sched.pendingm earliest client ∨
            x.created = st.sched.time := by
        intro x hx
        simp only [pendingResponsesBetween, Finset.mem_filter] at hx ⊢
        rcases tr_pending_new crypto (addr := addr) codec st tr x hx.1 with h | h
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr h
      have hle :
          ∀ x ∈ pendingResponsesBetween codec st.sched.pendingm earliest client,
          x.created ≤ st.sched.time := fun x hx =>
        (tr_resp_facts crypto (addr := addr) codec cparams st h2 earliest client x hen
            hes hx).2.2.2.1
      have h' := tr_first_stays _ _ _ hsub hnew hle e heA
      symm
      apply tr_pick_unique _ _ h'
      intro y hy
      rw [tr_mem_eventsCreatedAt] at hy h'
      exact tr_resp_unique crypto (addr := addr) codec cparams st' hinv' earliest client hen'
        hes' y e hy.1 h'.1 (hy.2.trans h'.2.symm)
    · exfalso
      obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hsub
      have hx0 := hx
      simp only [pendingResponsesBetween, Finset.mem_filter] at hx hx'
      have hxn : x ∉ st'.sched.pendingm := fun h => hx' ⟨h, hx.2⟩
      exact hfair x hx0 (tr_removed crypto (addr := addr) _ st tr x hx.1 hxn)

theorem tr_pending_cases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (mevt : EnumeratedNetwork.MessageEvent) (hm : mevt ∈
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)).sched.pendingm) :
    mevt ∈ (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)).pendingm ∨
    (EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) ∧
      ∃ tx ∈ (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).2,
        ∃ tdest, ((crypto.directory addr).keyOfAddress? tx.dest).bind
          crypto.members.rank? = some tdest ∧
        mevt = ⟨st.sched.time, tdest, dest, tx.msg, tx.sigs⟩) := by
  by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
  · have h := nextState_local (addr := addr) crypto (ClientImplementation.program.handle codec)
        st dest ctx l hok
    obtain ⟨-, -, ht3, -, -, ht6⟩ := schedTransmit_eq crypto (addr := addr)
      (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
        (ClientImplementation.handleHelper codec
        st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).2
        dest
    obtain ⟨-, -, hh3, -⟩ := schedHandle_eq st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          ClientAPI.Context Nonce)
    rw [h] at hm
    simp only [ClientImplementation.program, ClientImplementation.handle,
      Runtime.Input.atNodes] at hm
    rw [ht6, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Or.inl hm
    · split at hm
      · rw [mem_transmitMessages, hh3] at hm
        exact Or.inr ⟨hok, hm⟩
      · simp at hm
  · left
    unfold EnumeratedNetwork.nextState at hm
    simp only [hok, not_false_eq_true, ↓reduceDIte] at hm
    split at hm
    · exact hm
    · exact hm
    next hne1 hne2 =>
      cases l with
      | interrupt => simpa [EnumeratedNetwork.schedHandle] using hm
      | timeout t => exact (hne2 _ _ _ _ rfl HEq.rfl).elim
      | message c s m p => exact (hne1 _ _ _ _ _ _ _ rfl HEq.rfl).elim

theorem tr_handle_request {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node)
    (ctx : ClientAPI.Context) (emsg : Runtime.Message)
    (esigs : List Signature) (val : ProtocolDefinitions.Value)
    (hd : codec.dec emsg = some (.request val)) (hlen : esigs.length = 1)
    (hv : EnumeratedNetwork.verify crypto honest signed node.params.client emsg
        esigs[0]! () = true) (hp : NodeNamed crypto addr honest node) :
    (ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := .message emsg esigs }).2 =
      match node.sendrespval with
      | some v =>
        {⟨node.params.dir.address! node.params.client,
          codec.enc (.response node.params.id (codec.enc (.rawResponse v))),
          [codec.enc (.rawResponse v)]⟩}
      | none => ∅ := by
  have hcl : node.params.client < honest.length := hp.2.1 ▸ hp.2.2.2
  rw [hp.procedures]
  simp only [ClientImplementation.handleHelper, hd, hlen, ne_eq,
    not_true_eq_false, ↓reduceIte, EnumeratedNetwork.nodeProcedures,
    EnumeratedNetwork.nodeVerify_of_lt crypto honest signed hcl, hv, Bool.not_true,
    Bool.false_eq_true]
  simp only [ClientImplementation.issueEchoMessage]
  cases node.sendrespval <;>
    simp [EnumeratedNetwork.nodeTransmit,
      show node.params.client < node.params.dir.size from hp.2.2.2,
      EnumeratedNetwork.transmit, EnumeratedNetwork.sign]

theorem tr_fair_shape {Node Context Nonce : Type} (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) (e : EnumeratedNetwork.MessageEvent)
    (hf : SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF e) st tr)
    (he : e ∈ st.sched.pendingm) :
    ∃ ctx presigs, tr =
      .local_ e.dest ctx (.message e.created e.src e.msg presigs) ∧
      EnumeratedNetwork.presigsMessages presigs = e.sigs := by
  simp only [SimpleNetwork.Fair] at hf
  have h := hf he
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h.elim
  rcases l with _ | t | ⟨created, src, msg, presigs⟩
  · exact h.elim
  · exact h.elim
  obtain ⟨rfl, rfl, rfl, rfl, hp⟩ := h
  exact ⟨ctx, presigs, rfl, hp⟩

theorem tr_req_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st)
    (hc : (interpretParams st.nodes).client < st.nodes.length)
    (hcs : st.nodes[(interpretParams st.nodes).client]!.isSome = true)
    (d : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (he : e ∈ pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client d) :
    let client := (interpretParams st.nodes).client
    let val := st.nodes[client]!.get!.sendreqval
    e ∈ st.sched.pendingm ∧ e.src = client ∧ e.dest = d ∧
      e.created ≤ st.sched.time ∧
    (e.dest < st.nodes.length → st.sched.time ≤ e.created +
        st.sched.delay + 1) ∧
    val.isSome = true ∧
    codec.dec e.msg = some (.request val.get!) ∧
    e.msg = codec.enc (.request val.get!) ∧ e.sigs = [e.msg] ∧
    ({ src := client, msg := e.msg } : EnumeratedNetwork.Envelope) ∈ st.sched.signed := by
  intro client val
  simp only [pendingRequestsBetween, Finset.mem_filter] at he
  obtain ⟨hm, hsrc, hdst, -, hmatch⟩ := he
  obtain ⟨-, hcve, hcpr⟩ := hinv.2.2.2.2.2 ⟨hc, hcs⟩
  have hp := hcpr e ⟨hm, hsrc⟩
  rcases hd :
      codec.dec e.msg with _ | ⟨dval⟩ | ⟨_, _⟩ | ⟨_⟩ <;> rw [hd] at hmatch hp
  all_goals try exact absurd hmatch id
  obtain ⟨-, hsigs, hsig, hcr, hdl⟩ := hp
  rw [hsrc] at hsig
  have hv := hcve ⟨client, e.msg⟩ ⟨hsig, rfl⟩
  simp only [hd] at hv
  obtain ⟨-, hvs, hmsg, hval⟩ := hv
  refine ⟨hm, hsrc, hdst, hcr, hdl, hvs, ?_, hmsg, hsigs, hsig⟩
  simp only [val, client, hval, Option.get!_some]

theorem tr_req_unique {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st)
    (hc : (interpretParams st.nodes).client < st.nodes.length)
    (hcs : st.nodes[(interpretParams st.nodes).client]!.isSome = true)
    (d : NodeID) (e1 e2 : EnumeratedNetwork.MessageEvent)
    (he1 : e1 ∈ pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client d)
    (he2 : e2 ∈ pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client d)
    (hcr : e1.created = e2.created) : e1 = e2 := by
  obtain ⟨-, hs1, hd1, -, -, -, -, hm1, hg1, -⟩ :=
    tr_req_facts crypto (addr := addr) codec cparams st hinv hc hcs d e1 he1
  obtain ⟨-, hs2, hd2, -, -, -, -, hm2, hg2, -⟩ :=
    tr_req_facts crypto (addr := addr) codec cparams st hinv hc hcs d e2 he2
  cases e1; cases e2
  simp only at *
  subst_vars
  rfl

theorem tr_msg_tx_response {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node)
    (ctx : ClientAPI.Context) (emsg : Runtime.Message)
    (esigs : List Signature) (hp : NodeNamed crypto addr honest node) :
    ∀ tx ∈ (ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir,
          env := ∅, ctx := ctx,
        evt := .message emsg esigs }).2,
      ∃ s raw, tx.msg = codec.enc (.response s raw) := by
  intro tx htx
  rcases handleHelper_cases crypto (addr := addr) codec honest signed time node ctx
      (.message emsg esigs) hp with
    ⟨_, h, -⟩
        | ⟨_, _, h0, -, -, -, -⟩ | ⟨_, _, h0, -, -, -⟩ | ⟨_, h0, -, -, -, -⟩ |
    ⟨_, h0, -, -, -⟩ |
    ⟨_, _, _, -, -, -, -, h⟩ | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, h⟩
  · rw [h] at htx; simp at htx
  · cases h0
  · cases h0
  · cases h0
  · cases h0
  · rw [h] at htx
    revert htx
    cases node.sendrespval <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty, IsEmpty.forall_iff]
    rintro rfl
    exact ⟨_, _, rfl⟩
  · rw [h] at htx; simp at htx

theorem tr_pick_first_isSome (evts : Finset EnumeratedNetwork.MessageEvent)
    (e : EnumeratedNetwork.MessageEvent) (he : e ∈ evts) :
    (Set_.pick (eventsCreatedAt evts (Set_.min_ (eventsCreated evts)))).isSome =
      true := by
  have hmin := Set_.min_mem_and_le (eventsCreated evts)
      ⟨e.created, Finset.mem_image_of_mem _ he⟩
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hmin.1
  exact tr_pick_isSome _ y ((tr_mem_eventsCreatedAt _ _ _).2 ⟨hy, hyc⟩)

theorem maybe_resend_response {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) (h3 :
      let client := (interpretParams st.nodes).client
      client < st.nodes.length ∧
      st.nodes[client]!.isSome = true ∧
      st.nodes[client]!.get!.sendreqval.isSome = true)
    (h4 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.sendrespval.isSome = true)
    (h5 : (pickFirstRequest codec st.nodes st.sched.pendingm src).isSome =
        true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    let evt2 := pickFirstRequest codec st.nodes st.sched.pendingm src
    let evt2' := pickFirstRequest codec st'.nodes st'.sched.pendingm src
    (evt2 = evt2' ∧
     ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF evt2.get!) st tr) ∨

    (pickFirstResponse codec st'.nodes st'.sched.pendingm src).isSome =
        true := by
  intro st' evt2 evt2'
  obtain ⟨hcl, hcs, -⟩ := h3
  obtain ⟨hsl, hss, hsr⟩ := h4
  have hinv' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
  obtain ⟨hlen, -, hsome', -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hparams : interpretParams st'.nodes = interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st tr
  have hcl' : (interpretParams st'.nodes).client < st'.nodes.length := by
    rw [hparams, hlen]; exact hcl
  have hcs' : st'.nodes[(interpretParams st'.nodes).client]!.isSome = true := by
    rw [hparams, hsome']; exact hcs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h5
  have heA := tr_pick_mem _ _ he
  have heE := ((tr_mem_eventsCreatedAt _ _ _).1 heA).1
  have hfe := tr_req_facts crypto (addr := addr) codec cparams st h2 hcl hcs src e heE
  by_cases hsub : pendingRequestsBetween codec st.sched.pendingm
      (interpretParams st.nodes).client
      src ⊆ pendingRequestsBetween codec st'.sched.pendingm
        (interpretParams st.nodes).client src
  · left
    have hnew : ∀ x ∈ pendingRequestsBetween codec st'.sched.pendingm
          (interpretParams st.nodes).client src,
        x ∈ pendingRequestsBetween codec st.sched.pendingm
          (interpretParams st.nodes).client src ∨
          x.created = st.sched.time := by
      intro x hx
      simp only [pendingRequestsBetween, Finset.mem_filter] at hx ⊢
      rcases tr_pending_new crypto (addr := addr) codec st tr x hx.1 with h | h
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr h
    have hle : ∀ x ∈ pendingRequestsBetween codec st.sched.pendingm
        (interpretParams st.nodes).client src, x.created ≤ st.sched.time :=
          fun x hx =>
      (tr_req_facts crypto (addr := addr) codec cparams st h2 hcl hcs src x hx).2.2.2.1
    have h' := tr_first_stays _ _ _ hsub hnew hle e heA
    have he' : evt2' = some e := by
      simp only [evt2', pickFirstRequest]
      rw [hparams]
      apply tr_pick_unique _ _ h'
      intro y hy
      rw [tr_mem_eventsCreatedAt] at hy h'
      rw [← hparams] at hy h'
      exact tr_req_unique crypto (addr := addr) codec cparams st' hinv' hcl' hcs'
        src y e hy.1 h'.1 (hy.2.trans h'.2.symm)
    refine ⟨he.trans he'.symm, ?_⟩
    show ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF evt2.get!) st tr
    rw [show evt2 = some e from he, Option.get!_some]
    intro hf
    obtain ⟨ctx, presigs, htr, hpre⟩ := tr_fair_shape st tr e hf hfe.1
    have he'' : e ∈ st'.sched.pendingm := by
      have := hsub heE
      simp only [pendingRequestsBetween, Finset.mem_filter] at this
      exact this.1
    simp only [st', htr] at he''
    rcases tr_pending_cases crypto (addr := addr) codec st _ _ _ e
        he'' with h | ⟨hok, tx, htx, _, -, hetx⟩
    · simp only [EnumeratedNetwork.schedHandle, Finset.mem_sdiff,
          Finset.mem_singleton, hpre] at h
      exact h.2 trivial
    · obtain ⟨s, raw, hraw⟩ := tr_msg_tx_response crypto (addr := addr) codec _ _ _ _ ctx _ _
            (h2.2.1 _ ⟨hok.1, hok.2.1⟩).named tx htx
      have hm : e.msg = tx.msg := by rw [hetx]
      have := hfe.2.2.2.2.2.2.1
      rw [hm, hraw, dec_enc codec h1] at this
      cases this
  · right
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hsub
    have hfx := tr_req_facts crypto (addr := addr) codec cparams st h2 hcl hcs src x hx
    obtain ⟨hxm, hxs, hxd, -, -, hval, hxdec, -, hxsigs, hxsigned⟩ := hfx
    have hxn : x ∉ st'.sched.pendingm := by
      intro h
      apply hx'
      simp only [pendingRequestsBetween, Finset.mem_filter] at hx ⊢
      exact ⟨h, hx.2⟩
    have hf := tr_removed crypto (addr := addr) _ st tr x hxm hxn
    obtain ⟨ctx, presigs, htr, hpre⟩ := tr_fair_shape st tr x hf hxm
    rw [hxsigs] at hpre
    obtain ⟨hlen1, hvalid⟩ := tr_delivered_sig crypto presigs x.src x.msg hpre
    have hstab : st.sched.stable = true := by
      by_contra hns
      have := h2.2.2.2.2.1 hns
      rw [Finset.card_eq_zero] at this
      rw [this] at hxm
      exact Finset.notMem_empty _ hxm
    rw [hxd] at htr
    subst htr
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ src ctx (.message x.created x.src x.msg presigs)) :=
      ⟨hsl, hss, trivial⟩
    have hsi := h2.2.1 src ⟨hsl, hss⟩
    have hv :
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        st.nodes[src]!.get!.params.client x.msg
        (EnumeratedNetwork.signMessages crypto presigs x.src)[0]! () = true := by
      simp only [EnumeratedNetwork.verify, decide_eq_true_eq]
      rw [hsi.1, ← hxs]
      exact ⟨hvalid, fun _ => by rw [hxs]; exact hxsigned⟩
    have htx := tr_handle_request crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if src ∈ st.sched.donet then st.sched.donet.get! src else 0)
        st.nodes[src]!.get! ctx x.msg
      (EnumeratedNetwork.signMessages crypto presigs x.src) _ hxdec hlen1 hv hsi.named
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hsr
    rw [hv'] at htx
    have hsealed := nextState_sealed (addr := addr) crypto codec st src ctx _ hok
    simp only [EnumeratedNetwork.transitionEvent] at hsealed
    rw [htx] at hsealed
    have hin := (hsealed _ (Finset.mem_singleton_self _)).2 hstab _
      (EnumeratedNetwork.resolve_address! crypto _ _ hsi.named.1.symm hsi.named.2.2.2)
    simp only [pickFirstResponse]
    rw [hparams]
    apply tr_pick_first_isSome _ _ ?_
    · exact ⟨st.sched.time, (interpretParams st.nodes).client, src,
        codec.enc (.response src (codec.enc (.rawResponse v))),
          [codec.enc (.rawResponse v)]⟩
    simp only [pendingResponsesBetween, Finset.mem_filter]
    rw [hsi.1, hsi.2.2.2.1] at hin
    refine ⟨hin, trivial,
        trivial, by rw [dec_enc codec h1]; rfl, by
                     rw [dec_enc codec h1]; trivial⟩

theorem tr_supermin (n a k : Nat) (h : Quorum.supermajority n a = true)
    (hk : a ≤ k) : Quorum.superminority n k = true := by
  simp only [Quorum.supermajority, Quorum.superminority, decide_eq_true_eq]
      at h ⊢
  omega

theorem voterPartition_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h4 : st.nodes[src]!.get!.sendrespval.isSome = true) (h5 :
      let params := interpretParams st.nodes
      params.client < st.nodes.length ∧ st.nodes[params.client]!.isSome = true)
    (h6 : (interpretReceive codec st.nodes).isNone = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr

    let params := interpretParams st.nodes
    let client := params.client

    let cnode := st.nodes[client]!.get!
    let cnode' := st'.nodes[client]!.get!

    let val := st.nodes[src]!.get!.sendrespval.get!
    let rmsg := ClientImplementation.Message.rawResponse (oval := val)
    let data := codec.enc rmsg

    let voters :=
        if h : data ∈ cnode.voters then cnode.voters.get data h else []
    let voters' :=
        if h : data ∈ cnode'.voters then cnode'.voters.get data h else []

    let hpart := AbstractClient.seqHonest st.nodes
    let hpart' := AbstractClient.seqHonest st'.nodes

    let vpart := voterPartition st.nodes.length voters
    let vpart' := voterPartition st'.nodes.length voters'

    let hvpart := Partition.and_ hpart vpart
    let hvpart' := Partition.and_ hpart' vpart'

    let nvpart := Partition.compl_ hvpart hpart
    let nvpart' := Partition.compl_ hvpart' hpart'

    let earliest := SeqUtil.find nvpart
    let earliest' := SeqUtil.find nvpart'

    earliest < st.nodes.length ∧
    st.nodes[earliest]!.isSome = true ∧
    earliest ≤ earliest' := by
  intro st' params client cnode cnode' val rmsg data voters voters' hpart
    hpart' vpart vpart' hvpart hvpart' nvpart nvpart' earliest earliest'
  obtain ⟨hcl, hcs⟩ := h5
  obtain ⟨hlen, -, hsome', -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hnv := tr_nv_get st.nodes voters
  have hnv' := tr_nv_get st'.nodes voters'
  have hfs := SeqUtil.find_spec nvpart
  have hfs' := SeqUtil.find_spec nvpart'
  have hlt : earliest < st.nodes.length := by
    by_contra hge
    have hsub : Partition.sub_ hpart vpart = true := by
      rw [Partition.sub_iff]
      refine ⟨by simp [hpart, vpart, EnumeratedNetwork.honestNodes, voterPartition],
                  fun i h h' hi => ?_⟩
      have hin : i < st.nodes.length := by
        simpa [hpart, AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h
      have hfa := SeqUtil.find_at nvpart i (by
        have : nvpart.length = st.nodes.length := hnv.1
        show i < earliest
        omega)
      have hsomei : st.nodes[i]!.isSome = true := by
        simpa [hpart, AbstractClient.seqHonest, EnumeratedNetwork.honestNodes,
          Dafny.Seq.getElem_gen, getElem!_pos st.nodes i hin] using hi
      by_contra hv
      have : nvpart[i]! = true := (hnv.2 i hin).2 ⟨hsomei, fun hm => hv (by
        simp [vpart, voterPartition, Dafny.Seq.getElem_gen, hm])⟩
      rw [getElem!_pos nvpart i (by rw [hnv.1]; exact hin)] at this
      rw [this] at hfa; cases hfa
    have hcnt := Partition.less_eq _ _ hsub
    obtain ⟨-, -, hc3, -, hc5, -, -, -, -, -, -, -, -, hc14, -⟩ :=
        h2.2.1 client ⟨hcl, hcs⟩
    have hcert : cnode.cert.isNone = true := by
      simp only [interpretReceive] at h6
      simp only [hcl, hcs, and_self, ↓reduceIte] at h6
      cases hc : cnode.cert with
      | none => rfl
      | some c =>
        simp only [cnode, client, params] at hc
        rw [hc] at h6
        simp at h6
    have hnsm := hc5 hcert data
    by_cases hd : data ∈ cnode.voters
    · obtain ⟨-, hcount, -⟩ := hc14 data hd
      have hvg : voters = cnode.voters.get! data := by
        simp only [voters, hd, ↓reduceDIte]; exact Dafny.Map.get_eq_get! _ _ hd
      apply hnsm hd
      rw [hc3]
      have : Partition.count vpart = (cnode.voters.get! data).length := by
        rw [← hcount]; simp only [vpart, hvg]; rfl
      exact tr_supermin _ _ _ h2.1 (le_trans hcnt (le_of_eq this))
    · have hvg : voters = [] := by simp only [voters, hd, ↓reduceDIte]
      have : Partition.count vpart = 0 := by
        simp only [vpart, hvg]; exact voterPartition_nil _
      have := tr_supermin _ _ _ h2.1 (le_trans hcnt (le_of_eq this))
      simp [Quorum.superminority] at this
  have htrue : nvpart[earliest]! = true := by
    rw [getElem!_pos nvpart earliest (by rw [hnv.1]; exact hlt)]
    exact hfs.2 (by rw [hnv.1]; exact hlt)
  have hes := ((hnv.2 earliest hlt).1 htrue).1
  refine ⟨hlt, hes, ?_⟩
  by_contra hlt'
  have hlt'' : earliest' < earliest := Nat.lt_of_not_le hlt'
  have hel : earliest' < st'.nodes.length := by rw [hlen]; omega
  have htrue' : nvpart'[earliest']! = true := by
    rw [getElem!_pos nvpart' earliest' (by rw [hnv'.1]; exact hel)]
    exact hfs'.2 (by rw [hnv'.1]; exact hel)
  obtain ⟨hs', hnv''⟩ := (hnv'.2 earliest' hel).1 htrue'
  rw [hsome'] at hs'
  obtain ⟨sfx, hsfx⟩ := tr_voters_prefix crypto (addr := addr) codec st tr client data h2.2.1
  have hnotv : earliest' ∉ voterIDs voters := by
    intro hm
    apply hnv''
    simp only [voters', tr_dget, cnode', st'] at hm ⊢
    rw [hsfx, voterIDs_append]
    simp only [voters, tr_dget, cnode] at hm
    exact Finset.mem_union_left _ hm
  have : nvpart[earliest']! = true :=
      (hnv.2 earliest' (by omega)).2 ⟨hs', hnotv⟩
  have hfa := SeqUtil.find_at nvpart earliest' hlt''
  rw [getElem!_pos nvpart earliest' (by rw [hnv.1]; omega)] at this
  rw [this] at hfa; cases hfa

theorem tq_nextNodeLocal_recvreq {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (sp : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce) (n : AbstractClient.Node)
    (h1 : n.recvreq.isNone = true)
    (h2 : (AbstractClient.nextNodeLocal pcall crypto codec sp tr
        n).recvreq.isSome = true) :
    match tr.base with
    | .local_ dest _ _ =>
      AbstractClient.RequestReceiveOk codec pcall sp dest
          (EnumeratedNetwork.transitionEvent crypto tr.base) n
    | .global _ => False := by
  have hne : ∀ m : AbstractClient.Node, m.recvreq = n.recvreq →
      m.recvreq.isSome = true → False := by
    intro m hm h
    rw [hm] at h
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at h1 h
    exact h h1
  unfold AbstractClient.nextNodeLocal at h2
  dsimp only at h2
  split at h2
  next dest ctx l hb =>
    rw [hb]
    by_cases hr : AbstractClient.RequestReceiveOk codec pcall sp dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) n
    · exact hr
    · rw [hb] at h2
      simp only [hr, ↓reduceIte] at h2
      exfalso
      split_ifs at h2
      · split at h2
        · exact hne _ rfl h2
        · exact hne _ rfl h2
      · exact hne _ rfl h2
  · exact (hne _ rfl h2).elim

theorem matched_request_receive {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : st.nodes[id]!.get!.recvreq.isNone = true) (h5 :
      let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
      st'.nodes[id]!.get!.recvreq.isSome = true)
    (h6 : match tr with | .local_ _ _ _ => True | .global _ => False)
    (h7 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      match tr with
      | .local_ dest _ _ => dest < ast.nodes.length ∧
          ast.nodes[dest]!.isSome = true
      | .global _ => False) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    let pcall := privateCall crypto codec
    match tr with
    | .local_ dest _ _ =>
      AbstractClient.RequestReceiveOk codec pcall
        (AbstractClient.proxy pcall crypto ast) dest
        (EnumeratedNetwork.transitionEvent crypto tr) ast.nodes[dest]!.get!
    | .global _ => False := by
  intro ast pcall
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h6.elim
  simp only
  rcases client_nextState_cases crypto (addr := addr) codec st (.local_ dest ctx l) with
    ⟨hn, -, -⟩ | ⟨d, c, l', heq, hok, hst⟩
  · exfalso
    simp only [hn] at h5
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at h4 h5
    exact h5 h4
  simp only [EnumeratedNetwork.Transition.local_.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hid : dest = id := by
    by_contra hne
    simp only [hst, getElem!_set_eq, hne, false_and, ↓reduceIte] at h5
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at h4 h5
    exact h5 h4
  subst hid
  simp only at h5
  rw [nextState_local_node crypto (addr := addr) codec st dest ctx l hok] at h5
  have hnl := node_next_local crypto (addr := addr) codec cparams st dest ctx l
    (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)) h2 hok
  have h5' : (interpretNodeHelper codec (ClientImplementation.handleHelper codec
      st.nodes[dest]!.get!
      { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest
            else 0)).atNodes
          st.nodes[dest]!.get!.params.dir,
        env := ∅, ctx := ctx,
        evt := EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx l) }).1).recvreq.isSome = true :=
    h5
  rw [hnl] at h5'
  have hr := tq_nextNodeLocal_recvreq _ crypto codec _ _ _ h4 h5'
  have hget : ast.nodes[dest]!.get! =
      interpretNodeHelper codec st.nodes[dest]!.get! := by
    simp only [ast, ProofBuilder.interpretStateExtra, interpretNodes_getElem!]
    rcases hx : st.nodes[dest]! with _ | n
    · rw [hx] at h3; simp at h3
    · rfl
  rw [hget]
  exact hr

noncomputable def tr_earliest (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node)) : Nat :=
  let client := (interpretParams nodes).client
  let src := SeqUtil.find (EnumeratedNetwork.honestNodes nodes)
  let val := nodes[src]!.get!.sendrespval.get!
  let data := codec.enc (ClientImplementation.Message.rawResponse val)
  let cnode := nodes[client]!.get!
  let voters := if h : data ∈ cnode.voters then cnode.voters.get data h else []
  let hpart := AbstractClient.seqHonest nodes
  SeqUtil.find (Partition.compl_
      (Partition.and_ hpart (voterPartition nodes.length voters)) hpart)

theorem tr_measure_resp {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s : ClientNetwork.State)
    (hc : (interpretParams s.nodes).client < s.nodes.length ∧
      s.nodes[(interpretParams s.nodes).client]!.isSome = true)
    (hstab : s.sched.stable = true)
    (hsrc : SeqUtil.find (EnumeratedNetwork.honestNodes s.nodes) < s.nodes.length ∧
      s.nodes[SeqUtil.find (EnumeratedNetwork.honestNodes s.nodes)]!.isSome = true ∧
      s.nodes[SeqUtil.find
          (EnumeratedNetwork.honestNodes s.nodes)]!.get!.sendrespval.isSome = true) :
    let client := (interpretParams s.nodes).client
    let E := tr_earliest codec s.nodes
    let rest := if E < s.nodes.length then s.nodes.length - E else 0
    let evt1 := pickFirstResponse codec s.nodes s.sched.pendingm E
    let evt2 := pickFirstRequest codec s.nodes s.sched.pendingm E
    let cnode := s.nodes[client]!.get!
    let send := cnode.params.duration + cnode.sent
    let bit := if client ∈ s.sched.donet then 0 else 1
    let left := if cnode.time < bit + send then bit + send - cnode.time else 0
    measure_ crypto codec cparams .responseF s =
      if evt1.isSome = true then ((rest + rest, 0),
                                  EnumeratedNetwork.Task.messageF evt1.get!)
      else if evt2.isSome = true then ((rest + rest, 1),
                                       EnumeratedNetwork.Task.messageF evt2.get!)
      else if s.sched.time < send + 1 then
        ((rest + rest + 1, send + 1 - s.sched.time), EnumeratedNetwork.Task.tickF)
      else ((rest + rest, left + 2), EnumeratedNetwork.Task.timeoutF client) := by
  intro client E rest evt1 evt2 cnode send bit left
  simp only [measure_, hc, hstab, hsrc, and_self, ↓reduceIte, not_true_eq_false]
  rfl

theorem tr_measure_unstable {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s : ClientNetwork.State)
    (hc : (interpretParams s.nodes).client < s.nodes.length ∧
      s.nodes[(interpretParams s.nodes).client]!.isSome = true)
    (hstab : ¬ s.sched.stable = true) :
    measure_ crypto codec cparams .responseF s =
      ((s.nodes.length + s.nodes.length + 2, 0), EnumeratedNetwork.Task.stabilizeF) := by
  simp only [measure_, hc, hstab, and_self, ↓reduceIte, Bool.false_eq_true,
      not_false_eq_true]

theorem tr_donet_timeout {Node Context Nonce : Type} [Inhabited Node]
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (i : Nat) (ctx : Context) (t : Nat) (hok : EnumeratedNetwork.TransitionOk st
        (.local_ i ctx (.timeout t : EnumeratedNetwork.LocalTransition Nonce)))
    (hc : i ∉ st.sched.donet ∨ t > st.sched.donet.get! i) :
    (EnumeratedNetwork.nextState crypto addr handle st
      (.local_ i ctx (.timeout t))).sched.donet.get? i = some t := by
  have ht : t ≤ st.sched.time := hok.2.2
  rw [nextState_local crypto (addr := addr) _ st i ctx _ hok]
  simp only [(schedTransmit_eq _ _ _ _).2.2.2.1, EnumeratedNetwork.schedHandle, ht,
      hc, ↓reduceIte]
  simp

theorem tr_timer_step2 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (i : Nat)
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true)
    (hreq : st.nodes[i]!.get!.sendreqval.isSome = true)
    (hnm : NodeNamed crypto addr (EnumeratedNetwork.honestNodes st.nodes) st.nodes[i]!.get!) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    let n := st.nodes[i]!.get!
    let n' := st'.nodes[i]!.get!
    let tm := fun t => if t > n.time then t else n.time
    (∀ ctx t, tr = .local_ i ctx (.timeout t) → t ≤ st.sched.time →
      n'.time = tm t ∧
      ((n.sent + n.params.duration < tm t ∧ n.cert = none ∧ n'.sent = tm t) ∨
        (¬ (n.sent + n.params.duration < tm t ∧ n.cert = none) ∧
            n'.sent = n.sent))) ∧
    ((¬ ∃ ctx t, tr = .local_ i ctx (.timeout t) ∧ t ≤ st.sched.time) →
      n'.time = n.time ∧ n'.sent = n.sent) := by
  intro st' n n' tm
  by_cases hloc : ∃ dest ctx l, tr = .local_ dest ctx l ∧
      EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨dest, ctx, l, rfl, hok⟩ := hloc
    by_cases hd : dest = i
    · subst hd
      have hn :
          n' = (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1 :=
        nextState_local_node crypto (addr := addr) codec st dest ctx l hok
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0)
          st.nodes[dest]!.get! ctx
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) hnm with
        ⟨_, h, hnt⟩ | ⟨_, _, hev, -, -, h0, -⟩ | ⟨_, _, hev, -, -, h⟩ |
        ⟨et, hev, -, hlt, hcert, h⟩ |
        ⟨et, hev, -, hnot, h⟩ | ⟨_, _, _, hev, -, -, -, h⟩ |
        ⟨_, _, _, _, _, hev, -, -, -, -, -, -, -, h⟩
      · refine
            ⟨fun ctx' t heq _ => ?_, fun _ => by rw [hn, h]; exact ⟨rfl, rfl⟩⟩
        cases heq
        have := hnt t rfl
        rw [hreq] at this; cases this
      · exfalso; rw [h0] at hreq; cases hreq
      · refine
            ⟨fun ctx' t heq _ => ?_, fun _ => by rw [hn, h]; exact ⟨rfl, rfl⟩⟩
        cases heq; cases hev
      · cases l with
        | timeout t =>
          simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq]
              at hev
          subst hev
          refine ⟨fun ctx' t' heq _ => ?_, fun hne => absurd
              ⟨ctx, t, rfl, hok.2.2⟩ hne⟩
          cases heq
          rw [hn, h]
          exact ⟨rfl, Or.inl ⟨hlt, hcert, rfl⟩⟩
        | _ => simp [EnumeratedNetwork.transitionEvent] at hev
      · cases l with
        | timeout t =>
          simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq]
              at hev
          subst hev
          refine ⟨fun ctx' t' heq _ => ?_, fun hne => absurd
              ⟨ctx, t, rfl, hok.2.2⟩ hne⟩
          cases heq
          rw [hn, h]
          exact ⟨rfl, Or.inr ⟨hnot, rfl⟩⟩
        | _ => simp [EnumeratedNetwork.transitionEvent] at hev
      · refine
            ⟨fun ctx' t heq _ => ?_, fun _ => by rw [hn, h]; exact ⟨rfl, rfl⟩⟩
        cases heq; cases hev
      · refine
            ⟨fun ctx' t heq _ => ?_, fun _ => by rw [hn, h]; exact ⟨rfl, rfl⟩⟩
        cases heq; cases hev
    · have hn : n' = n := by
        simp only [n', n, st']
        rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
        simp only [getElem!_set_eq, hd, false_and, ↓reduceIte]
      refine ⟨fun ctx' t heq _ => ?_, fun _ => by rw [hn]; exact ⟨rfl, rfl⟩⟩
      cases heq; exact absurd rfl hd
  · have hnodes :=
      (nextState_other (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
      hloc).1
    have hn : n' = n := by simp only [n', n, st', hnodes]
    refine ⟨fun ctx t heq ht => ?_, fun _ => by rw [hn]; exact ⟨rfl, rfl⟩⟩
    exact absurd ⟨i, ctx, .timeout t, heq, by rw [heq]; exact ⟨hi, hs, ht⟩⟩ hloc

theorem tr_stable_step {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (h : (EnumeratedNetwork.nextState crypto addr handle st tr).sched.stable = true) :
    st.sched.stable = true ∨ tr = .global .stabilize := by
  unfold EnumeratedNetwork.nextState at h
  split at h
  · split at h
    · left; rw [(schedHandle_eq _ _).1] at h; exact h
    · left; rw [(schedHandle_eq _ _).1] at h; exact h
    · left; exact h
  · split at h
    next g _ _ =>
      cases g
      · right; rfl
      · left; exact h
      · left; exact h
    · left
      rw [(schedTransmit_eq _ _ _ _).1, (schedHandle_eq _ _).1] at h
      exact h

theorem tr_stabilize {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node) :
    (EnumeratedNetwork.nextState crypto addr handle st
      (.global .stabilize : EnumeratedNetwork.Transition Context Nonce)).sched.stable
      = true := by
  unfold EnumeratedNetwork.nextState
  simp [EnumeratedNetwork.TransitionOk]

theorem tr_time_step {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.time = st.sched.time ∨
    (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
      (EnumeratedNetwork.nextState crypto addr handle st tr).sched.time =
        st.sched.time + 1) := by
  unfold EnumeratedNetwork.nextState
  split
  next hn =>
    split
    · left; exact (schedHandle_eq _ _).2.2.1
    · left; exact (schedHandle_eq _ _).2.2.1
    · left; rfl
  next hn =>
    split
    next g hok _ =>
      cases g
      · left; rfl
      · right; exact ⟨rfl, hok trivial, rfl⟩
      · left; rfl
    · left
      rw [(schedTransmit_eq _ _ _ _).2.2.1, (schedHandle_eq _ _).2.2.1]

theorem tr_first_honest (nodes : List (Option ClientImplementation.Node))
    (h : Quorum.supermajority nodes.length
      (Partition.count (AbstractClient.seqHonest nodes)) =
      true) : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
      nodes[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true := by
  have hpos : Partition.count (AbstractClient.seqHonest nodes) > 0 := by
    simp only [Quorum.supermajority, decide_eq_true_eq] at h; omega
  obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
  have hl : (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
    rw [ProofBuilder.network_honestNodes_eq_map]; simp
  have hi' : i < nodes.length := by
    simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using hi
  have hvi : (EnumeratedNetwork.honestNodes nodes)[i]! = true := by
    rw [honestNodes_is_some_at, getElem!_pos nodes i hi']
    simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, Dafny.Seq.getElem_gen]
        using hv
  have hlt : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length := by
    by_contra hge
    have := SeqUtil.find_at (EnumeratedNetwork.honestNodes nodes) i (by omega)
    rw [getElem!_pos _ i (by rw [hl]; exact hi')] at hvi
    rw [this] at hvi; cases hvi
  refine ⟨hlt, ?_⟩
  have :=
      (SeqUtil.find_spec (EnumeratedNetwork.honestNodes nodes)).2 (by rw [hl]; exact hlt)
  rw [← honestNodes_is_some_at, getElem!_pos _ _ (by rw [hl]; exact hlt)]
  exact this

theorem tr_cert_none (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (hcl : (interpretParams nodes).client < nodes.length)
    (hcs : nodes[(interpretParams nodes).client]!.isSome = true)
    (h : (interpretReceive codec nodes).isNone = true) :
    nodes[(interpretParams nodes).client]!.get!.cert = none := by
  simp only [interpretReceive] at h
  simp only [hcl, hcs, and_self, ↓reduceIte] at h
  cases hc : nodes[(interpretParams nodes).client]!.get!.cert with
  | none => rfl
  | some c => rw [hc] at h; simp at h

theorem tr_unanimous (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) (h : AbstractClient.NodesUnanimousResponse
      (ProofBuilder.interpretNodes interpretNode codec cparams st)) :
    ∃ v0, ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.sendrespval = some v0 := by
  obtain ⟨id0, -, -, -, hall⟩ :=
      (AbstractClient.nodesUnanimousResponse_iff _).1 h
  rw [AbstractClient.allNodesResponseMatch_iff] at hall
  refine ⟨(ProofBuilder.interpretNodes interpretNode codec cparams
    st)[id0]!.get!.sendresp.get!, fun i hi hs => ?_⟩
  have := hall i ⟨by rw [interpretNodes_length_eq]; exact hi, by
    rw [interpretNodes_map_helper]; simpa using hs⟩
  rw [interpretNodes_map_helper] at this
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn] at this ⊢
  simpa [interpretNodeHelper] using this

theorem tr_measure_bound {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s : ClientNetwork.State)
    (hc : (interpretParams s.nodes).client < s.nodes.length ∧
      s.nodes[(interpretParams s.nodes).client]!.isSome = true)
    (hstab : s.sched.stable = true) :
    (measure_ crypto codec cparams .responseF s).1.1 ≤ s.nodes.length +
      s.nodes.length + 1 := by
  by_cases hsrc : SeqUtil.find (EnumeratedNetwork.honestNodes s.nodes) < s.nodes.length ∧
      s.nodes[SeqUtil.find (EnumeratedNetwork.honestNodes s.nodes)]!.isSome = true ∧
      s.nodes[SeqUtil.find
          (EnumeratedNetwork.honestNodes s.nodes)]!.get!.sendrespval.isSome = true
  · rw [tr_measure_resp crypto codec cparams s hc hstab hsrc]
    split_ifs <;> simp only <;> omega
  · simp only [measure_, hc, hstab, hsrc, and_self, ↓reduceIte,
        not_true_eq_false]
    omega

theorem tr_earliest_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (hsr : st.nodes[SeqUtil.find
        (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval.isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    let src := SeqUtil.find (EnumeratedNetwork.honestNodes st.nodes)
    let client := (interpretParams st.nodes).client
    let data := codec.enc (ClientImplementation.Message.rawResponse
      st.nodes[src]!.get!.sendrespval.get!)
    let cnode' := st'.nodes[client]!.get!
    let voters' := if h : data ∈ cnode'.voters then cnode'.voters.get data h else []
    let hpart' := AbstractClient.seqHonest st'.nodes
    tr_earliest codec st'.nodes = SeqUtil.find (Partition.compl_
      (Partition.and_ hpart' (voterPartition st'.nodes.length voters'))
        hpart') := by
  intro st' src client data cnode' voters' hpart'
  obtain ⟨-, hhon, -, -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hparams : interpretParams st'.nodes = interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st tr
  have hsrc' : SeqUtil.find (EnumeratedNetwork.honestNodes st'.nodes) = src := by
    simp only [st', hhon, src]
  have hkeep : st'.nodes[src]!.get!.sendrespval =
      st.nodes[src]!.get!.sendrespval :=
    (nextState_keep crypto (addr := addr) codec st tr src).2.1 hsr
  simp only [tr_earliest, hparams, hsrc', hkeep]
  rfl

theorem tr_find_true (l : List Bool) (h : SeqUtil.find l < l.length) :
    l[SeqUtil.find l]! = true := by
  rw [getElem!_pos l _ h]; exact (SeqUtil.find_spec l).2 h

theorem tr_no_resp {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) (h3 :
      let client := (interpretParams st.nodes).client
      client < st.nodes.length ∧
      st.nodes[client]!.isSome = true ∧
      st.nodes[client]!.get!.sendreqval.isSome = true)
    (hsr : st.nodes[SeqUtil.find
        (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval.isSome = true)
    (hEq : tr_earliest codec
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec)
      st tr).nodes = tr_earliest codec st.nodes)
    (hEl : tr_earliest codec st.nodes < st.nodes.length)
    (hEs : st.nodes[tr_earliest codec st.nodes]!.isSome = true)
    (hresp : st.nodes[tr_earliest codec st.nodes]!.get!.sendrespval =
      st.nodes[SeqUtil.find (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval)
    (hevt : (pickFirstResponse codec st.nodes st.sched.pendingm
      (tr_earliest codec st.nodes)).isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF
        (pickFirstResponse codec st.nodes st.sched.pendingm
            (tr_earliest codec st.nodes)).get!)
        st tr ∧
    pickFirstResponse codec st.nodes st.sched.pendingm
      (tr_earliest codec st.nodes) =
      pickFirstResponse codec st'.nodes st'.sched.pendingm
        (tr_earliest codec st'.nodes) := by
  intro st'
  have h := no_response_received crypto (addr := addr) codec cparams st tr
    (st.nodes[SeqUtil.find
        (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval.get!) h1 h2 h3
  have hnv := tr_nv_get st.nodes
    (if h : codec.enc (ClientImplementation.Message.rawResponse
        st.nodes[SeqUtil.find
            (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval.get!) ∈
        st.nodes[(interpretParams st.nodes).client]!.get!.voters then
      st.nodes[(interpretParams st.nodes).client]!.get!.voters.get _ h else [])
  have hEl' : tr_earliest codec st.nodes < (Partition.compl_ (Partition.and_
      (AbstractClient.seqHonest st.nodes) (voterPartition st.nodes.length
      (if h : codec.enc (ClientImplementation.Message.rawResponse
        st.nodes[SeqUtil.find
            (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval.get!) ∈
        st.nodes[(interpretParams st.nodes).client]!.get!.voters then
      st.nodes[(interpretParams st.nodes).client]!.get!.voters.get _
          h else [])))
      (AbstractClient.seqHonest st.nodes)).length := by
    rw [hnv.1]; exact hEl
  obtain ⟨hnf, hpeq⟩ :=
    h ⟨hEq.symm.trans (tr_earliest_next crypto (addr := addr) codec st tr hsr), hEl',
    tr_find_true _ hEl', hEl, hEs, hresp.trans (Option.some_get! _ hsr).symm,
      hevt⟩
  refine ⟨hnf, hpeq.trans ?_⟩
  rw [tr_earliest_next crypto (addr := addr) codec st tr hsr]

theorem tr_timeout_send_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h2 : Invar crypto addr codec cparams st)
    (hcl : (interpretParams st.nodes).client < st.nodes.length)
    (hcs : st.nodes[(interpretParams st.nodes).client]!.isSome = true)
    (hcp : st.nodes[(interpretParams st.nodes).client]!.get!.sendreqval.isSome =
        true) (hrecv : (interpretReceive codec st.nodes).isNone = true)
    (ctx : ClientAPI.Context) (t : Time) (ht : t ≤ st.sched.time)
    (hlt : st.nodes[(interpretParams st.nodes).client]!.get!.sent +
        st.nodes[(interpretParams st.nodes).client]!.get!.params.duration <
      (if t > st.nodes[(interpretParams st.nodes).client]!.get!.time then t
        else st.nodes[(interpretParams st.nodes).client]!.get!.time)) :
    let tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce :=
      .local_ (interpretParams st.nodes).client ctx (.timeout t)
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    let pcall := privateCall crypto codec
    let asp := AbstractClient.proxy pcall crypto ast
    AbstractClient.TimeoutSendOk asp atr := by
  intro tr ast ftr atr pcall asp
  have hdur := (h2.2.1 _ ⟨hcl, hcs⟩).2.1
  have hftr : ftr = tr := by simp [ftr, tr, NetworkAbstraction.filterTransition]
  simp only [AbstractClient.TimeoutSendOk, atr, hftr, tr, asp,
    AbstractClient.proxy_old, ast,
    ProofBuilder.interpretStateExtra, interpretExtra, interpretNodes_length_eq,
    interpretNodes_map_helper, Option.isSome_map, hcl, hcs,
      decide_true, Bool.and_self,
    interpretTimer, interpretSend, and_self, ↓reduceIte, Option.isSome_some,
      Option.get!_some]
  refine ⟨ht, trivial, trivial, hcp, trivial, hrecv, ?_⟩
  rw [← hdur]; exact hlt

theorem tr_measure_resp_bounds {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s : ClientNetwork.State)
    (hc : (interpretParams s.nodes).client < s.nodes.length ∧
      s.nodes[(interpretParams s.nodes).client]!.isSome = true)
    (hstab : s.sched.stable = true)
    (hsrc : SeqUtil.find (EnumeratedNetwork.honestNodes s.nodes) < s.nodes.length ∧
      s.nodes[SeqUtil.find (EnumeratedNetwork.honestNodes s.nodes)]!.isSome = true ∧
      s.nodes[SeqUtil.find
          (EnumeratedNetwork.honestNodes s.nodes)]!.get!.sendrespval.isSome = true) :
    let E := tr_earliest codec s.nodes
    let R := if E < s.nodes.length then s.nodes.length - E else 0
    R + R ≤ (measure_ crypto codec cparams .responseF s).1.1 ∧
      (measure_ crypto codec cparams .responseF s).1.1 ≤ R + R + 1 := by
  intro E R
  rw [tr_measure_resp crypto codec cparams s hc hstab hsrc]
  simp only [R, E]
  split_ifs <;> dsimp only <;> omega

theorem tr_tick_fair {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (hF : SimpleNetwork.Fair EnumeratedNetwork.Task.tickF st tr) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.time = st.sched.time + 1 := by
  obtain ⟨hm, hT⟩ := hF
  rcases tr with g | _
  · cases g
    · exact hm.elim
    · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hT]
    · exact hm.elim
  · exact hm.elim

theorem tr_timeout_fair_shape {Node Context Nonce : Type}
    (st : EnumeratedNetwork.State Node) (tr : EnumeratedNetwork.Transition Context Nonce) (c : Nat)
    (hF : SimpleNetwork.Fair (EnumeratedNetwork.Task.timeoutF c) st tr)
    (hprem : c < st.nodes.length ∧
        (c ∈ st.sched.donet → st.sched.time > st.sched.donet.get! c)) :
    ∃ ctx t, tr = .local_ c ctx (.timeout t) ∧ t ≤ st.sched.time ∧
      (c ∈ st.sched.donet → t > st.sched.donet.get! c) := by
  have hm := hF hprem
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hm.elim
  rcases l with _ | t | _
  · exact hm.elim
  · obtain ⟨rfl, h2, h3⟩ := hm
    exact ⟨ctx, t, rfl, h2, h3⟩
  · exact hm.elim

theorem tr_timeout_fair_of {Node Context Nonce : Type} (st : EnumeratedNetwork.State Node)
    (c : Nat) (ctx : Context) (t : Nat) (ht : t ≤ st.sched.time)
    (hgt : c ∈ st.sched.donet → t > st.sched.donet.get! c) :
    SimpleNetwork.Fair (EnumeratedNetwork.Task.timeoutF c) st
      (.local_ c ctx (.timeout t) : EnumeratedNetwork.Transition Context Nonce) := by
  intro _
  exact ⟨rfl, ht, hgt⟩

theorem reachable_task_response {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (task : AbstractClient.Task) (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : ParamsFull cparams)
    (h3 : task = .responseF) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        ClientImplementation.program
      (AbstractClient.Fair (privateCall crypto codec) crypto codec)
      (fun _ _ => True) task st tr := by
  subst h3
  unfold ProofBuilder.ReducedConditionsTaskAt
  dsimp only
  intro ⟨hinv, _⟩
  by_cases hfair :
      AbstractClient.Fair ((privateCall crypto) codec) crypto codec .responseF
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hfair
  right
  simp only [AbstractClient.Fair, AbstractClient.FairHelper,
      AbstractClient.ifHonest_some_eq] at hfair
  obtain ⟨hC, -⟩ := Classical.not_imp.mp hfair
  obtain ⟨hun, hsend, hrecv, -⟩ := hC
  simp only [AbstractClient.proxy_old, AbstractClient.summarize,
    ProofBuilder.interpretStateExtra, interpretExtra] at hun hsend hrecv
  obtain ⟨v0, hv0⟩ := tr_unanimous codec cparams st (of_decide_eq_true hun)
  have hcl : (interpretParams st.nodes).client < st.nodes.length ∧
      st.nodes[(interpretParams st.nodes).client]!.isSome = true ∧
      st.nodes[(interpretParams st.nodes).client]!.get!.sendreqval.isSome =
        true := by
    simp only [interpretSend] at hsend
    split at hsend
    · rename_i hc; exact ⟨hc.1, hc.2, hsend⟩
    · cases hsend
  obtain ⟨hcl, hcs, hcp⟩ := hcl
  have hcert := tr_cert_none codec st.nodes hcl hcs hrecv
  obtain ⟨hlen, hhon, hsome', -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hparams : interpretParams (EnumeratedNetwork.nextState crypto
      addr (ClientImplementation.program.handle codec) st tr).nodes =
        interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st tr
  have hcl' : (interpretParams (EnumeratedNetwork.nextState crypto
      addr (ClientImplementation.program.handle codec) st tr).nodes).client <
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr).nodes.length := by
    rw [hparams, hlen]; exact hcl
  have hcs' :
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      tr).nodes[(interpretParams (EnumeratedNetwork.nextState crypto
        addr (ClientImplementation.program.handle codec) st
          tr).nodes).client]!.isSome = true := by
    rw [hparams, hsome']; exact hcs
  by_cases hstab : st.sched.stable = true
  swap
  · rw [tr_measure_unstable crypto codec cparams st ⟨hcl, hcs⟩ hstab]
    by_cases hS : tr = .global .stabilize
    · left
      subst hS
      have hb := tr_measure_bound crypto codec cparams _ ⟨hcl', hcs'⟩
          (tr_stabilize crypto (addr := addr) _ st)
      rw [hlen] at hb
      simp only [Orders.NatNat, Orders.NatNatLess]
      left; omega
    · right
      have hst' : ¬ (EnumeratedNetwork.nextState crypto
          addr (ClientImplementation.program.handle codec) st
          tr).sched.stable = true :=
            fun h => (tr_stable_step crypto (addr := addr) _ st tr h).elim hstab hS
      rw [tr_measure_unstable crypto codec cparams _ ⟨hcl', hcs'⟩ hst', hlen]
      refine ⟨?_, rfl, rfl⟩
      simp only [SimpleNetwork.Fair]
      rcases tr with g | _
      · exact not_false
      · simp
  set st' :=
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    with hst'def
  have hst' : st'.sched.stable = true := nextState_stable crypto (addr := addr) _ st tr hstab
  obtain ⟨hsl, hss⟩ := tr_first_honest st.nodes hinv.1
  set src := SeqUtil.find (EnumeratedNetwork.honestNodes st.nodes) with hsrcdef
  have hsr : st.nodes[src]!.get!.sendrespval = some v0 := hv0 src hsl hss
  have hkeep : st'.nodes[src]!.get!.sendrespval =
      st.nodes[src]!.get!.sendrespval :=
    (nextState_keep crypto (addr := addr) codec st tr src).2.1 (by rw [hsr]; rfl)
  have hsrc' : SeqUtil.find (EnumeratedNetwork.honestNodes st'.nodes) =
      src := by rw [hhon]
  have hsrcst : SeqUtil.find (EnumeratedNetwork.honestNodes st.nodes) < st.nodes.length ∧
      st.nodes[SeqUtil.find (EnumeratedNetwork.honestNodes st.nodes)]!.isSome = true ∧
      st.nodes[SeqUtil.find
          (EnumeratedNetwork.honestNodes st.nodes)]!.get!.sendrespval.isSome = true :=
    ⟨hsl, hss, by rw [hsr]; rfl⟩
  have hsrcst' : SeqUtil.find (EnumeratedNetwork.honestNodes st'.nodes) <
      st'.nodes.length ∧
      st'.nodes[SeqUtil.find (EnumeratedNetwork.honestNodes st'.nodes)]!.isSome = true ∧
      st'.nodes[SeqUtil.find
          (EnumeratedNetwork.honestNodes st'.nodes)]!.get!.sendrespval.isSome = true :=
    ⟨by rw [hsrc', hlen]; exact hsl, by rw [hsrc', hsome']; exact hss,
      by rw [hsrc', hkeep, hsr]; rfl⟩
  have hbd :=
      tr_measure_resp_bounds crypto codec cparams st ⟨hcl, hcs⟩ hstab hsrcst
  have hbd' :=
      tr_measure_resp_bounds crypto codec cparams st' ⟨hcl', hcs'⟩ hst' hsrcst'
  have hvps :=
    voterPartition_step crypto (addr := addr) codec cparams st tr src h1 hinv ⟨hsl, hss⟩
    (by rw [hsr]; rfl) ⟨hcl, hcs⟩ hrecv
  obtain ⟨hEl, hEs, hEE⟩ := hvps
  have hEE' : tr_earliest codec st.nodes ≤ tr_earliest codec st'.nodes := by
    convert hEE using 1
    · rfl
    · simp only [tr_earliest, hparams, hsrc', hkeep]
      rfl
  change tr_earliest codec st.nodes < st.nodes.length at hEl
  change st.nodes[tr_earliest codec st.nodes]!.isSome = true at hEs
  have hEq0 := tr_earliest_next (addr := addr) crypto codec st tr (by rw [hsr]; rfl)
  set E := tr_earliest codec st.nodes with hEdef
  set E' := tr_earliest codec st'.nodes with hE'def
  simp only [hEl, ↓reduceIte] at hbd
  rw [hlen] at hbd'
  by_cases hEq : E' = E
  swap
  · left
    have hlt : E < E' := lt_of_le_of_ne hEE' (Ne.symm hEq)
    simp only [Orders.NatNat, Orders.NatNatLess]
    left
    by_cases h' : E' < st.nodes.length
    · simp only [h', ↓reduceIte] at hbd'; omega
    · simp only [h', ↓reduceIte] at hbd'; omega
  rw [tr_measure_resp crypto codec cparams st ⟨hcl, hcs⟩ hstab hsrcst]
  rw [tr_measure_resp crypto codec cparams st' ⟨hcl', hcs'⟩ hst' hsrcst']
  rw [show tr_earliest codec st'.nodes = E from hEq, hlen, hparams, ← hEdef]
  simp only [hEl, ↓reduceIte]
  have hval : st.nodes[E]!.get!.sendrespval =
      st.nodes[src]!.get!.sendrespval := by rw [hv0 E hEl hEs, hsr]
  by_cases he1 :
      (pickFirstResponse codec st.nodes st.sched.pendingm E).isSome = true
  · right
    obtain ⟨hnf, hpeq⟩ :=
      tr_no_resp crypto (addr := addr) codec cparams st tr h1 hinv ⟨hcl, hcs, hcp⟩
      (by rw [hsr]; rfl) hEq hEl hEs hval he1
    have hpeq' : pickFirstResponse codec st.nodes st.sched.pendingm E =
        pickFirstResponse codec st'.nodes st'.sched.pendingm E :=
          hpeq.trans (congrArg _ hEq)
    have he1' :
        (pickFirstResponse codec st'.nodes st'.sched.pendingm E).isSome =
        true := by rw [← hpeq']; exact he1
    simp only [he1, he1', ↓reduceIte]
    refine ⟨hnf, ?_, ?_⟩ <;> simp [hpeq']
  simp only [he1, Bool.false_eq_true, ↓reduceIte]
  by_cases he2 :
      (pickFirstRequest codec st.nodes st.sched.pendingm E).isSome = true
  · rcases maybe_resend_response crypto (addr := addr) codec cparams st tr E h1 hinv
      ⟨hcl, hcs, hcp⟩
      ⟨hEl, hEs, by rw [hval, hsr]; rfl⟩ he2 with ⟨heq2, hnf⟩ | hresp
    · by_cases he1' :
          (pickFirstResponse codec st'.nodes st'.sched.pendingm E).isSome = true
      · left
        simp only [he1', he2, ↓reduceIte, Orders.NatNat, Orders.NatNatLess]
        right; exact ⟨trivial, by omega⟩
      · right
        have heq2' : pickFirstRequest codec st.nodes st.sched.pendingm E =
            pickFirstRequest codec st'.nodes st'.sched.pendingm E := heq2
        have he2' :
            (pickFirstRequest codec st'.nodes st'.sched.pendingm E).isSome =
            true := by rw [← heq2']; exact he2
        simp only [he1', he2, he2', Bool.false_eq_true, ↓reduceIte]
        refine ⟨hnf, ?_, ?_⟩ <;> simp [heq2']
    · left
      have hresp' :
          (pickFirstResponse codec st'.nodes st'.sched.pendingm E).isSome =
          true := hresp
      simp only [hresp', he2, ↓reduceIte, Orders.NatNat, Orders.NatNatLess]
      right; exact ⟨trivial, by omega⟩
  simp only [he2, Bool.false_eq_true, ↓reduceIte]
  by_cases he1' :
      (pickFirstResponse codec st'.nodes st'.sched.pendingm E).isSome = true
  · left
    simp only [he1', ↓reduceIte]
    split_ifs <;> simp only [Orders.NatNat, Orders.NatNatLess, true_and] <;>
        omega
  by_cases he2' :
      (pickFirstRequest codec st'.nodes st'.sched.pendingm E).isSome = true
  · left
    simp only [he1', he2', Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [Orders.NatNat, Orders.NatNatLess, true_and] <;>
        omega
  simp only [he1', he2', Bool.false_eq_true, ↓reduceIte]
  obtain ⟨-, -, -, -, -, -, hc7, -, hc9, -, -, hc12, -, -⟩ :=
      hinv.2.1 _ ⟨hcl, hcs⟩
  have hc7' := hc7 ⟨hcp, by rw [hcert]; rfl⟩
  have hdur' :
      st'.nodes[(interpretParams st.nodes).client]!.get!.params.duration =
      st.nodes[(interpretParams st.nodes).client]!.get!.params.duration := by
    rw [nextState_params crypto (addr := addr) codec st tr]
  obtain ⟨hTA, hTB⟩ := tr_timer_step2 crypto (addr := addr) codec st tr _ hcl hcs hcp
    (hinv.2.1 _ ⟨hcl, hcs⟩).named
  have hnores :
      ∀ ctx t, tr = .local_ (interpretParams st.nodes).client ctx (.timeout t) →
      t ≤ st.sched.time →
      ¬ (st.nodes[(interpretParams st.nodes).client]!.get!.sent +
          st.nodes[(interpretParams st.nodes).client]!.get!.params.duration <
          (if t > st.nodes[(interpretParams st.nodes).client]!.get!.time then t
            else st.nodes[(interpretParams st.nodes).client]!.get!.time) ∧
        st.nodes[(interpretParams st.nodes).client]!.get!.cert = none) := by
    intro ctx t htr ht hres
    apply he2'
    have hTSO := tr_timeout_send_ok (Nonce := Nonce) crypto codec cparams st
      hinv hcl hcs hcp hrecv ctx t ht hres.1
    have hsr' := sendRequest_on_timeout crypto (addr := addr) codec cparams st tr E h1 hinv
      ⟨hEl, hEs⟩ hstab (by rw [htr]; exact hTSO)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hsr'
    simp only [pickFirstRequest]
    rw [hparams]
    exact tr_pick_first_isSome _ x hx
  have hsent' : st'.nodes[(interpretParams st.nodes).client]!.get!.sent =
      st.nodes[(interpretParams st.nodes).client]!.get!.sent := by
    by_cases hT : ∃ ctx t, tr = .local_ (interpretParams st.nodes).client
        ctx (.timeout t) ∧ t ≤ st.sched.time
    · obtain ⟨ctx, t, htr, ht⟩ := hT
      rcases (hTA ctx t htr ht).2 with hr | ⟨-, hr⟩
      · exact absurd ⟨hr.1, hr.2.1⟩ (hnores ctx t htr ht)
      · exact hr
    · exact (hTB hT).2
  rw [hdur', hsent']
  unfold Time NodeID at *
  set c := (interpretParams st.nodes).client with hcdef
  have htime : st.sched.time ≤ st'.sched.time :=
    (nextState_time crypto (addr := addr) (ClientImplementation.program.handle codec) st tr).1
  have hnr : ∀ ctx t, tr = .local_ c ctx (.timeout t) → t ≤ st.sched.time →
      (if t > st.nodes[c]!.get!.time then t else st.nodes[c]!.get!.time) ≤
        (st.nodes[c]!.get!.params.duration + st.nodes[c]!.get!.sent) := by
    intro ctx t htr ht
    have := hnores ctx t htr ht
    rw [hcert] at this
    simp only [and_true, not_lt] at this
    (try unfold Time NodeID at *); omega
  by_cases hlt : st.sched.time <
      (st.nodes[c]!.get!.params.duration + st.nodes[c]!.get!.sent) + 1
  · rcases tr_time_step crypto (addr := addr) (ClientImplementation.program.handle codec) st
        tr with
      ht' | ⟨-, -, ht'⟩
    · right
      have ht'' : st'.sched.time = st.sched.time := ht'
      simp only [ht'', hlt, ↓reduceIte]
      refine ⟨fun hF => ?_, trivial, trivial⟩
      have :=
          tr_tick_fair (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
          hF
      have : st'.sched.time = st.sched.time + 1 := this
      (try unfold Time NodeID at *); omega
    · left
      have ht'' : st'.sched.time = st.sched.time + 1 := ht'
      rw [ht'']
      simp only [hlt, ↓reduceIte]
      split_ifs <;> simp only [Orders.NatNat, Orders.NatNatLess, true_and] <;>
        ((try unfold Time NodeID at *); omega)
  have hlt' : ¬ st'.sched.time <
      (st.nodes[c]!.get!.params.duration + st.nodes[c]!.get!.sent) + 1 := by
    (try unfold Time NodeID at *); omega
  simp only [hlt, hlt', ↓reduceIte]
  have hprem : c < st.nodes.length ∧
      (c ∈ st.sched.donet → st.sched.time > st.sched.donet.get! c) :=
    ⟨hcl, fun hin => by
      have := hc12 ⟨hin, hcp⟩; (try unfold Time NodeID at *); omega⟩
  by_cases hF : SimpleNetwork.Fair (EnumeratedNetwork.Task.timeoutF c) st tr
  · left
    obtain ⟨ctx, t, htr, ht, hgt⟩ := tr_timeout_fair_shape st tr c hF hprem
    have hT1 : st'.nodes[c]!.get!.time =
        (if t > st.nodes[c]!.get!.time then t else st.nodes[c]!.get!.time) :=
      (hTA ctx t htr ht).1
    have hnr' := hnr ctx t htr ht
    have hdon : st'.sched.donet.get? c = some t := by
      have :=
        tr_donet_timeout (addr := addr) crypto (ClientImplementation.program.handle codec) st c
        ctx t
        ⟨hcl, hcs, ht⟩ (by
          by_cases hin : c ∈ st.sched.donet
          · exact Or.inr (hgt hin)
          · exact Or.inl hin)
      rw [← htr] at this; exact this
    have hmem' : c ∈ st'.sched.donet :=
      (Dafny.Map.mem_iff_get?_isSome _ _).2 (by rw [hdon]; rfl)
    simp only [hmem', ↓reduceIte, Orders.NatNat, Orders.NatNatLess, true_and]
    right
    rw [hT1]
    by_cases hin : c ∈ st.sched.donet
    · have h12 := hc12 ⟨hin, hcp⟩
      have hgt' := hgt hin
      simp only [hin, ↓reduceIte]
      split_ifs at hnr' ⊢ <;> ((try unfold Time NodeID at *); omega)
    · have h9 := hc9 hin
      simp only [hin, ↓reduceIte]
      split_ifs at hnr' ⊢ <;> ((try unfold Time NodeID at *); omega)
  · right
    refine ⟨hF, ?_, trivial⟩
    have hkeepT : st'.nodes[c]!.get!.time = st.nodes[c]!.get!.time ∧
        st'.sched.donet.get? c = st.sched.donet.get? c := by
      by_cases hT : ∃ ctx t, tr = .local_ c ctx (.timeout t) ∧ t ≤ st.sched.time
      · obtain ⟨ctx, t, htr, ht⟩ := hT
        have hng : c ∈ st.sched.donet ∧ t ≤ st.sched.donet.get! c := by
          by_contra hng
          apply hF
          rw [htr]
          refine tr_timeout_fair_of st c ctx t ht (fun hin => ?_)
          by_contra hle
          exact hng ⟨hin, by ((try unfold Time NodeID at *); omega)⟩
        have h12 := hc12 ⟨hng.1, hcp⟩
        refine ⟨?_, ?_⟩
        · have hT1 : st'.nodes[c]!.get!.time =
              (if t > st.nodes[c]!.get!.time then
                  t else st.nodes[c]!.get!.time) :=
            (hTA ctx t htr ht).1
          rw [hT1]
          split_ifs <;> ((try unfold Time NodeID at *); omega)
        · rcases nextState_donet crypto (addr := addr)
              (ClientImplementation.program.handle codec) st tr c with
            h | ⟨ctx', et, htr', -, hc', -⟩
          · exact h
          · rw [htr] at htr'
            simp only [EnumeratedNetwork.Transition.local_.injEq,
              EnumeratedNetwork.LocalTransition.timeout.injEq] at htr'
            obtain ⟨-, -, rfl⟩ := htr'
            rcases hc' with hc' | hc'
            · exact absurd hng.1 hc'
            · (try unfold Time NodeID at *); omega
      · obtain ⟨h1', -⟩ := hTB hT
        refine ⟨h1', ?_⟩
        rcases nextState_donet crypto (addr := addr)
            (ClientImplementation.program.handle codec) st tr c with
          h | ⟨ctx', et, htr', het, -, -⟩
        · exact h
        · exact absurd ⟨ctx', et, htr', het⟩ hT
    have hmemeq : (c ∈ st'.sched.donet) ↔ (c ∈ st.sched.donet) := by
      rw [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.mem_iff_get?_isSome,
          hkeepT.2]
    have hT1 : st'.nodes[c]!.get!.time = st.nodes[c]!.get!.time := hkeepT.1
    simp only [hT1, hmemeq]

theorem tq_measure_req {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s : ClientNetwork.State) (d : Nat)
    (hc : (interpretParams s.nodes).client < s.nodes.length ∧
      s.nodes[(interpretParams s.nodes).client]!.isSome = true) :
    let client := (interpretParams s.nodes).client
    let evt := pickFirstRequest codec s.nodes s.sched.pendingm d
    let cnode := s.nodes[client]!.get!
    let send := cnode.params.duration + cnode.sent
    let bit := if client ∈ s.sched.donet then 0 else 1
    let left := if cnode.time < bit + send then bit + send - cnode.time else 0
    measure_ crypto codec cparams (.requestF d) s =
      if evt.isSome = true then ((0, 0), EnumeratedNetwork.Task.messageF evt.get!)
      else if ¬ s.sched.stable = true then ((2, 0), EnumeratedNetwork.Task.stabilizeF)
      else if s.sched.time < send + 1 then ((1, send + 1 - s.sched.time),
                                            EnumeratedNetwork.Task.tickF)
      else ((0, left + 1), EnumeratedNetwork.Task.timeoutF client) := by
  intro client evt cnode send bit left
  simp only [measure_, hc, and_self, ↓reduceIte]
  rfl

theorem reachable_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (task : AbstractClient.Task) (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : ParamsFull cparams) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        ClientImplementation.program
      (AbstractClient.Fair (privateCall crypto codec) crypto codec)
      (fun _ _ => True) task st tr := by
  rcases task with tdest | _
  swap
  · exact reachable_task_response crypto (addr := addr) codec cparams .responseF
        st tr h1 h2 rfl
  unfold ProofBuilder.ReducedConditionsTaskAt
  dsimp only
  intro ⟨hinv, _⟩
  by_cases hfair : AbstractClient.Fair ((privateCall crypto) codec) crypto codec
      (.requestF tdest)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hfair
  right
  simp only [AbstractClient.Fair, AbstractClient.FairHelper,
      AbstractClient.ifHonest_some_eq] at hfair
  obtain ⟨hC, hnc⟩ := Classical.not_imp.mp hfair
  obtain ⟨hsend, hrecv, -, hdn, hdr⟩ := hC
  simp only [AbstractClient.proxy_old, ProofBuilder.interpretStateExtra,
    interpretExtra] at hsend hrecv hdn hdr
  obtain ⟨hcl, hcs, hcp⟩ := ex_interpretSend_some st.nodes hsend
  have hcert := tr_cert_none codec st.nodes hcl hcs hrecv
  have hite : ∀ (P : Prop) [Decidable P] (o : Option AbstractClient.Node),
      (if P then o else none).isSome = true → P := by
    intro P _ o h; by_contra hP; simp [hP] at h
  have hP := hite _ _ hdn
  simp only [hP.1, hP.2, and_self, ↓reduceIte] at hdr
  have hd : tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome = true ∧
      st.nodes[tdest]!.get!.recvreq.isNone = true := by
    obtain ⟨hP1, hP2⟩ := hP
    change tdest <
        (ProofBuilder.interpretNodes interpretNode codec cparams st).length
        at hP1
    change (ProofBuilder.interpretNodes interpretNode codec cparams
      st)[tdest]!.isSome = true at hP2
    change (ProofBuilder.interpretNodes interpretNode codec cparams
      st)[tdest]!.get!.recvreq.isNone = true at hdr
    rw [interpretNodes_length_eq] at hP1
    rw [interpretNodes_map_helper] at hP2 hdr
    have hs : st.nodes[tdest]!.isSome = true := by simpa using hP2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨hP1, hs, ?_⟩
    rw [hn] at hdr ⊢; simpa [interpretNodeHelper] using hdr
  obtain ⟨hdl, hds, hdr0⟩ := hd
  obtain ⟨hlen, -, hsome', -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hparams : interpretParams (EnumeratedNetwork.nextState crypto
      addr (ClientImplementation.program.handle codec) st tr).nodes =
        interpretParams st.nodes :=
    interpretParams_next crypto (addr := addr) codec st tr
  have hinv' := reachable_invar crypto (addr := addr) codec cparams st tr h1 hinv
  set st' :=
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    with hst'def
  have hcl' : (interpretParams st'.nodes).client < st'.nodes.length := by
    rw [hparams, hlen]; exact hcl
  have hcs' : st'.nodes[(interpretParams st'.nodes).client]!.isSome = true := by
    rw [hparams, hsome']; exact hcs
  have hrr' : st'.nodes[tdest]!.get!.recvreq.isNone = true := by
    by_contra hns
    have hns' : st'.nodes[tdest]!.get!.recvreq.isSome = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hns
    rcases client_nextState_cases crypto (addr := addr) codec st tr with
      ⟨hn, -, -⟩ | ⟨dest, ctx, l, rfl, hok, hst⟩
    · have hn' : st'.nodes = st.nodes := hn
      rw [hn'] at hns'
      simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hdr0 hns'
      exact hns' hdr0
    · have hdd : dest = tdest := by
        by_contra hne
        have hx : st'.nodes[tdest]! = st.nodes[tdest]! := by
          simp only [hst'def, hst, getElem!_set_eq, hne, false_and, ↓reduceIte]
        rw [hx] at hns'
        simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hdr0 hns'
        exact hns' hdr0
      subst hdd
      have hm := matched_request_receive crypto (addr := addr) codec cparams st
        (.local_ dest ctx l) dest h1 hinv ⟨hdl, hds⟩ hdr0 hns' trivial hP
      apply hnc
      have hft : NetworkAbstraction.filterTransition st
          (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
              ClientAPI.Context Nonce) =
          .local_ dest ctx l := by
        simp [NetworkAbstraction.filterTransition]
      rw [hft]
      simp only [true_and] at hm ⊢
      have hP' : dest <
            (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes.length ∧
          (ProofBuilder.interpretStateExtra codec cparams
            interpretExtra interpretNode st).nodes[dest]!.isSome = true := hP
      rw [ite_eq_left hP']
      exact hm
  clear hfair hnc hdn hdr hite
  set c := (interpretParams st.nodes).client with hcdef
  set evts := pendingRequestsBetween codec st.sched.pendingm c tdest with hevts
  set evts' :=
      pendingRequestsBetween codec st'.sched.pendingm c tdest with hevts'
  have hstab_of : ∀ e ∈ st.sched.pendingm, st.sched.stable = true := by
    intro e he
    by_contra hs
    have := hinv.2.2.2.2.1 hs
    rw [Finset.card_eq_zero] at this
    rw [this] at he; simp at he
  have hnodel :
      ∀ e ∈ evts, ¬ SimpleNetwork.Fair (EnumeratedNetwork.Task.messageF e) st tr := by
    intro e he hF
    have he0 := he
    simp only [hevts, pendingRequestsBetween, Finset.mem_filter] at he0
    have := on_receive_request crypto (addr := addr) codec cparams st tr tdest e h1 hinv
      ⟨hdl, hds⟩ ⟨hcl, hcs⟩ hdr0 (hstab_of e he0.1) he hF
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hrr' this
    exact this hrr'
  have hsub : evts ⊆ evts' := by
    intro e he
    have he0 := he
    simp only [hevts, pendingRequestsBetween, Finset.mem_filter] at he0
    by_contra hn
    have hn' : e ∉ st'.sched.pendingm := fun h => hn (by
      simp only [hevts', pendingRequestsBetween, Finset.mem_filter];
          exact ⟨h, he0.2⟩)
    exact hnodel e he (tr_removed crypto (addr := addr) _ st tr e he0.1 hn')
  have hnew : ∀ e ∈ evts', e ∈ evts ∨ e.created = st.sched.time := by
    intro e he
    have he0 := he
    simp only [hevts', pendingRequestsBetween, Finset.mem_filter] at he0
    rcases tr_pending_new crypto (addr := addr) codec st tr e he0.1 with h | h
    · left; simp only [hevts, pendingRequestsBetween, Finset.mem_filter];
          exact ⟨h, he0.2⟩
    · right; exact h
  have hle : ∀ e ∈ evts, e.created ≤ st.sched.time := fun e he =>
    (tr_req_facts crypto (addr := addr) codec cparams st hinv hcl hcs tdest e he).2.2.2.1
  have hE : pickFirstRequest codec st.nodes st.sched.pendingm tdest =
      Set_.pick (eventsCreatedAt evts (Set_.min_ (eventsCreated evts))) := rfl
  have hE' : pickFirstRequest codec st'.nodes st'.sched.pendingm tdest =
      Set_.pick (eventsCreatedAt evts' (Set_.min_ (eventsCreated evts'))) := by
    simp only [pickFirstRequest, hparams]; rfl
  rw [tq_measure_req crypto codec cparams st tdest ⟨hcl, hcs⟩,
    tq_measure_req crypto codec cparams st' tdest ⟨hcl', hcs'⟩,
      hparams, hE, hE']
  rw [← hcdef]
  set P := Set_.pick
      (eventsCreatedAt evts (Set_.min_ (eventsCreated evts))) with hPdef
  set P' := Set_.pick
      (eventsCreatedAt evts' (Set_.min_ (eventsCreated evts'))) with hP'def
  by_cases hPs : P.isSome = true
  ·
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hPs
    have hem := tr_pick_mem _ e he
    have hem' := tr_first_stays evts evts' st.sched.time hsub hnew hle e hem
    have hcl'' : c < st'.nodes.length := by rw [hlen]; exact hcl
    have hcs'' : st'.nodes[c]!.isSome = true := by rw [hsome']; exact hcs
    have hPe : P' = some e := by
      apply tr_pick_unique _ e hem'
      intro y hy
      rw [tr_mem_eventsCreatedAt] at hy hem'
      have hy1 : y ∈ pendingRequestsBetween codec st'.sched.pendingm
          (interpretParams st'.nodes).client tdest := by
            rw [hparams]; exact hy.1
      have he1 : e ∈ pendingRequestsBetween codec st'.sched.pendingm
          (interpretParams st'.nodes).client tdest := by
            rw [hparams]; exact hem'.1
      exact tr_req_unique crypto (addr := addr) codec cparams st' hinv' hcl' hcs'
        tdest y e hy1 he1 (hy.2.trans hem'.2.symm)
    have hPs' : P'.isSome = true := by rw [hPe]; rfl
    simp only [hPs, hPs', ↓reduceIte]
    right
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      exact hnodel e ((tr_mem_eventsCreatedAt _ _ _).1 hem).1
    · trivial
    · simp [he, hPe]
  simp only [hPs, Bool.false_eq_true, ↓reduceIte]
  by_cases hstab : st.sched.stable = true
  swap
  · have hs0 : (st.sched.stable = true) = False := eq_false hstab
    simp only [hs0, not_false_eq_true, ↓reduceIte]
    by_cases hS : tr = .global .stabilize
    · left
      have hst' : st'.sched.stable = true := by
        rw [hst'def, hS]; exact tr_stabilize crypto (addr := addr) _ st
      simp only [hst', not_true_eq_false, ↓reduceIte]
      split_ifs <;> simp [Orders.NatNat, Orders.NatNatLess]
    · right
      have hst' : ¬ st'.sched.stable = true := fun h =>
        (tr_stable_step crypto (addr := addr) _ st tr h).elim hstab hS
      have hP'n : ¬ P'.isSome = true := by
        intro h
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
        have hy1 := ((tr_mem_eventsCreatedAt _ _ _).1 (tr_pick_mem _ y hy)).1
        simp only [hevts', pendingRequestsBetween, Finset.mem_filter] at hy1
        have h0 := hinv'.2.2.2.2.1 hst'
        rw [Finset.card_eq_zero] at h0
        rw [h0] at hy1; simp at hy1
      have hs1 : (st'.sched.stable = true) = False := eq_false hst'
      simp only [hP'n, hs1, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      refine ⟨?_, trivial, trivial⟩
      intro hF
      apply hS
      clear_value st'
      rcases tr with g | _
      · cases g
        · rfl
        · exact hF.elim
        · exact hF.elim
      · exact hF.elim
  have hst' : st'.sched.stable = true := nextState_stable crypto (addr := addr) _ st tr hstab
  simp only [hstab, hst', not_true_eq_false, ↓reduceIte]
  by_cases hP's : P'.isSome = true
  · left
    simp only [hP's, ↓reduceIte]
    split_ifs <;> simp [Orders.NatNat, Orders.NatNatLess]
  simp only [hP's, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨-, -, -, -, -, -, hc7, -, hc9, -, -, hc12, -, -⟩ :=
      hinv.2.1 _ ⟨hcl, hcs⟩
  have hc7' := hc7 ⟨hcp, by rw [hcert]; rfl⟩
  have hdur' :
      st'.nodes[(interpretParams st.nodes).client]!.get!.params.duration =
      st.nodes[(interpretParams st.nodes).client]!.get!.params.duration := by
    rw [nextState_params crypto (addr := addr) codec st tr]
  obtain ⟨hTA, hTB⟩ := tr_timer_step2 crypto (addr := addr) codec st tr _ hcl hcs hcp
    (hinv.2.1 _ ⟨hcl, hcs⟩).named
  have hnores :
      ∀ ctx t, tr = .local_ (interpretParams st.nodes).client ctx (.timeout t) →
      t ≤ st.sched.time →
      ¬ (st.nodes[(interpretParams st.nodes).client]!.get!.sent +
          st.nodes[(interpretParams st.nodes).client]!.get!.params.duration <
          (if t > st.nodes[(interpretParams st.nodes).client]!.get!.time then t
            else st.nodes[(interpretParams st.nodes).client]!.get!.time) ∧
        st.nodes[(interpretParams st.nodes).client]!.get!.cert = none) := by
    intro ctx t htr ht hres
    apply hP's
    have hTSO := tr_timeout_send_ok (Nonce := Nonce) crypto codec cparams st
      hinv hcl hcs hcp hrecv ctx t ht hres.1
    have hsr' := sendRequest_on_timeout crypto (addr := addr) codec cparams st tr tdest h1 hinv
      ⟨hdl, hds⟩ hstab (by rw [htr]; exact hTSO)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hsr'
    exact tr_pick_first_isSome _ x hx
  have hsent' : st'.nodes[(interpretParams st.nodes).client]!.get!.sent =
      st.nodes[(interpretParams st.nodes).client]!.get!.sent := by
    by_cases hT : ∃ ctx t, tr = .local_ (interpretParams st.nodes).client
        ctx (.timeout t) ∧ t ≤ st.sched.time
    · obtain ⟨ctx, t, htr, ht⟩ := hT
      rcases (hTA ctx t htr ht).2 with hr | ⟨-, hr⟩
      · exact absurd ⟨hr.1, hr.2.1⟩ (hnores ctx t htr ht)
      · exact hr
    · exact (hTB hT).2
  simp only [← hcdef] at *
  rw [hdur', hsent']
  unfold Time NodeID at *
  have htime : st.sched.time ≤ st'.sched.time :=
    (nextState_time crypto (addr := addr) (ClientImplementation.program.handle codec) st tr).1
  have hnr : ∀ ctx t, tr = .local_ c ctx (.timeout t) → t ≤ st.sched.time →
      (if t > st.nodes[c]!.get!.time then t else st.nodes[c]!.get!.time) ≤
        (st.nodes[c]!.get!.params.duration + st.nodes[c]!.get!.sent) := by
    intro ctx t htr ht
    have := hnores ctx t htr ht
    rw [hcert] at this
    simp only [and_true, not_lt] at this
    exact le_of_le_of_eq this (Nat.add_comm _ _)
  by_cases hlt : st.sched.time <
      (st.nodes[c]!.get!.params.duration + st.nodes[c]!.get!.sent) + 1
  · rcases tr_time_step crypto (addr := addr) (ClientImplementation.program.handle codec) st
        tr with
      ht' | ⟨-, -, ht'⟩
    · right
      have ht'' : st'.sched.time = st.sched.time := ht'
      simp only [ht'', hlt, ↓reduceIte]
      refine ⟨fun hF => ?_, trivial, trivial⟩
      have :=
          tr_tick_fair (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
          hF
      have : st'.sched.time = st.sched.time + 1 := this
      rw [ht''] at this
      exact absurd this (Nat.ne_of_lt (Nat.lt_succ_self _))
    · left
      have ht'' : st'.sched.time = st.sched.time + 1 := ht'
      rw [ht'']
      simp only [hlt, ↓reduceIte]
      split_ifs <;> simp only [Orders.NatNat, Orders.NatNatLess, true_and] <;>
          omega
  have hlt' : ¬ st'.sched.time <
      (st.nodes[c]!.get!.params.duration + st.nodes[c]!.get!.sent) + 1 := by
    unfold Time at hlt htime ⊢; omega
  simp only [hlt, hlt', ↓reduceIte]
  have hprem : c < st.nodes.length ∧
      (c ∈ st.sched.donet → st.sched.time > st.sched.donet.get! c) :=
    ⟨hcl, fun hin => by
      have := hc12 ⟨hin, hcp⟩; (try unfold Time NodeID at *); omega⟩
  by_cases hF : SimpleNetwork.Fair (EnumeratedNetwork.Task.timeoutF c) st tr
  · left
    obtain ⟨ctx, t, htr, ht, hgt⟩ := tr_timeout_fair_shape st tr c hF hprem
    have hT1 : st'.nodes[c]!.get!.time =
        (if t > st.nodes[c]!.get!.time then t else st.nodes[c]!.get!.time) :=
      (hTA ctx t htr ht).1
    have hnr' := hnr ctx t htr ht
    have hdon : st'.sched.donet.get? c = some t := by
      have :=
        tr_donet_timeout (addr := addr) crypto (ClientImplementation.program.handle codec) st c
        ctx t
        ⟨hcl, hcs, ht⟩ (by
          by_cases hin : c ∈ st.sched.donet
          · exact Or.inr (hgt hin)
          · exact Or.inl hin)
      rw [← htr] at this; exact this
    have hmem' : c ∈ st'.sched.donet :=
      (Dafny.Map.mem_iff_get?_isSome _ _).2 (by rw [hdon]; rfl)
    simp only [hmem', ↓reduceIte, Orders.NatNat, Orders.NatNatLess, true_and]
    right
    rw [hT1]
    by_cases hin : c ∈ st.sched.donet
    · have h12 := hc12 ⟨hin, hcp⟩
      have hgt' := hgt hin
      simp only [hin, ↓reduceIte]
      split_ifs at hnr' ⊢ <;> ((try unfold Time NodeID at *); omega)
    · have h9 := hc9 hin
      simp only [hin, ↓reduceIte]
      split_ifs at hnr' ⊢ <;> ((try unfold Time NodeID at *); omega)
  · right
    refine ⟨hF, ?_, trivial⟩
    have hkeepT : st'.nodes[c]!.get!.time = st.nodes[c]!.get!.time ∧
        st'.sched.donet.get? c = st.sched.donet.get? c := by
      by_cases hT : ∃ ctx t, tr = .local_ c ctx (.timeout t) ∧ t ≤ st.sched.time
      · obtain ⟨ctx, t, htr, ht⟩ := hT
        have hng : c ∈ st.sched.donet ∧ t ≤ st.sched.donet.get! c := by
          by_contra hng
          apply hF
          rw [htr]
          refine tr_timeout_fair_of st c ctx t ht (fun hin => ?_)
          by_contra hle
          exact hng ⟨hin, by ((try unfold Time NodeID at *); omega)⟩
        have h12 := hc12 ⟨hng.1, hcp⟩
        refine ⟨?_, ?_⟩
        · have hT1 : st'.nodes[c]!.get!.time =
              (if t > st.nodes[c]!.get!.time then
                  t else st.nodes[c]!.get!.time) :=
            (hTA ctx t htr ht).1
          rw [hT1]
          split_ifs <;> ((try unfold Time NodeID at *); omega)
        · rcases nextState_donet crypto (addr := addr)
              (ClientImplementation.program.handle codec) st tr c with
            h | ⟨ctx', et, htr', -, hc', -⟩
          · exact h
          · rw [htr] at htr'
            simp only [EnumeratedNetwork.Transition.local_.injEq,
              EnumeratedNetwork.LocalTransition.timeout.injEq] at htr'
            obtain ⟨-, -, rfl⟩ := htr'
            rcases hc' with hc' | hc'
            · exact absurd hng.1 hc'
            · (try unfold Time NodeID at *); omega
      · obtain ⟨h1', -⟩ := hTB hT
        refine ⟨h1', ?_⟩
        rcases nextState_donet crypto (addr := addr)
            (ClientImplementation.program.handle codec) st tr c with
          h | ⟨ctx', et, htr', het, -, -⟩
        · exact h
        · exact absurd ⟨ctx', et, htr', het⟩ hT
    have hmemeq : (c ∈ st'.sched.donet) ↔ (c ∈ st.sched.donet) := by
      rw [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.mem_iff_get?_isSome,
          hkeepT.2]
    have hT1 : st'.nodes[c]!.get!.time = st.nodes[c]!.get!.time := hkeepT.1
    simp only [hT1, hmemeq]

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters)) :
    ProofBuilder.Params.Agree
      (fun p : ClientImplementation.ImplParameters => p.toPublicParameters)
      cparams ∧ Codec.Invertible codec →
      ClientImplementation.implParamsOkAt (crypto.directory addr) cparams →
      AbstractClient.Reachable (privateCall crypto) crypto addr codec cparams
        (refinement crypto addr)
        ClientImplementation.program ClientImplementation.interface := by
  rintro ⟨hag, hc⟩ ⟨hI, hD, hN⟩
  have hp := ParamsFull.of_agree hag hI
  refine ⟨Orders.natNat_spec, ?_, ?_, programHandleValid crypto codec, ?_,
      ?_, ?_, ?_, ?_⟩
  ·
    constructor
    · intro x y
      simp only [AbstractClient.spec, AbstractClient.QueryEquivalence,
        AbstractClient.CheckReceivedMessageEquivalence]
      constructor <;> rintro ⟨a, b, c, d⟩ <;>
          exact ⟨a.symm, b.symm, fun p => (c p).symm, d.symm⟩
    · rintro x y z ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩
      exact ⟨a.trans a', b.trans b', fun p => (c p).trans (c' p), d.trans d'⟩
  ·
    intro ast id evt qy qy' heq
    obtain ⟨a, b, c, d⟩ := heq
    simp only [AbstractClient.spec, AbstractClient.QueryValid,
      AbstractClient.QueryValidHelper,
      AbstractClient.CheckReceivedMessageOk, a, b, d]
    have : ∀ p, qy.checkReceivedMessage p () = qy'.checkReceivedMessage p () :=
        c
    simp only [this]
  · intro st
    exact reachable_state crypto (addr := addr) codec cparams st hc hp hD hN
  · intro st id evt
    exact reachable_query_init crypto (addr := addr) codec cparams st id evt hc hp hD hN
  · intro st tr ⟨hinv, _⟩
    exact ⟨reachable_invar crypto (addr := addr) codec cparams st tr hc hinv,
      reachable_extra_next crypto (addr := addr) codec cparams st tr hc hinv,
      reachable_node_next crypto (addr := addr) codec cparams st tr hc hinv⟩
  · intro st tr id evt h
    exact reachable_query_next crypto (addr := addr) codec cparams st tr id evt hc
        h.1 h.2.1 h.2.2.1 h
  · intro task st tr
    exact reachable_task crypto (addr := addr) codec cparams task st tr hc hp

theorem codec_invertible_request (msg : ClientImplementation.Message)
    (h : match msg with | .request _ => True | _ => False) :
    let codec := ClientImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  rcases msg with val | _ | _ <;> simp at h
  simp [ClientImplementation.messageCodec, ClientImplementation.encodeMessage,
    ClientImplementation.decodeMessage]

theorem codec_invertible_response (msg : ClientImplementation.Message)
    (h : match msg with | .response _ _ => True | _ => False) :
    let codec := ClientImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  rcases msg with _ | ⟨src, raw⟩ | _ <;> simp at h
  have hl := StreamCodec.nat_losslessFor src raw
  simp only [StreamCodec.losslessFor, beq_iff_eq] at hl
  simp [ClientImplementation.messageCodec, ClientImplementation.encodeMessage,
    ClientImplementation.decodeMessage, hl]

theorem codec_invertible_rawResponse (msg : ClientImplementation.Message)
    (h : match msg with | .rawResponse _ => True | _ => False) :
    let codec := ClientImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  rcases msg with _ | _ | oval <;> simp at h
  rcases oval with _ | v <;>
  simp [ClientImplementation.messageCodec, ClientImplementation.encodeMessage,
    ClientImplementation.decodeMessage, ClientImplementation.encodeViewValue]

theorem codec_invertible :
    Codec.Invertible ClientImplementation.messageCodec := by
  intro msg
  simp only [Codec.invertibleFor, beq_iff_eq]
  rcases msg with val | ⟨src, raw⟩ | oval
  · exact codec_invertible_request _ trivial
  · exact codec_invertible_response _ trivial
  · exact codec_invertible_rawResponse _ trivial

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf ClientImplementation.Node Nonce (Nat × Nat)
          (AbstractClient.sig
          (PrivParams := ClientImplementation.PrivateParameters)
          (Codec.Bytes ClientImplementation.Message →
          AbstractClient.PrivateCall Private)
          Private ClientImplementation.Message) :=
  { prog := ClientImplementation.leaf,
    spec := AbstractClient.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := ClientImplementation.implParamsOkAt }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  · intro codec params input hevt
    rcases input with ⟨sys, env, ctx, evt⟩
    rcases evt with _ | _ | _ <;> simp at hevt
    rfl
  · intro params node h
    simpa [ProofBuilder.networkProgram, proof, ClientImplementation.leaf,
      ClientImplementation.empty] using h
  · intro crypto addr codec params hI h
    exact reachable crypto (addr := addr) codec params h hI

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom (fun dir p =>
      ProofBuilder.Params.UI dir p ∧
      ProofBuilder.Params.Agree ClientAPI.Parameters.priv p ∧
      ClientImplementation.NamedNodes p)
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h =>
    ClientImplementation.implParamsOk_of_ui h.1 h.2.1 h.2.2⟩

end ClientRemoveNetwork
