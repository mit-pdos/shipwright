import Lib4.LogManager.Query

open Runtime (NodeID Time Event Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

theorem code_nudgeDests_mem (node : LogManagerImplementation.Node) (num : SeqNum)
    (recs : List CheckpointCodec.Record) (x : NodeID) :
    x ∈ LogManagerImplementation.nudgeDests node num recs ↔
      ((∃ r ∈ recs, r.src = x) ∧ x ≠ node.params.id ∧ x < node.params.size) ∨
      (x = node.params.id ∧ num ∈ node.snaps ∧ node.params.id < node.params.size) := by
  unfold LogManagerImplementation.nudgeDests
  dsimp only
  have hf : x ∈ (recs.map (·.src)).filter
      (fun v => v != node.params.id && decide (v < node.params.size)) ↔
      (∃ r ∈ recs, r.src = x) ∧ x ≠ node.params.id ∧ x < node.params.size := by
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [List.mem_cons, hf]
    constructor
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, hc⟩
      · exact Or.inl h
    · rintro (h | ⟨rfl, -⟩)
      · exact Or.inr h
      · exact Or.inl rfl
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [hf]
    constructor
    · exact Or.inl
    · rintro (h | ⟨-, h1, h2⟩)
      · exact h
      · exact absurd ⟨h1, h2⟩ hc

theorem spec_nudgeDests_mem (id : NodeID) (node : AbstractLogManager.Node) (num : SeqNum)
    (cert : Runtime.Message) (recs : List CheckpointCodec.Record)
    (hd : CheckpointCodec.decodeRecords cert = some recs) (x : NodeID) :
    x ∈ AbstractLogManager.nudgeDests id node num cert ↔
      ((∃ r ∈ recs, r.src = x) ∧ x ≠ id) ∨ (x = id ∧ num ∈ node.snaps) := by
  unfold AbstractLogManager.nudgeDests AbstractLogManager.certVoters
  rw [hd]
  simp only [Option.elim_some, Finset.mem_union, Finset.mem_filter,
    CheckpointCodec.voters, Dafny.Set.mem_ofFn]
  have hv : (∃ i, i < recs.length ∧ recs[i]!.src = x) ↔ ∃ r ∈ recs, r.src = x := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨recs[i], List.getElem_mem hi, by rw [getElem!_pos recs i hi]⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact ⟨i, hi, by rw [getElem!_pos recs i hi]⟩
  rw [hv]
  split
  · rename_i hc
    simp only [Finset.mem_singleton, hc, and_true]
  · rename_i hc
    simp only [Finset.notMem_empty, hc, and_false, or_false]

theorem nudgeDests_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (num : SeqNum)
    (cert : Runtime.Message) (recs : List CheckpointCodec.Record)
    (hd : CheckpointCodec.decodeRecords cert = some recs) (x : NodeID)
    (hx : x < node.params.size) (hid : node.params.id < node.params.size) :
    x ∈ AbstractLogManager.nudgeDests node.params.id
        (interpretNodeHelper crypto codec node) num cert ↔
      x ∈ LogManagerImplementation.nudgeDests node num recs := by
  rw [spec_nudgeDests_mem _ _ _ _ recs hd, code_nudgeDests_mem]
  have e : (interpretNodeHelper crypto codec node).snaps = node.snaps := rfl
  rw [e]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2, hx⟩
    · exact Or.inr ⟨h1, h2, hid⟩
  · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

theorem checkStable_decodes (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (size : Nat) (num : SeqNum) (cert : Runtime.Message)
    (hn : 0 < num)
    (h : (LogManagerImplementation.checkStable codec verify size num cert ()).isSome =
      true) :
    ∃ recs, CheckpointCodec.decodeRecords cert = some recs := by
  rcases hd : CheckpointCodec.decodeRecords cert with _ | recs
  · rw [checkStable_is] at h
    unfold checkStableOf at h
    simp [Nat.pos_iff_ne_zero.mp hn, hd] at h
  · exact ⟨recs, rfl⟩

theorem ckCheck_isSome_code {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) {num : SeqNum}
    {cert : Runtime.Message} (hn : 0 < num) :
    (ckCheck crypto codec (Private.mk st.nodes st.sched.signed) num cert).isSome = true ↔
      (LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length num cert ()).isSome = true := by
  rw [ckCheck_isSome_iff crypto codec _ hn]
  constructor
  · rintro ⟨s, hs⟩
    show (LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      st.nodes.length num cert ()).isSome = true
    rw [hs]; rfl
  · intro h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
    have hg := valid_digest_genuine crypto (addr := addr) codec cparams st h1 h2 hn hd
    exact ⟨crypto.unhash d, by
      show LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length num cert () = _
      rw [hd, hg]⟩

theorem sends_nudge_is {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (dest : NodeID) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce))
    (k : NodeID × SeqNum) (hk : k.1 < st.nodes.length) :
    AbstractLogManager.SendsNudge (privateCall crypto codec)
        (aState crypto codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k ↔
      NudgeSendC crypto codec st (.local_ dest ctx l) k.1 k.2 := by
  obtain ⟨hd, hs, hle⟩ := hok
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hn := (a_nodeAt (crypto := crypto) codec cparams st dest).2.2 ⟨hd, hs⟩
  have hidle := tr_idle_iff (crypto := crypto) codec st.nodes[dest]!.get! ctx
  have hpriv : (aState crypto codec cparams st).extra.priv =
      Private.mk st.nodes st.sched.signed := rfl
  have htime : (aState crypto codec cparams st).time = st.sched.time := rfl
  unfold AbstractLogManager.SendsNudge AbstractLogManager.TicksDue NudgeSendC
  simp only [hb, hn, hpriv, htime]
  have hsize := hinv.size
  have hid := hinv.id
  generalize st.nodes[dest]!.get! = n at hidle hsize hid hinv ⊢
  cases l with
  | timeout t =>
    have hdu := tr_dueAt_iff (crypto := crypto) codec hinv t
    simp only at hle ⊢
    have e1 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
    rw [e1]
    constructor
    · rintro ⟨⟨hT, -, hdue⟩, hlow, hck, hmem, hk2⟩
      have hpos : 0 < ctx.wm () := Nat.lt_of_le_of_lt (Nat.zero_le _) hlow
      have hcs := (ckCheck_isSome_code crypto (addr := addr) codec cparams st h1 h2
        hpos).1 hck
      obtain ⟨recs, hrec⟩ := checkStable_decodes codec _ _ _ _ hpos hcs
      refine ⟨⟨t, rfl, hdu.2 hdue⟩, fun hI => (hidle.1 hI) hT, hlow, hk2, recs,
        hrec, ?_, ?_⟩
      · rw [hk2, hsize]; exact hcs
      · rw [hk2]
        rw [← hid] at hmem
        exact (nudgeDests_iff crypto codec n _ _ recs hrec k.1
          (by rw [hsize]; exact hk) (by rw [hsize, hid]; exact hd)).1 hmem
    · rintro ⟨⟨t', ht', hdue⟩, hI, hlow, hk2, recs, hrec, hcs, hmem⟩
      cases ht'
      have hpos : 0 < ctx.wm () := Nat.lt_of_le_of_lt (Nat.zero_le _) hlow
      rw [hk2] at hcs hmem
      rw [hsize] at hcs
      refine ⟨⟨Classical.byContradiction fun hT => hI (hidle.2 hT), hle,
        hdu.1 hdue⟩, hlow,
        (ckCheck_isSome_code crypto (addr := addr) codec cparams st h1 h2 hpos).2 hcs,
        ?_, hk2⟩
      rw [← hid]
      exact (nudgeDests_iff crypto codec n _ _ recs hrec k.1
        (by rw [hsize]; exact hk) (by rw [hsize, hid]; exact hd)).2 hmem
  | interrupt => simp
  | message c src m p => simp

theorem nudge_stable_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (id : NodeID) (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (num : SeqNum) (cert : Runtime.Message) (recs : List CheckpointCodec.Record)
    (hn : 0 < num) (hrec : CheckpointCodec.decodeRecords cert = some recs)
    (hcs : (LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes[id]!.get!.params.size num cert ()).isSome = true)
    (d : NodeID) (hd : d ∈ LogManagerImplementation.nudgeDests st.nodes[id]!.get! num recs) :
    (∃ v, ckCheck crypto codec (Private.mk st.nodes st.sched.signed) num cert = some v) ∧
    (HonestAt st.nodes d → ∃ s, SignedCk crypto codec st.sched.signed d num s) := by
  have hinv := mc_nodeInvarAt h2 id hid.1 hid.2
  rw [hinv.size] at hcs
  refine ⟨Option.isSome_iff_exists.1
    ((ckCheck_isSome_code crypto (addr := addr) codec cparams st h1 h2 hn).2 hcs), ?_⟩
  intro hh
  rcases (code_nudgeDests_mem _ _ _ d).1 hd with ⟨⟨r, hr, rfl⟩, -, -⟩ | ⟨rfl, hsn, -⟩
  · obtain ⟨-, hdec, hver⟩ := checkStable_record_mem codec _ _ num cert recs hn hrec hcs r hr
    have hsig := mc_verifier_signed crypto st r.src r.raw r.sig hh hver
    obtain ⟨n', s, hs, -⟩ := h2.signed (EnumeratedNetwork.Envelope.mk r.src r.raw)
      ⟨hsig, hh.1, hh.2⟩
    simp only at hs
    rw [hs] at hdec
    simp only [voteRaw, decodes codec _ h1] at hdec
    subst hdec
    refine ⟨s, ?_⟩
    unfold SignedCk
    have : EnumeratedNetwork.Envelope.mk r.src (voteRaw codec _ (crypto.hash s)) ∈
        st.sched.signed := hs ▸ hsig
    exact this
  · have hCk := (h2.pend h1).2.1
    rw [hinv.id]
    exact ⟨_, hCk.2.2 id num ⟨hid, hsn⟩⟩

end LogManagerRemoveNetwork
