import Lib4.LogManager.Transition
import Lib4.LogManager.HandleValid
import Lib4.LogManager.Guards
import Framework.Link.ParamsProof

open Runtime (NodeID Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

variable {NonceC : Type} {crypto : EnumeratedNetwork.Cryptosystem NonceC}

private theorem q_ckCreated_in (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × NodeID × SeqNum)
    (x : Nat) :
    x ∈ ckCreated codec pm k ↔ ∃ e, e ∈ pm ∧ CkEv codec e k ∧
      e.created = x := by
  simp [ckCreated, and_assoc]

private theorem q_fetchCreated_in
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × NodeID × SeqNum)
    (x : Nat) :
    x ∈ fetchCreated codec pm k ↔ ∃ e, e ∈ pm ∧ FetchEv codec e k ∧
      e.created = x := by
  simp [fetchCreated, and_assoc]

private theorem q_decCreated_in
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × SeqNum × Nat ×
        ValueCertificate) (x : Nat) :
    x ∈ decCreated codec pm k ↔ ∃ e, e ∈ pm ∧ DecEv codec e k ∧
      e.created = x := by
  simp [decCreated, and_assoc]

private theorem q_stableCreated_in
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × SeqNum) (x : Nat) :
    x ∈ stableCreated codec pm k ↔ ∃ e, e ∈ pm ∧ StabEv codec e k ∧
      e.created = x := by
  simp [stableCreated, and_assoc]

private theorem q_ckcast_mem
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (num : SeqNum) :
    Dafny.IMap.Mem (ckcastOf crypto codec st) num := by
  simp [Dafny.IMap.Mem, ckcastOf, ckcastParts, Dafny.IMap.ofPred]

private theorem q_ckcast_get
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (num : SeqNum)
    (hm : Dafny.IMap.Mem (ckcastOf crypto codec st) num) :
    Dafny.IMap.get (ckcastOf crypto codec st) num hm =
      ckcastNum crypto codec st.nodes st.sched.signed num := by
  simp [Dafny.IMap.get, ckcastOf, ckcastParts, Dafny.IMap.ofPred]

private theorem q_of_finset_get {K V : Type} [DecidableEq K] (s : Finset K)
    (f : K → V) (k : K)
    (h : k ∈ Dafny.Map.ofFinset s f) : (Dafny.Map.ofFinset s f).get k h =
      f k := by
  have := Dafny.Map.get_eq_get? (Dafny.Map.ofFinset s f) k h
  rw [Dafny.Map.get?_ofFinset, ite_eq_left ((Dafny.Map.mem_ofFinset s f k).1 h)]
      at this
  exact (Option.some.inj this).symm

private theorem q_ckcast_at (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (num : SeqNum) (h : NodeID)
    (s : Runtime.Message) (h1 : Codec.Invertible codec ∧ CkSigned crypto codec st)
    (h2 : HonestAt st.nodes h ∧ SignedCheckpoint crypto codec st h num s) :
    ∃ hm : Dafny.IMap.Mem (ckcastOf crypto codec st) num,
      ∃ hh : h ∈ Dafny.IMap.get (ckcastOf crypto codec st) num hm,
        (Dafny.IMap.get (ckcastOf crypto codec st) num hm).get h hh = s := by
  have hS : ∃ state, SignedCk crypto codec st.sched.signed h num state := ⟨s, h2.2⟩
  have hmem : h ∈ ckcastNum crypto codec st.nodes st.sched.signed num := by
    simp only [ckcastNum, Dafny.Map.mem_ofFinset, Finset.mem_filter,
        Finset.mem_range]
    exact ⟨h2.1.1, h2.1, hS⟩
  refine ⟨q_ckcast_mem codec st num, by rw [q_ckcast_get]; exact hmem, ?_⟩
  have hg : ∀ hh, (ckcastNum crypto codec st.nodes st.sched.signed num).get h hh =
      s := by
    intro hh
    unfold ckcastNum at hh ⊢
    rw [q_of_finset_get]; simp only [hS, ↓reduceDIte]
    exact h1.2.2.1 h num _ _ ⟨h2.1, Classical.choose_spec hS, h2.2⟩
  simp only [q_ckcast_get]
  exact hg _

theorem mc_verifier_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : LogManagerNetwork.State) (src : NodeID)
    (raw : Runtime.Message) (sig : Signature)
    (h1 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h2 : verifier crypto (Private.mk st.nodes st.sched.signed) src raw
        sig () = true) : EnumeratedNetwork.Envelope.mk src raw ∈ st.sched.signed := by
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq] at h2
  apply h2.2.2
  have hl : src < (EnumeratedNetwork.honestNodes st.nodes).length := by
    simpa [EnumeratedNetwork.honestNodes, Dafny.Seq.length_gen] using h1.1
  refine ⟨hl, ?_⟩
  rw [getElem!_pos _ src hl]
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  have := h1.2
  rw [getElem!_pos st.nodes src h1.1] at this
  simpa using this

theorem mc_record_decode_step (r : CheckpointCodec.Record) (E : Runtime.Message)
    (rest : List CheckpointCodec.Record)
    (h : CheckpointCodec.decodeRecords E = some rest) :
    CheckpointCodec.decodeRecords
        ([1].toByteArray ++ StreamCodec.encodeNat r.src ++
        StreamCodec.encodeNat r.raw.size ++ r.raw ++
          StreamCodec.encodeNat r.sig.size ++ r.sig ++ E) =
      some ([{ src := r.src, raw := r.raw, sig := r.sig }] ++ rest) := by
  have ha := StreamCodec.size_encodeNat_pos r.src
  have hb := StreamCodec.size_encodeNat_pos r.raw.size
  have hc := StreamCodec.size_encodeNat_pos r.sig.size
  rw [CheckpointCodec.decodeRecords]
  simp [h]
  omega

theorem records_round_trip (recs : List CheckpointCodec.Record) :
    CheckpointCodec.decodeRecords (CheckpointCodec.encodeRecords recs) =
      some recs := by
  induction recs with
  | nil =>
    rw [CheckpointCodec.encodeRecords, CheckpointCodec.decodeRecords]
    simp
  | cons r rs ih =>
    rw [CheckpointCodec.encodeRecords]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [mc_record_decode_step r _ rs ih]
    rfl

theorem agreed_from (size : NodeID) (recs : List CheckpointCodec.Record)
    (i j : Nat) (h1 : i ≤ j ∧ j < recs.length)
    (h2 : Quorum.superminority size
        (CheckpointCodec.matching recs recs[j]!.raw) = true) :
    (CheckpointCodec.agreed size recs i).isSome = true := by
  obtain ⟨hij, hj⟩ := h1
  rw [getElem!_pos recs j hj] at h2
  induction hk : j - i generalizing i with
  | zero =>
    have : i = j := by omega
    subst this
    rw [CheckpointCodec.agreed]
    have hi : ¬ i ≥ recs.length := by omega
    simp [hi, h2]
  | succ k ih =>
    rw [CheckpointCodec.agreed]
    have hi : ¬ i ≥ recs.length := by omega
    simp only [hi, ↓reduceDIte]
    split
    · rfl
    · exact ih (i + 1) (by omega) (by omega)

theorem honest_raw_canonical {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h : NodeID) (raw : Runtime.Message)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : HonestAt st.nodes h)
    (h4 : EnumeratedNetwork.Envelope.mk h raw ∈ st.sched.signed)
    (h5 : match codec.dec
        raw with | some (.rawCheckpoint _ _) => True | _ => False) :
    match codec.dec raw with
    | some (.rawCheckpoint cnum state) => raw = voteRaw codec cnum state
    | _ => True := by
  obtain ⟨n, s, hs, -⟩ := h2.signed (EnumeratedNetwork.Envelope.mk h raw)
      ⟨h4, h3.1, h3.2⟩
  simp only at hs
  rw [hs, voteRaw, decodes codec _ h1]
  rfl

noncomputable def agreeC (nodes : List (Option LogManagerImplementation.Node))
    (votes : Dafny.Map NodeID Runtime.Message) (w : NodeID) : Finset NodeID :=
  votes.keys.filter (fun v => HonestAt nodes v ∧ votes.get! v = votes.get! w)

theorem vote_agreed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (num : SeqNum)
    (recs : List CheckpointCodec.Record)
    (votes : Dafny.Map NodeID Runtime.Message) (w : NodeID)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : ∀ i : Nat, i < recs.length →
      RecordOk codec (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length num
        recs[i]!) (h4 : votes = votesOf crypto codec recs) (h5 : w ∈ votes)
    (h6 : Quorum.superminority st.nodes.length (agreeC st.nodes votes w).card =
        true) :
    (CheckpointCodec.agreed st.nodes.length recs 0).isSome = true := by
  have hK := votesOf_keys (crypto := crypto) codec recs
  subst h4
  have hsub : agreeC st.nodes (votesOf crypto codec recs) w ⊆
      CheckpointCodec.matchingVoters recs
        (voteRaw codec num (crypto.hash ((votesOf crypto codec recs).get! w))) := by
    intro v hv
    simp only [agreeC, Finset.mem_filter, Dafny.Map.mem_keys] at hv
    obtain ⟨hvm, hhon, heq⟩ := hv
    obtain ⟨i, hi, hsrc, hst⟩ := hK.2 v hvm
    obtain ⟨-, hdec, hver⟩ := h3 i hi
    rw [hsrc] at hver
    have hsig := mc_verifier_signed crypto st v _ _ hhon hver
    have hc := honest_raw_canonical crypto (addr := addr) codec cparams st v recs[i]!.raw
      h1 h2 hhon hsig (by split at hdec <;> simp_all)
    split at hdec
    case h_2 => exact hdec.elim
    rename_i cnum state hd
    rw [hd] at hc
    simp only at hc
    have hs : LogManagerImplementation.stateOf codec recs[i]!.raw = state := by
      simp only [LogManagerImplementation.stateOf, hd]
    have hg : crypto.hash (crypto.unhash state) = state := by
      obtain ⟨n', s', hs', -⟩ := h2.signed
        (EnumeratedNetwork.Envelope.mk v recs[i]!.raw) ⟨hsig, hhon.1, hhon.2⟩
      simp only at hs'
      rw [hs', voteRaw, decodes codec _ h1] at hd
      simp only [Option.some.injEq,
        LogManagerAPI.Message.rawCheckpoint.injEq] at hd
      rw [← hd.2, crypto.unhash_hash]
    simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨i, ⟨hi, ?_⟩, hsrc⟩
    rw [hc, ← heq, hst, hs, hg, hdec]
  have hcard := Finset.card_le_card hsub
  have hM : Quorum.superminority st.nodes.length (CheckpointCodec.matching recs
      (voteRaw codec num (crypto.hash ((votesOf crypto codec recs).get! w)))) = true := by
    simp only [Quorum.superminority, decide_eq_true_eq,
        CheckpointCodec.matching] at h6 ⊢
    apply decide_eq_true
    omega
  have hne : (CheckpointCodec.matchingVoters recs
      (voteRaw codec num (crypto.hash ((votesOf crypto codec recs).get! w)))).Nonempty := by
    rw [← Finset.card_pos]
    simp only [Quorum.superminority, CheckpointCodec.matching] at hM
    have := of_decide_eq_true hM
    omega
  obtain ⟨x, hx⟩ := hne
  simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
    Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨j, ⟨hj, hjr⟩, -⟩ := hx
  exact agreed_from st.nodes.length recs 0 j ⟨Nat.zero_le _, hj⟩
      (by rw [hjr]; exact hM)

theorem agreed_some (size : NodeID) (recs : List CheckpointCodec.Record)
    (i : Nat) (h : (CheckpointCodec.agreed size recs i).isSome = true) :
    ∃ j : Nat, i ≤ j ∧ j < recs.length ∧
      (CheckpointCodec.agreed size recs i).get! = recs[j]!.raw ∧
      Quorum.superminority size (CheckpointCodec.matching recs recs[j]!.raw) =
        true := by
  induction hk : recs.length - i generalizing i with
  | zero =>
    rw [CheckpointCodec.agreed] at h
    have hi : i ≥ recs.length := by omega
    simp [hi] at h
  | succ k ih =>
    have hi : ¬ i ≥ recs.length := by omega
    by_cases hs : Quorum.superminority size
        (CheckpointCodec.matching recs (recs[i]'(by omega)).raw) = true
    · refine ⟨i, le_refl _, by omega, ?_⟩
      rw [getElem!_pos recs i (by omega)]
      refine ⟨?_, hs⟩
      rw [CheckpointCodec.agreed]
      simp [hi, hs]
    · have he : CheckpointCodec.agreed size recs i =
          CheckpointCodec.agreed size recs (i + 1) := by
        rw [CheckpointCodec.agreed]
        simp [hi, hs]
      rw [he] at h ⊢
      obtain ⟨j, j1, j2, j3⟩ := ih (i + 1) h (by omega)
      exact ⟨j, by omega, j2, j3⟩

def setPart (n : Nat) (S : Finset Nat) : Partition.T :=
  Dafny.Seq.gen n (fun i : Fin n => decide (i.val ∈ S))

theorem count_setPart (n : Nat) (S : Finset Nat) (h : ∀ x, x ∈ S → x < n) :
    Partition.count (setPart n S) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty]
    by_contra hc
    obtain ⟨i, hi, hv⟩ := (Partition.count1 (setPart n ∅)).1 (by omega)
    simp [setPart, Dafny.Seq.gen] at hv
  | insert x S' hx ih =>
    have hxn : x < n := h x (Finset.mem_insert_self _ _)
    have ih' := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hlen : (setPart n S').length = n := by simp [setPart, Dafny.Seq.gen]
    have heq : setPart n (insert x S') = (setPart n S').set x true := by
      apply List.ext_getElem
      · simp [setPart, Dafny.Seq.gen]
      · intro j h1 h2
        simp only [setPart, Dafny.Seq.gen, List.getElem_ofFn, List.getElem_set]
        by_cases hj : x = j
        · subst hj; simp
        · simp [hj, Finset.mem_insert, Ne.symm hj]
    have hs := (Partition.set_ (setPart n S') x).1 (by omega)
      (by simp [setPart, Dafny.Seq.gen, hx])
    rw [heq, ← hs, ih', Finset.card_insert_of_notMem hx]

theorem honest_among {N : Type} (nodes : List (Option N)) (S : Finset Nat)
    (h1 : ∀ x, x ∈ S → x < nodes.length)
    (h2 : Quorum.superminority nodes.length S.card = true)
    (h3 : Quorum.supermajority nodes.length
      (Partition.count (AbstractCore.seqHonest nodes)) = true) :
    ∃ h, h ∈ S ∧ nodes[h]!.isSome = true := by
  let H := (Finset.range nodes.length).filter (fun i => nodes[i]!.isSome = true)
  have hH : AbstractCore.seqHonest nodes = setPart nodes.length H := by
    apply List.ext_getElem
    · simp [AbstractCore.seqHonest, EnumeratedNetwork.honestNodes,
          setPart, Dafny.Seq.gen]
    · intro j h1 h2
      have hj : j < nodes.length := by simpa [setPart, Dafny.Seq.gen] using h2
      simp [AbstractCore.seqHonest, EnumeratedNetwork.honestNodes, setPart,
          Dafny.Seq.gen, H, List.getElem_map]
  have hc := count_setPart nodes.length H
      (fun x hx => by simpa [H] using (Finset.mem_filter.1 hx).1)
  rw [hH, hc] at h3
  by_contra hno
  push Not at hno
  have hsub : S ⊆ Finset.range nodes.length \ H := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_range, H,
        Finset.mem_filter, not_and]
    exact ⟨h1 x hx, fun _ => by simpa using hno x hx⟩
  have hcard := Finset.card_le_card hsub
  have hHsub : H ⊆ Finset.range nodes.length := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hHsub, Finset.card_range] at hcard
  have hHn : H.card ≤ nodes.length := by
    have := Finset.card_le_card hHsub
    rwa [Finset.card_range] at this
  simp only [Quorum.superminority, Quorum.supermajority] at h2 h3
  have a := of_decide_eq_true h2
  have b := of_decide_eq_true h3
  omega

theorem signed_raw_is_cast {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h : NodeID) (raw : Runtime.Message)
    (sig : Signature) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) (h3 : HonestAt st.nodes h)
    (h4 : match codec.dec
        raw with | some (.rawCheckpoint _ _) => True | _ => False)
    (h5 : verifier crypto (Private.mk st.nodes st.sched.signed) h raw
        sig () = true) :
    match codec.dec raw with
    | some (.rawCheckpoint cnum state) =>
      (∃ hm : Dafny.IMap.Mem (ckcastOf crypto codec st) cnum,
        ∃ hh : h ∈ Dafny.IMap.get (ckcastOf crypto codec st) cnum hm,
          (Dafny.IMap.get (ckcastOf crypto codec st) cnum hm).get h hh =
            crypto.unhash state) ∧
      state = crypto.hash (crypto.unhash state) ∧
      LogManagerImplementation.stateOf codec raw = state
    | _ => True := by
  have hsig := mc_verifier_signed crypto st h raw sig h3 h5
  obtain ⟨n, s, hs, -⟩ := h2.signed (EnumeratedNetwork.Envelope.mk h raw)
    ⟨hsig, h3.1, h3.2⟩
  simp only at hs
  subst hs
  have hS : SignedCheckpoint crypto codec st h n s := hsig
  have hC := q_ckcast_at codec st n h s ⟨h1, (h2.pend h1).2.1⟩ ⟨h3, hS⟩
  simp only [voteRaw, decodes codec _ h1]
  refine ⟨by rw [crypto.unhash_hash]; exact hC, by rw [crypto.unhash_hash], ?_⟩
  simp only [LogManagerImplementation.stateOf, decodes codec _ h1]

theorem ckcheckSecure_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) :
    AbstractLogManager.CkcheckSecure (privateCall crypto codec)
    (aState crypto codec cparams st) := by
  refine (AbstractLogManager.ckcheckSecure_iff _ _).2 ?_
  intro num cert state hc
  have hA := a_nodeAt (crypto := crypto) codec cparams st
  have hck : (aState crypto codec cparams st).extra.ckcast = ckcastOf crypto codec st := rfl
  rw [hck]
  by_cases h0 : num = 0
  · have hc' : checkStableOf codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length num cert = some state := by
      rw [← checkStable_is]
      have hc0 := hc
      change ckCheck crypto codec _ num cert = some state at hc0
      unfold ckCheck at hc0
      rw [if_pos h0] at hc0
      exact hc0
    unfold checkStableOf at hc'
    simp only [h0, ↓reduceIte] at hc' ⊢
    split_ifs at hc' with hcert
    simp only [Option.some.injEq] at hc'
    exact ⟨hcert, hc'.symm⟩
  have hc' : checkStableOf codec
      (verifier crypto (Private.mk st.nodes st.sched.signed))
      st.nodes.length num cert = some (crypto.hash state) := by
    rw [← checkStable_is]
    exact (ckCheck_iff crypto codec _ (Nat.pos_of_ne_zero h0)).1 hc
  unfold checkStableOf at hc'
  simp only [h0, ↓reduceIte] at hc' ⊢
  rcases hd :
      CheckpointCodec.decodeRecords cert with _ | recs <;> rw [hd] at hc'
  · simp at hc'
  simp only at hc'
  split_ifs at hc' with hsm hok
  simp only [Option.some.injEq] at hc'
  obtain ⟨hag, hall⟩ := hok
  obtain ⟨j, -, hj, hjr, hjm⟩ := agreed_some st.nodes.length recs 0 hag
  have hmem : ∀ x, x ∈ CheckpointCodec.matchingVoters recs recs[j]!.raw →
      ∃ i, i < recs.length ∧ recs[i]!.raw = recs[j]!.raw ∧
        recs[i]!.src = x := by
    intro x hx
    simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, hr⟩, hs⟩ := hx
    exact ⟨i, hi, hr, hs⟩
  obtain ⟨hh, hhS, hhs⟩ :=
    honest_among st.nodes (CheckpointCodec.matchingVoters recs recs[j]!.raw)
    (fun x hx => by
      obtain ⟨i, hi, -, hs⟩ := hmem x hx
      rw [← hs]; exact (hall i hi).1)
    hjm h2.quorum
  obtain ⟨i, hi, hir, his⟩ := hmem hh hhS
  obtain ⟨hlt, hdec, hver⟩ := hall i hi
  rw [his] at hlt hver
  split at hdec
  case h_2 => exact hdec.elim
  rename_i cnum s hdi
  have hC := signed_raw_is_cast crypto (addr := addr) codec cparams st hh recs[i]!.raw
    recs[i]!.sig h1 h2 ⟨hlt, hhs⟩ (by rw [hdi]; trivial) hver
  rw [hdi] at hC
  obtain ⟨⟨hm, hh2, hget⟩, -, hst⟩ := hC
  subst hdec
  refine ⟨hm,
      hh, by rw [(hA hh).1]; exact hlt, by
              rw [(hA hh).2.1 hlt]; exact hhs, hh2, ?_⟩
  rw [hget, ← hst, hir, ← hjr, hc', crypto.unhash_hash]

theorem valid_digest_genuine {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) {num : SeqNum}
    {cert d : Runtime.Message} (hn : 0 < num)
    (h : LogManagerImplementation.checkStable codec
      (verifier crypto (Private.mk st.nodes st.sched.signed))
      st.nodes.length num cert () = some d) :
    crypto.hash (crypto.unhash d) = d := by
  rw [checkStable_is] at h
  unfold checkStableOf at h
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte] at h
  rcases hd : CheckpointCodec.decodeRecords cert with _ | recs <;> rw [hd] at h
  · simp at h
  simp only at h
  split_ifs at h with hsm hok
  simp only [Option.some.injEq] at h
  obtain ⟨hag, hall⟩ := hok
  obtain ⟨j, -, hj, hjr, hjm⟩ := agreed_some st.nodes.length recs 0 hag
  have hmem : ∀ x, x ∈ CheckpointCodec.matchingVoters recs recs[j]!.raw →
      ∃ i, i < recs.length ∧ recs[i]!.raw = recs[j]!.raw ∧
        recs[i]!.src = x := by
    intro x hx
    simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, hr⟩, hs⟩ := hx
    exact ⟨i, hi, hr, hs⟩
  obtain ⟨hh, hhS, hhs⟩ :=
    honest_among st.nodes (CheckpointCodec.matchingVoters recs recs[j]!.raw)
    (fun x hx => by
      obtain ⟨i, hi, -, hs⟩ := hmem x hx
      rw [← hs]; exact (hall i hi).1)
    hjm h2.quorum
  obtain ⟨i, hi, hir, his⟩ := hmem hh hhS
  obtain ⟨hlt, hdec, hver⟩ := hall i hi
  rw [his] at hlt hver
  split at hdec
  case h_2 => exact hdec.elim
  rename_i cnum s hdi
  have hC := signed_raw_is_cast crypto (addr := addr) codec cparams st hh recs[i]!.raw
    recs[i]!.sig h1 h2 ⟨hlt, hhs⟩ (by rw [hdi]; trivial) hver
  rw [hdi] at hC
  obtain ⟨-, hgen, hst⟩ := hC
  rw [← h, hjr, ← hir, hst]
  exact hgen.symm

theorem ckcheckVoters_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) :
    AbstractLogManager.CkcheckVoters (privateCall crypto codec)
    (aState crypto codec cparams st) := by
  intro num cert v hn hc
  have hA := a_nodeAt (crypto := crypto) codec cparams st
  have hck : (aState crypto codec cparams st).extra.ckcast = ckcastOf crypto codec st := rfl
  rw [hck]
  have hc' : LogManagerImplementation.checkStable codec
      (verifier crypto (Private.mk st.nodes st.sched.signed))
      st.nodes.length num cert () = some (crypto.hash v) :=
    (ckCheck_iff crypto codec _ hn).1 hc
  have hcs : (LogManagerImplementation.checkStable codec
      (verifier crypto (Private.mk st.nodes st.sched.signed))
      st.nodes.length num cert ()).isSome = true := by rw [hc']; rfl
  rcases hd : CheckpointCodec.decodeRecords cert with _ | recs
  · rw [checkStable_is] at hc'
    unfold checkStableOf at hc'
    simp [Nat.pos_iff_ne_zero.mp hn, hd] at hc'
  have hR := checkStable_records codec _ _ num cert recs hn hd hcs
  have hcv : AbstractLogManager.certVoters cert = CheckpointCodec.voters recs := by
    simp [AbstractLogManager.certVoters, hd]
  rw [hcv]
  have hhon : ∀ x, (∃ node, HonestNode (aState crypto codec cparams st).nodes x node) ↔
      (x < st.nodes.length ∧ st.nodes[x]!.isSome = true) := by
    intro x
    rw [honestNode_iff_guard, mc_a_nodes_length]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨hx, by rw [← (hA x).2.1 hx]; exact hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨hx, by rw [(hA x).2.1 hx]; exact hs⟩
  have hcast : ∀ h ∈ CheckpointCodec.voters recs, h < st.nodes.length ∧
      st.nodes[h]!.isSome = true →
      ∃ hm : Dafny.IMap.Mem (ckcastOf crypto codec st) num,
        h ∈ Dafny.IMap.get (ckcastOf crypto codec st) num hm := by
    intro h hv hh
    simp only [CheckpointCodec.voters, Dafny.Set.mem_ofFn] at hv
    obtain ⟨i, hi, hsrc⟩ := hv
    obtain ⟨-, hdec, hver⟩ := hR.2.2 i hi
    rw [hsrc] at hver
    split at hdec
    case h_2 => exact hdec.elim
    rename_i cnum s hdi
    have hC := signed_raw_is_cast crypto (addr := addr) codec cparams st h recs[i]!.raw
      recs[i]!.sig h1 h2 hh (by rw [hdi]; trivial) hver
    rw [hdi] at hC
    obtain ⟨⟨hm, hh2, -⟩, -, -⟩ := hC
    subst hdec
    exact ⟨hm, hh2⟩
  refine ⟨?_, fun h hv hh => hcast h hv ((hhon h).1 hh)⟩
  obtain ⟨j, -, hj, hjr, hjm⟩ := agreed_some st.nodes.length recs 0 hR.2.1
  have hmem : ∀ x, x ∈ CheckpointCodec.matchingVoters recs recs[j]!.raw →
      ∃ i, i < recs.length ∧ recs[i]!.src = x := by
    intro x hx
    simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, -⟩, hs⟩ := hx
    exact ⟨i, hi, hs⟩
  obtain ⟨hh, hhS, hhs⟩ :=
    honest_among st.nodes (CheckpointCodec.matchingVoters recs recs[j]!.raw)
    (fun x hx => by
      obtain ⟨i, hi, hs⟩ := hmem x hx
      rw [← hs]; exact (hR.2.2 i hi).1)
    hjm h2.quorum
  obtain ⟨i, hi, his⟩ := hmem hh hhS
  have hlt : hh < st.nodes.length := by rw [← his]; exact (hR.2.2 i hi).1
  refine ⟨hh, ?_, (hhon hh).2 ⟨hlt, hhs⟩⟩
  simp only [CheckpointCodec.voters, Dafny.Set.mem_ofFn]
  exact ⟨i, hi, his⟩

theorem signed_raw_nonempty {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h : NodeID) (raw : Runtime.Message)
    (sig : Signature) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) (h3 : HonestAt st.nodes h)
    (h5 : verifier crypto (Private.mk st.nodes st.sched.signed) h raw
        sig () = true) :
    match codec.dec raw with
    | some (.rawCheckpoint _ state) => crypto.unhash state ≠ ByteArray.empty
    | _ => True := by
  have hsig := mc_verifier_signed crypto st h raw sig h3 h5
  obtain ⟨n, s, hs, hne⟩ := h2.signed (EnumeratedNetwork.Envelope.mk h raw)
    ⟨hsig, h3.1, h3.2⟩
  simp only at hs
  subst hs
  simp only [voteRaw, decodes codec _ h1, crypto.unhash_hash]
  exact hne

theorem valid_digest_nonempty {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) {num : SeqNum}
    {cert : Runtime.Message} {v : Runtime.Message} (hn : 0 < num)
    (h : LogManagerImplementation.checkStable codec
      (verifier crypto (Private.mk st.nodes st.sched.signed))
      st.nodes.length num cert () = some (crypto.hash v)) :
    v ≠ ByteArray.empty := by
  rw [checkStable_is] at h
  unfold checkStableOf at h
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte] at h
  rcases hd : CheckpointCodec.decodeRecords cert with _ | recs <;> rw [hd] at h
  · simp at h
  simp only at h
  split_ifs at h with hsm hok
  simp only [Option.some.injEq] at h
  obtain ⟨hag, hall⟩ := hok
  obtain ⟨j, -, hj, hjr, hjm⟩ := agreed_some st.nodes.length recs 0 hag
  have hmem : ∀ x, x ∈ CheckpointCodec.matchingVoters recs recs[j]!.raw →
      ∃ i, i < recs.length ∧ recs[i]!.raw = recs[j]!.raw ∧
        recs[i]!.src = x := by
    intro x hx
    simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, hr⟩, hs⟩ := hx
    exact ⟨i, hi, hr, hs⟩
  obtain ⟨hh, hhS, hhs⟩ :=
    honest_among st.nodes (CheckpointCodec.matchingVoters recs recs[j]!.raw)
    (fun x hx => by
      obtain ⟨i, hi, -, hs⟩ := hmem x hx
      rw [← hs]; exact (hall i hi).1)
    hjm h2.quorum
  obtain ⟨i, hi, hir, his⟩ := hmem hh hhS
  obtain ⟨hlt, hdec, hver⟩ := hall i hi
  rw [his] at hlt hver
  split at hdec
  case h_2 => exact hdec.elim
  rename_i cnum s hdi
  have hC := signed_raw_nonempty crypto (addr := addr) codec cparams st hh
    recs[i]!.raw recs[i]!.sig h1 h2 ⟨hlt, hhs⟩ hver
  rw [hdi] at hC
  have hst : LogManagerImplementation.stateOf codec recs[i]!.raw = s := by
    simp only [LogManagerImplementation.stateOf, hdi]
  have hv : crypto.hash v = s := by rw [← h, hjr, ← hir, hst]
  rw [← hv] at hC
  simpa only [crypto.unhash_hash] using hC

theorem mc_ckVote_shape {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (msg : Runtime.Message) (sigs : List Signature)
    (v : NodeID × SeqNum × Runtime.Message)
    (h : ckVote crypto codec priv msg sigs = some v) :
    ∃ voter craw cnum state,
      codec.dec msg = some (.checkpoint voter craw) ∧ sigs.length = 1 ∧
      codec.dec craw = some (.rawCheckpoint cnum state) ∧
      verifier crypto priv voter craw sigs[0]! () = true ∧
        v = (voter, cnum, crypto.unhash state) := by
  unfold ckVote at h
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i voter craw hm
  split_ifs at h with hl hver
  · split at h
    case h_2 => simp at h
    rename_i cnum state hr
    simp only [Option.some.injEq] at h
    exact ⟨voter, craw, cnum, state, hm, hl, hr, hver, h.symm⟩
  · split at h <;> simp at h

theorem ckvoteAuthentic_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractLogManager.CkvoteAuthentic (privateCall crypto codec)
      (aState crypto codec cparams st)
      (interpretNodeHelper crypto codec st.nodes[id]!.get!) := by
  have hA := a_nodeAt (crypto := crypto) codec cparams st
  have hck : (aState crypto codec cparams st).extra.ckcast = ckcastOf crypto codec st := rfl
  rw [AbstractLogManager.ckvoteAuthentic_iff, hck]
  constructor
  · intro msg sigs hs
    have hv :
        (privateCall crypto codec).ckvote (aState crypto codec cparams st).extra.priv
        msg sigs =
        ckVote crypto codec (Private.mk st.nodes st.sched.signed) msg sigs :=
          rfl
    rw [hv] at hs ⊢
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨voter, craw, cnum, state, -, -, hr, hver, rfl⟩ :=
      mc_ckVote_shape crypto codec _ msg sigs v0 hv0
    rw [hv0, Option.get!_some]
    intro v hon
    simp only [v] at hon ⊢
    rw [(hA voter).1] at hon
    have hon' : HonestAt st.nodes voter :=
        ⟨hon.1, by rw [← (hA voter).2.1 hon.1]; exact hon.2⟩
    have hC :=
      signed_raw_is_cast crypto (addr := addr) codec cparams st voter craw sigs[0]! h1 h2 hon'
      (by rw [hr]; trivial) hver
    rw [hr] at hC
    exact hC.1
  · intro num h hn hh hon
    have hon' : HonestAt st.nodes h := ⟨by rw [← (hA h).1]; exact hon.1,
      by rw [← (hA h).2.1 (by rw [← (hA h).1]; exact hon.1)]; exact hon.2⟩
    have hn' : num ∈ st.nodes[id]!.get!.ckvotes := by
      simpa [interpretNodeHelper] using hn
    have hg :
        (interpretNodeHelper crypto codec st.nodes[id]!.get!).ckvotes.get num hn =
        votesOf crypto codec (st.nodes[id]!.get!.ckvotes.get! num) := by
      have e1 := Dafny.Map.get_eq_get? _ _ hn
      simp only [interpretNodeHelper, Dafny.Map.get?_mapValues] at e1
      simp only [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hn', Option.map_some,
        Option.some.injEq] at e1 ⊢
      exact e1.symm
    have hh' : h ∈ votesOf crypto codec (st.nodes[id]!.get!.ckvotes.get! num) := by
      rw [← hg]; exact hh
    have hgv :
        ((interpretNodeHelper crypto codec st.nodes[id]!.get!).ckvotes.get num hn).get
        h hh =
        (votesOf crypto codec (st.nodes[id]!.get!.ckvotes.get! num)).get! h := by
      have e : ∀ {V : Type} [Inhabited V] (m : Dafny.Map NodeID V)
          k (hk : k ∈ m), m.get k hk = m.get! k := by
        intro V _ m k hk
        simp [Dafny.Map.get!, Dafny.Map.get_eq_get? m k hk]
      rw [e, hg]
    rw [hgv]
    obtain ⟨i, hi, hsrc, hst⟩ :=
        (votesOf_keys (crypto := crypto) codec (st.nodes[id]!.get!.ckvotes.get! num)).2 h hh'
    have hauth := (h2.ck id h3).1 num i ⟨hn', hi⟩
    obtain ⟨-, hdec, hver⟩ := hauth
    rw [hsrc] at hver
    split at hdec
    case h_2 => exact hdec.elim
    rename_i cnum s hdi
    have hC := signed_raw_is_cast crypto (addr := addr) codec cparams st h _ _ h1 h2 hon'
        (by rw [hdi]; trivial) hver
    rw [hdi] at hC
    obtain ⟨⟨hm, hh2, hget⟩, -, hS⟩ := hC
    subst hdec
    exact ⟨hm, hh2, by rw [hget, hst, hS]⟩

theorem mc_countedVote_shape
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (verify : Verifier) (evt : Event)
    (num : SeqNum) (rec_ : CheckpointCodec.Record) (ok : Future)
    (h : LogManagerImplementation.countedVote codec node verify evt =
        some (num, rec_, ok)) :
    ∃ emsg esigs voter craw s, evt = .message emsg esigs ∧ esigs.length = 1 ∧
      codec.dec emsg = some (.checkpoint voter craw) ∧
        voter < node.params.size ∧
      codec.dec craw = some (.rawCheckpoint num s) ∧
      node.ledger.low < num ∧ num ≤ node.ledger.low + node.params.window ∧
      node.params.period > 0 ∧ num % node.params.period = 0 ∧
      voter ∉ CheckpointCodec.voters
        (LogManagerImplementation.records node num) ∧
      rec_ = { src := voter, raw := craw, sig := esigs[0]! } ∧
      ok = verify voter craw esigs[0]! := by
  unfold LogManagerImplementation.countedVote at h
  split at h
  case h_2 => simp at h
  rename_i emsg esigs
  split_ifs at h with hl
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i voter craw hm
  split_ifs at h with hv
  split at h
  case h_2 => simp at h
  rename_i cnum s hr
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  refine ⟨emsg, esigs, voter, craw, s, rfl, by omega, hm,
                                                Nat.lt_of_not_le hv, hr,
    Nat.lt_of_not_le c1, Nat.le_of_not_lt c2, Nat.pos_of_ne_zero c3,
                                                not_not.1 c4, c5, rfl, rfl⟩

theorem mc_recs_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (node : LogManagerImplementation.Node)
    (num : SeqNum) (rec_ : CheckpointCodec.Record)
    (hsize : node.params.size = st.nodes.length)
    (hck : CkAuthAt crypto codec (Private.mk st.nodes st.sched.signed) node)
    (hsrc : rec_.src < node.params.size)
    (hdec : match codec.dec rec_.raw with
      | some (.rawCheckpoint cnum _) => cnum = num
      | _ => False)
    (hver : verifier crypto (Private.mk st.nodes st.sched.signed) rec_.src
      rec_.raw rec_.sig () = true) :
    ∀ i :
      Nat, i < (LogManagerImplementation.records node num ++ [rec_]).length →
      RecordOk codec (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length num
        (LogManagerImplementation.records node num ++ [rec_])[i]! := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < (LogManagerImplementation.records node num).length
  · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hlt]
    have hin : num ∈ node.ckvotes := by
      by_contra hn
      simp [LogManagerImplementation.records, hn] at hlt
    have hR : LogManagerImplementation.records node num =
        node.ckvotes.get! num := by
      simp [LogManagerImplementation.records, hin, Dafny.Map.get!,
          Dafny.Map.get_eq_get? _ _ hin]
    have hlt' : i < (node.ckvotes.get! num).length := by rw [← hR]; exact hlt
    have := hck.1 num i ⟨hin, hlt'⟩
    rw [← hsize, List.getElem_of_eq hR hlt]
    rw [getElem!_pos _ i hlt'] at this
    exact this
  · have hi' :
        i = (LogManagerImplementation.records node num).length := by omega
    subst hi'
    rw [getElem!_pos _ _ (by simp), List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hsize ▸ hsrc, hdec, hver⟩

theorem mc_resolve_hash (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher) (node : LogManagerImplementation.Node)
    (num : SeqNum) (d st : Runtime.Message) (hl : node.ledger.low < num)
    (hsd : SdigsOk hash node)
    (h : LogManagerImplementation.resolveState codec hash node num d =
      some st) : hash st = d := by
  rw [resolveState_eq codec hsd] at h
  unfold resolveStateH at h
  rw [beq_false_of_ne (Nat.ne_of_gt hl), Bool.false_and,
    if_neg Bool.false_ne_true] at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hh
      simp only [Option.some.injEq] at h
      subst h
      exact beq_iff_eq.1 hh
    · cases h
  · cases h

theorem mc_nowStable_vote_is {LazySig : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input : NodeRuntime.QueryInput LazySig)
    (num : SeqNum) (rec_ : CheckpointCodec.Record)
    (ok : Future) (hv : LogManagerImplementation.countedVote codec node
      input.sys.verify input.evt = some (num, rec_, ok)) :
    LogManagerImplementation.nowStableHelper codec node input () =
      if ok () && Quorum.supermajority node.params.size (CheckpointCodec.voters
              (LogManagerImplementation.records node num ++ [rec_])).card &&
          (CheckpointCodec.agreed node.params.size
            (LogManagerImplementation.records node num ++ [rec_])
              0).isSome then
        (LogManagerImplementation.resolveState codec input.sys.hash node num
          (LogManagerImplementation.stateOf codec
            (CheckpointCodec.agreed node.params.size
            (LogManagerImplementation.records node num ++ [rec_]) 0).get!)).map
          (fun st => (num, CheckpointCodec.encodeRecords
            (LogManagerImplementation.records node num ++ [rec_]), st))
      else none := by
  unfold LogManagerImplementation.nowStableHelper
  simp only [hv]
  split
  · cases LogManagerImplementation.resolveState codec input.sys.hash node num
      (LogManagerImplementation.stateOf codec
        (CheckpointCodec.agreed node.params.size
          (LogManagerImplementation.records node num ++ [rec_]) 0).get!) <;> rfl
  · rfl

theorem mc_nowStable_some {LazySig : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input : NodeRuntime.QueryInput LazySig)
    (r : SeqNum × Runtime.Message × Runtime.Message)
    (hv : LogManagerImplementation.countedVote codec node input.sys.verify
        input.evt = none)
    (h : LogManagerImplementation.nowStableHelper codec node
        input () = some r) :
    ∃ emsg sigs payload state, input.evt = .message emsg sigs ∧
      codec.dec emsg = some (.stable r.1 payload) ∧
      RuntimeLibrary.unpackPair payload = some (r.2.1, state) ∧
      r.1 > node.ledger.low ∧
      ∃ d, LogManagerImplementation.checkStable codec input.sys.verify
        node.params.size r.1 r.2.1 () = some d ∧
      ((state.size ≠ 0 ∧ r.2.2 = state ∧ input.sys.hash state = d) ∨
        (state.size = 0 ∧ LogManagerImplementation.resolveState codec
          input.sys.hash node r.1 d = some r.2.2)) := by
  unfold LogManagerImplementation.nowStableHelper at h
  simp only [hv] at h
  rcases he : input.evt with _ | _ | ⟨emsg, sigs⟩ <;> simp only [he] at h
  · simp [RuntimeLibrary.futureNone] at h
  · simp [RuntimeLibrary.futureNone] at h
  rcases hd : codec.dec emsg with _ | ⟨_ | _ | _ | _ | ⟨snum, payload⟩⟩ <;>
    simp only [hd] at h <;> try (simp [RuntimeLibrary.futureNone] at h; done)
  by_cases hl : snum > node.ledger.low
  · simp only [hl, ↓reduceIte] at h
    rcases hu : RuntimeLibrary.unpackPair payload with _ | ⟨scert, state⟩ <;>
      simp only [hu] at h
    · simp [RuntimeLibrary.futureNone] at h
    rcases hc : LogManagerImplementation.checkStable codec input.sys.verify
        node.params.size snum scert () with _ | d <;> simp only [hc] at h
    · simp at h
    by_cases hz : state.size = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨emsg, sigs, payload, state, rfl, hd, hu, hl, d, hc, Or.inr ⟨hz, hst⟩⟩
    · have hz' : (state.size == 0) = false := by simpa using hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hh
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨emsg, sigs, payload, state, rfl, hd, hu, hl, d, hc,
        Or.inl ⟨hz, rfl, by simpa using hh⟩⟩
  · simp [hl, RuntimeLibrary.futureNone] at h

theorem mc_nowStable_stable {LazySig : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (input : NodeRuntime.QueryInput LazySig)
    (emsg : Runtime.Message) (sigs : List Signature)
    (snum : SeqNum) (payload scert state d : Runtime.Message)
    (hv : LogManagerImplementation.countedVote codec node input.sys.verify
        input.evt = none) (he : input.evt = .message emsg sigs)
    (hd : codec.dec emsg = some (.stable snum payload))
    (hu : RuntimeLibrary.unpackPair payload = some (scert, state))
    (hl : snum > node.ledger.low)
    (hc : LogManagerImplementation.checkStable codec input.sys.verify
      node.params.size snum scert () = some d)
    (hs : (state.size ≠ 0 ∧ input.sys.hash state = d) ∨
      (state.size = 0 ∧ (LogManagerImplementation.resolveState codec
        input.sys.hash node snum d).isSome = true)) :
    (LogManagerImplementation.nowStableHelper codec node input ()).isSome =
      true ∧
    (LogManagerImplementation.nowStableHelper codec node input ()).get!.1 =
      snum := by
  unfold LogManagerImplementation.nowStableHelper
  simp only [hv]
  simp only [he, hd, hl, ↓reduceIte, hu, hc]
  rcases hs with ⟨hz, hh⟩ | ⟨hz, hr⟩
  · have hz' : (state.size == 0) = false := by simpa using hz
    simp [hz', hh]
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hr
    simp [hz, hst]

theorem nowStable_vote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID)
    (input : NodeRuntime.QueryInput LazySignature)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h8 : input.sys.hash = crypto.hash) :
    let pcall := privateCall crypto codec
    let ast := aState crypto codec cparams st
    let node := interpretNodeHelper crypto codec st.nodes[id]!.get!
    let nowStable := LogManagerImplementation.nowStableHelper codec
      st.nodes[id]!.get! input ()
    let cv := AbstractLogManager.countedVote pcall ast.extra.priv
      ast.extra.params ast.nodes.length node input.evt
    cv.isSome = true →
      let votes := (AbstractLogManager.votes node cv.get!.2.1).insert
        cv.get!.1 cv.get!.2.2
      Quorum.supermajority ast.nodes.length votes.keys.card = true ∧
      (∃ w, w ∈ votes ∧ Quorum.superminority ast.nodes.length
          (AbstractLogManager.agreeing ast votes w).card = true) ∧
      (∀ v, v ∈ votes.keys → (∃ n, HonestNode ast.nodes v n) →
        ∃ hs : cv.get!.2.1 ∈ node.snaps,
          node.snaps.get cv.get!.2.1 hs = votes.get! v) →
      nowStable.isSome = true ∧ nowStable.get!.1 ≥ cv.get!.2.1 := by
  intro pcall ast node nowStable cv hcv votes hq
  obtain ⟨hsm, ⟨w, hw, hagr⟩, hheld⟩ := hq
  have hinv := h2.nodes id h3
  have hsize := hinv.size
  have hper := hinv.period
  have hwin := hinv.window
  have hck := h2.ck id h3
  have hA := a_nodeAt (crypto := crypto) codec cparams st
  have hlen : ast.nodes.length = st.nodes.length := (hA 0).1
  have hcv' := hcv
  simp only [cv, AbstractLogManager.countedVote] at hcv'
  split at hcv'
  case h_2 => simp at hcv'
  rename_i msg sigs he
  have hcvIs : cv = (if ((pcall.ckvote ast.extra.priv msg sigs).isSome = true ∧
      (pcall.ckvote ast.extra.priv msg sigs).get!.1 < ast.nodes.length ∧
      node.ledger.low < (pcall.ckvote ast.extra.priv msg sigs).get!.2.1 ∧
      (pcall.ckvote ast.extra.priv msg sigs).get!.2.1 ≤ node.ledger.low +
        ast.extra.params.window ∧
      ast.extra.params.period > 0 ∧
      (pcall.ckvote ast.extra.priv msg sigs).get!.2.1 %
        ast.extra.params.period = 0 ∧
      (pcall.ckvote ast.extra.priv msg sigs).get!.1 ∉
        AbstractLogManager.votes node
          (pcall.ckvote ast.extra.priv msg sigs).get!.2.1)
      then pcall.ckvote ast.extra.priv msg sigs else none) := by
    simp only [cv, AbstractLogManager.countedVote, he]
  split_ifs at hcvIs with hc
  swap
  · rw [hcvIs] at hcv; simp at hcv
  obtain ⟨hsome, hvlt, hlo, hhi, hp0, hmod, hnot⟩ := hc
  have hckv : pcall.ckvote ast.extra.priv msg sigs =
      ckVote crypto codec (Private.mk st.nodes st.sched.signed) msg sigs := rfl
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hsome
  rw [hckv] at hv0
  obtain ⟨voter, craw, num, state, hm, hl, hr, hver, rfl⟩ :=
    mc_ckVote_shape crypto codec _ msg sigs v0 hv0
  rw [hckv, hv0] at hcvIs
  simp only [hckv, hv0, Option.get!_some] at hvlt hlo hhi hmod hnot
  have hcvv : cv.get! = (voter, num, crypto.unhash state) := by simp [hcvIs]
  simp only [votes, hcvv] at hsm hw hagr hheld ⊢
  have hparams : ast.extra.params = interpretParams st.nodes := rfl
  have hnl : node.ledger = st.nodes[id]!.get!.ledger := rfl
  have hVA := votes_at (crypto := crypto) codec st.nodes[id]!.get! num
  have hVnode : AbstractLogManager.votes node num = votesOf crypto codec
        (LogManagerImplementation.records st.nodes[id]!.get! num) := hVA.1
  have hVkeys : (AbstractLogManager.votes node num).keys =
      CheckpointCodec.voters
        (LogManagerImplementation.records st.nodes[id]!.get! num) := hVA.2
  have hlo' : st.nodes[id]!.get!.ledger.low < num := hlo
  let rec_ : CheckpointCodec.Record :=
      { src := voter, raw := craw, sig := sigs[0]! }
  have hIv : LogManagerImplementation.countedVote codec st.nodes[id]!.get!
      input.sys.verify
      input.evt = some (num, rec_, input.sys.verify voter craw sigs[0]!) := by
    rw [he]
    unfold LogManagerImplementation.countedVote
    have hvs : ¬ voter ≥ st.nodes[id]!.get!.params.size := by
      rw [hsize]; rw [hlen] at hvlt; exact Nat.not_le_of_lt hvlt
    have hnot' : voter ∉ CheckpointCodec.voters
        (LogManagerImplementation.records st.nodes[id]!.get! num) := by
      rw [← hVkeys, Dafny.Map.mem_keys]; exact hnot
    rw [hparams] at hhi hp0 hmod
    rw [hnl] at hlo hhi
    rw [← hwin] at hhi
    rw [← hper] at hp0 hmod
    have hc1 : ¬ (num ≤ st.nodes[id]!.get!.ledger.low) := Nat.not_le_of_lt hlo
    have hc2 : ¬ (num > st.nodes[id]!.get!.ledger.low +
        st.nodes[id]!.get!.params.window) := Nat.not_lt_of_le hhi
    have hc3 : ¬ (st.nodes[id]!.get!.params.period = 0) :=
        Nat.pos_iff_ne_zero.1 hp0
    simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, hm, hvs, hr, hc1,
      hc2, hc3, hmod, hnot', decide_false, Bool.or_self, Bool.false_eq_true]
    rfl
  have hns := mc_nowStable_vote_is codec st.nodes[id]!.get! input num rec_ _ hIv
  have hverI : input.sys.verify voter craw sigs[0]! () =
      true := by rw [h4]; exact hver
  have hSt : LogManagerImplementation.stateOf codec rec_.raw = state := by
    simp only [rec_, LogManagerImplementation.stateOf, hr]
  have hvotes : (AbstractLogManager.votes node num).insert voter
      (crypto.unhash state) =
      votesOf crypto codec
        (LogManagerImplementation.records st.nodes[id]!.get!
          num ++ [rec_]) := by
    rw [votesOf_snoc, hSt, hVnode]
  have hK := votesOf_keys (crypto := crypto) codec
      (LogManagerImplementation.records st.nodes[id]!.get! num ++ [rec_])
  rw [hvotes] at hsm hw hagr hheld
  rw [hK.1, hlen] at hsm
  have hall := mc_recs_ok crypto codec st st.nodes[id]!.get! num rec_ hsize hck
    (by simp only [rec_]; rw [hsize, ← hlen]; exact hvlt)
      (by simp only [rec_, hr]) hver
  have hAC : AbstractLogManager.agreeing ast
      (votesOf crypto codec
          (LogManagerImplementation.records st.nodes[id]!.get! num ++ [rec_]))
        w =
      agreeC st.nodes
      (votesOf crypto codec
          (LogManagerImplementation.records st.nodes[id]!.get! num ++ [rec_]))
        w := by
    rw [AbstractLogManager.agreeing_eq]
    unfold agreeC
    apply Finset.filter_congr
    intro x _
    simp only [HonestAt, hlen]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, by rw [← (hA x).2.1 a]; exact b⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by rw [(hA x).2.1 a]; exact b, c⟩
  rw [hAC, hlen] at hagr
  have hag :=
      vote_agreed crypto (addr := addr) codec cparams st num _ _ w h1 h2 hall rfl hw hagr
  rw [hsize] at hns
  simp only [hverI, hsm, hag, Bool.and_self, ↓reduceIte] at hns
  generalize hR : LogManagerImplementation.records st.nodes[id]!.get! num ++ [rec_]
    = recs at hall hag hns hheld hK
  obtain ⟨j, -, hj, hjr, hjm⟩ := agreed_some st.nodes.length recs 0 hag
  have hmem : ∀ x, x ∈ CheckpointCodec.matchingVoters recs recs[j]!.raw →
      ∃ i, i < recs.length ∧ recs[i]!.raw = recs[j]!.raw ∧
        recs[i]!.src = x := by
    intro x hx
    simp only [CheckpointCodec.matchingVoters, Dafny.Set.image_filter,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, hr⟩, hs⟩ := hx
    exact ⟨i, hi, hr, hs⟩
  obtain ⟨hh, hhS, hhs⟩ :=
    honest_among st.nodes (CheckpointCodec.matchingVoters recs recs[j]!.raw)
    (fun x hx => by
      obtain ⟨i, hi, -, hs⟩ := hmem x hx
      rw [← hs]; exact (hall i hi).1)
    hjm h2.quorum
  obtain ⟨i, hi, hir, his⟩ := hmem hh hhS
  obtain ⟨hlt, hdec, hverr⟩ := hall i hi
  rw [his] at hlt hverr
  split at hdec
  case h_2 => exact hdec.elim
  rename_i cnum s hdi
  rw [hdec] at hdi
  have hC := signed_raw_is_cast crypto (addr := addr) codec cparams st hh
    recs[i]!.raw recs[i]!.sig h1 h2 ⟨hlt, hhs⟩ (by rw [hdi]; trivial) hverr
  rw [hdi] at hC
  obtain ⟨⟨hm1, hh1, hget1⟩, hgen, hst⟩ := hC
  have hhK : hh ∈ votesOf crypto codec recs := by
    rw [← Dafny.Map.mem_keys, hK.1]
    simp only [CheckpointCodec.voters, Dafny.Set.mem_ofFn]
    exact ⟨i, hi, his⟩
  obtain ⟨i', hi', hsrc', hget'⟩ := hK.2 hh hhK
  obtain ⟨hlt', hdec', hver'⟩ := hall i' hi'
  rw [hsrc'] at hlt' hver'
  split at hdec'
  case h_2 => exact hdec'.elim
  rename_i cnum' s' hdi'
  rw [hdec'] at hdi'
  have hC' := signed_raw_is_cast crypto (addr := addr) codec cparams st hh
    recs[i']!.raw recs[i']!.sig h1 h2 ⟨hlt', hhs⟩ (by rw [hdi']; trivial) hver'
  rw [hdi'] at hC'
  obtain ⟨⟨hm2, hh2, hget2⟩, -, hst'⟩ := hC'
  have hvh : (votesOf crypto codec recs).get! hh = crypto.unhash s := by
    rw [hget', hst', ← hget2, hget1]
  have hHon : ∃ n, HonestNode ast.nodes hh n :=
    ⟨_, honestNode_iff_get!.2 ⟨by rw [hlen]; exact hlt,
      by rw [(hA hh).2.1 hlt]; exact hhs, rfl⟩⟩
  obtain ⟨hs, hsget⟩ := hheld hh (by rw [Dafny.Map.mem_keys]; exact hhK) hHon
  rw [hvh] at hsget
  have hs' : num ∈ st.nodes[id]!.get!.snaps := hs
  have hsget' : st.nodes[id]!.get!.snaps.get num hs' = crypto.unhash s := hsget
  have hd : LogManagerImplementation.stateOf codec
      (CheckpointCodec.agreed st.nodes.length recs 0).get! = s := by
    rw [hjr, ← hir, hst]
  have hres : LogManagerImplementation.resolveState codec input.sys.hash
      st.nodes[id]!.get! num s = some (crypto.unhash s) := by
    rw [resolveState_eq codec (by rw [h8]; exact (h2.ck id h3).2.2)]
    unfold resolveStateH
    have hnl' : (num == st.nodes[id]!.get!.ledger.low) = false :=
      beq_false_of_ne (Nat.ne_of_gt hlo)
    rw [h8, hnl', Bool.false_and, if_neg Bool.false_ne_true, dif_pos hs']
    dsimp only
    rw [hsget', ← hgen]
    simp
  rw [hd, hres] at hns
  simp only [nowStable, hns, Option.map_some, Option.isSome_some,
    Option.get!_some, ge_iff_le, le_refl, and_self]

theorem mc_nowStable_sound {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID)
    (input : NodeRuntime.QueryInput LazySignature)
    (_h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h8 : input.sys.hash = crypto.hash) :
    let pcall := privateCall crypto codec
    let ast := aState crypto codec cparams st
    let node := interpretNodeHelper crypto codec st.nodes[id]!.get!
    let nowStable := LogManagerImplementation.nowStableHelper codec
      st.nodes[id]!.get! input ()
    nowStable.isSome = true →
      (match input.evt with | .message _ _ => True | _ => False) ∧
      nowStable.get!.1 > node.ledger.low ∧
      pcall.ckcheck ast.extra.priv nowStable.get!.1 nowStable.get!.2.1 =
        some nowStable.get!.2.2 := by
  intro pcall ast node nowStable hns
  have hinv := h2.nodes id h3
  have hck := h2.ck id h3
  have hsize : st.nodes[id]!.get!.params.size = st.nodes.length := hinv.size
  have hcs : ∀ n c, LogManagerImplementation.checkStable codec
      input.sys.verify st.nodes[id]!.get!.params.size n c () =
      LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length n c () := by
    intro n c
    rw [checkStable_ext codec input.sys.verify
      (verifier crypto (Private.mk st.nodes
      st.sched.signed)) _ _ _ (fun a b c _ => h4 a b c), hsize]
  have hckc : ∀ n c v, 0 < n → (pcall.ckcheck ast.extra.priv n c = some v ↔
      LogManagerImplementation.checkStable codec input.sys.verify
        st.nodes[id]!.get!.params.size n c () = some (crypto.hash v)) := by
    intro n c v hn
    rw [hcs]
    exact ckCheck_iff crypto codec _ hn
  have hlow : node.ledger.low = st.nodes[id]!.get!.ledger.low := rfl
  rw [hlow]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hns
  have hr' :
      LogManagerImplementation.nowStableHelper codec st.nodes[id]!.get! input
      () = some r := hr
  simp only [nowStable, hr', Option.get!_some]
  rcases hv : LogManagerImplementation.countedVote codec st.nodes[id]!.get!
    input.sys.verify input.evt with _ | ⟨num, rec_, ok⟩
  · obtain ⟨emsg, sigs, payload, state, he, hd, hu, hl, d, hc, hcase⟩ :=
        mc_nowStable_some codec _ input r hv hr'
    rw [he]
    refine ⟨trivial, hl, ?_⟩
    rw [hckc _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hl), hc, ← h8]
    rcases hcase with ⟨-, h2s, hh⟩ | ⟨-, hres⟩
    · rw [h2s, hh]
    · rw [mc_resolve_hash codec _ _ _ _ _ hl (by rw [h8]; exact hck.2.2) hres]
  · obtain ⟨emsg, esigs, voter, craw, s, hevt, hl, hm, hvs, hraw, hlo, -, -, -,
        -, hrec, hok⟩ := mc_countedVote_shape codec _ _ _ num rec_ ok hv
    rw [mc_nowStable_vote_is codec _ input num rec_ ok hv] at hr'
    split_ifs at hr' with hc
    obtain ⟨st0, hres, rfl⟩ := Option.map_eq_some_iff.1 hr'
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hok1, hsm⟩, hag⟩ := hc
    rw [hevt]
    refine ⟨trivial, hlo, ?_⟩
    have hver : verifier crypto (Private.mk st.nodes st.sched.signed) rec_.src
        rec_.raw rec_.sig () = true := by
      rw [← h4, hrec]; rw [hok] at hok1; exact hok1
    have hall :=
      mc_recs_ok crypto codec st st.nodes[id]!.get! num rec_ hsize hck
      (by rw [hrec]; exact hvs) (by rw [hrec]; simp only [hraw]) hver
    have hnum : 0 < num := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
    have hdig := mc_resolve_hash codec _ _ _ _ _ hlo
      (by rw [h8]; exact hck.2.2) hres
    rw [h8] at hdig
    rw [hckc _ _ _ hnum, hcs, checkStable_is, hdig]
    unfold checkStableOf
    rw [hsize] at hsm hag hdig
    simp only [Nat.pos_iff_ne_zero.mp hnum, ↓reduceIte, records_round_trip, hsm,
        not_true_eq_false, hag, true_and]
    rw [ite_eq_left_iff.2 (fun h => absurd hall h), hsize]

theorem mc_nowStable_complete {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID)
    (input : NodeRuntime.QueryInput LazySignature)
    (_h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h8 : input.sys.hash = crypto.hash) :
    let pcall := privateCall crypto codec
    let ast := aState crypto codec cparams st
    let node := interpretNodeHelper crypto codec st.nodes[id]!.get!
    let nowStable := LogManagerImplementation.nowStableHelper codec
      st.nodes[id]!.get! input ()
    match input.evt with
    | .message msg _ =>
      (pcall.stablemsg msg).isSome = true →
        let s := (pcall.stablemsg msg).get!
        s.1 > node.ledger.low ∧
          AbstractLogManager.StableUsable pcall ast.extra.priv node s →
          nowStable.isSome = true ∧ nowStable.get!.1 ≥ s.1
    | _ => True := by
  intro pcall ast node nowStable
  have hinv := h2.nodes id h3
  have hck := h2.ck id h3
  have hsize : st.nodes[id]!.get!.params.size = st.nodes.length := hinv.size
  have hcs : ∀ n c, LogManagerImplementation.checkStable codec
      input.sys.verify st.nodes[id]!.get!.params.size n c () =
      LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length n c () := by
    intro n c
    rw [checkStable_ext codec input.sys.verify
      (verifier crypto (Private.mk st.nodes
      st.sched.signed)) _ _ _ (fun a b c _ => h4 a b c), hsize]
  have hlow : node.ledger.low = st.nodes[id]!.get!.ledger.low := rfl
  split
  case h_2 => trivial
  rename_i msg sigs he
  intro hsm s0 hs
  have hso : pcall.stablemsg msg = AbstractLogManager.stableOf codec msg := rfl
  simp only [s0] at hs ⊢
  rw [hso] at hsm hs ⊢
  unfold AbstractLogManager.stableOf at hsm hs ⊢
  rcases hd : codec.dec msg with _ | ⟨_ | _ | _ | _ | ⟨snum, payload⟩⟩ <;>
    simp only [hd] at hsm hs ⊢ <;> try (simp at hsm; done)
  rcases hu : RuntimeLibrary.unpackPair payload with _ | ⟨scert, state⟩ <;>
    simp only [hu] at hsm hs ⊢
  · simp at hsm
  simp only [Option.map_some, Option.get!_some] at hs ⊢
  obtain ⟨hl, v, hv, hcase⟩ := hs
  rw [hlow] at hl
  have hn0 : 0 < snum := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  have hcv : LogManagerImplementation.checkStable codec input.sys.verify
      st.nodes[id]!.get!.params.size snum scert () = some (crypto.hash v) := by
    rw [hcs]; exact (ckCheck_iff crypto codec _ hn0).1 hv
  have hcv' : LogManagerImplementation.checkStable codec
      (verifier crypto (Private.mk st.nodes st.sched.signed))
      st.nodes.length snum scert () = some (crypto.hash v) := by
    rw [← hcs]; exact hcv
  rcases hvc : LogManagerImplementation.countedVote codec st.nodes[id]!.get!
    input.sys.verify input.evt with _ | ⟨num, rec_, ok⟩
  · have hS : (state.size ≠ 0 ∧ input.sys.hash state = crypto.hash v) ∨
        (state.size = 0 ∧ (LogManagerImplementation.resolveState codec
          input.sys.hash st.nodes[id]!.get! snum (crypto.hash v)).isSome =
            true) := by
      rw [h8]
      by_cases hz : state.size = 0
      ·
        refine Or.inr ⟨hz, ?_⟩
        have hH : AbstractLogManager.HeldState node snum v := by
          rcases hcase with rfl | ⟨-, hH⟩
          ·
            exact absurd (ByteArray.size_eq_zero_iff.mp hz)
              (valid_digest_nonempty crypto (addr := addr) codec cparams st
                _h1 h2 hn0 hcv')
          · exact hH
        exact Option.isSome_iff_exists.2 ⟨v,
          (resolve_iff crypto codec _ _ hinv.ck hsize hck.2.1 hck.2.2 hn0).2 ⟨hH, rfl⟩⟩
      · refine Or.inl ⟨hz, ?_⟩
        rcases hcase with rfl | ⟨rfl, -⟩
        · rfl
        · exact absurd rfl hz
    obtain ⟨a, b⟩ := mc_nowStable_stable codec _ input msg sigs snum payload
      scert state _ hvc he hd hu hl hcv hS
    exact ⟨a, Nat.le_of_eq b.symm⟩
  · obtain ⟨emsg, esigs, voter, craw, s, hevt, -, hm, -⟩ :=
      mc_countedVote_shape codec _ _ _ num rec_ ok hvc
    rw [he] at hevt
    simp only [Runtime.Event.message.injEq] at hevt
    rw [hevt.1, hm] at hd
    simp at hd

theorem nowStableOk_lemma {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID)
    (input : NodeRuntime.QueryInput LazySignature)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h8 : input.sys.hash = crypto.hash) :
    AbstractLogManager.NowStableOk (privateCall crypto codec)
      (aState crypto codec cparams st)
      input.evt (interpretNodeHelper crypto codec st.nodes[id]!.get!)
      (LogManagerImplementation.nowStableHelper codec st.nodes[id]!.get! input
          ()) :=
  ⟨mc_nowStable_sound crypto (addr := addr) codec cparams st id input h1 h2 h3 h4 h8,
    mc_nowStable_complete crypto (addr := addr) codec cparams st id input h1 h2 h3 h4 h8,
    nowStable_vote crypto (addr := addr) codec cparams st id input h1 h2 h3 h4 h8⟩

theorem queryInput_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : LogManagerNetwork.State) (id : Nat) (hD : NodesAtDir crypto addr st)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (sign : Runtime.Signer LazySignature) (signed : Finset EnumeratedNetwork.Envelope)
    (evt : Event) : ProgramQuery.Input.atNodes st.nodes[id]!.get!.params.dir
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verifyKey crypto
                     (EnumeratedNetwork.honestNodes st.nodes) signed, hash := crypto.hash },
          evt := evt } =
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto
                   (EnumeratedNetwork.honestNodes st.nodes) signed, hash := crypto.hash },
        evt := evt } := by
  have hdir := hD id _ (honestNode_iff_get!.2 ⟨h1.1, h1.2, rfl⟩)
  have hd : st.nodes[id]!.get!.params.dir.dir = (crypto.directory addr) := hdir.1
  simp only [ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes]
  rw [EnumeratedNetwork.verifier_verifyKey crypto _ _ _ hd.symm
    (by rw [hdir.2, honestNodes_length])]

theorem queryOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID) (evt : Event)
    (input : NodeRuntime.QueryInput LazySignature)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : st.nodes[id]!.get!.params.size = st.nodes.length)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h5 : input.evt = evt) (h6 : Codec.Invertible codec)
    (h7 : InvarHelper crypto addr codec cparams st)
    (h8 : input.sys.hash = crypto.hash) :
    AbstractLogManager.QueryValid ((privateCall crypto) codec) codec
      (aState crypto codec cparams st) id evt
      (LogManagerImplementation.interfaceHelper codec st.nodes[id]!.get!
        input) := by
  have hA := a_nodeAt (crypto := crypto) codec cparams st id
  have hdA : id < (aState crypto codec cparams st).nodes.length ∧
      (aState crypto codec cparams st).nodes[id]!.isSome = true :=
    ⟨by rw [hA.1]; exact h1.1, by rw [hA.2.1 h1.1]; exact h1.2⟩
  have hinv := h7.nodes id h1
  have hiss := hinv.issuers
  have hper := hinv.period
  have hwin := hinv.window
  have hck := h7.ck id h1
  rw [AbstractLogManager.queryValid_eq, dite_eq_left_of_eq_true (eq_true hdA)]
  have hg : (aState crypto codec cparams st).nodes[id]!.get hdA.2 =
      interpretNodeHelper crypto codec st.nodes[id]!.get! := by
    rw [Option.get_eq_get!, hA.2.2 h1]
  rw [hg]
  have hpar : (aState crypto codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have hNS := nowStableOk_lemma crypto (addr := addr) codec cparams st id input h6 h7 h1 h4 h8
  have hCS := ckcheckSecure_ok crypto (addr := addr) codec cparams st h6 h7
  have hCV := ckvoteAuthentic_ok crypto (addr := addr) codec cparams st id h6 h7 h1
  have hcs : ∀ num cert, LogManagerImplementation.checkStable codec
      input.sys.verify st.nodes[id]!.get!.params.size num cert () =
      LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed))
        st.nodes.length num cert () := by
    intro num cert
    rw [checkStable_ext codec input.sys.verify
      (verifier crypto (Private.mk st.nodes
      st.sched.signed)) _ _ _ (fun a b c _ => h4 a b c), h2]
  subst h5
  refine
    ⟨?_, ⟨rfl, rfl, rfl, fun num cert => ?_, ?_, ?_, hNS, hCS, hCV, hck.2.1,
      fun wf d run stable => ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun msg sigs hs => ?_,
      fun msg sigs hs => ?_, fun _ => rfl, fun _ => rfl⟩
  · rw [hpar, ← hiss, ← hper]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩
  · show (LogManagerImplementation.checkCheckpoint codec _ input num cert) ()
        = _
    simp only [LogManagerImplementation.checkCheckpoint]
    split
    · next hh =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      have hc : (privateCall crypto codec).ckcheck
          (aState crypto codec cparams st).extra.priv
          st.nodes[id]!.get!.ledger.low st.nodes[id]!.get!.scert =
          some st.nodes[id]!.get!.sstate := hck.2.1
      simp only [AbstractLogManager.ckAt, hc, Option.map_some,
        AbstractLogManager.heldOrEmpty]
      have hH : AbstractLogManager.HeldState
          (interpretNodeHelper crypto codec st.nodes[id]!.get!)
          st.nodes[id]!.get!.ledger.low st.nodes[id]!.get!.sstate :=
        Or.inl ⟨rfl, rfl⟩
      rw [if_pos hH]
    next hh =>
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hh
    have hnc := hinv.ck
    have hckA : AbstractLogManager.ckAt (privateCall crypto codec)
        (aState crypto codec cparams st).extra.priv
        (interpretNodeHelper crypto codec st.nodes[id]!.get!) num cert =
        (ckCheck crypto codec (Private.mk st.nodes st.sched.signed) num
          cert).map (AbstractLogManager.heldOrEmpty
            (interpretNodeHelper crypto codec st.nodes[id]!.get!) num) := rfl
    rw [hckA]
    dsimp only
    rw [hcs num cert]
    by_cases h0 : num = 0
    ·
      subst h0
      have hz : ∀ c, LogManagerImplementation.checkStable codec
          (verifier crypto (Private.mk st.nodes st.sched.signed))
          st.nodes.length 0 c () =
          if c = ByteArray.empty then some ByteArray.empty else none := by
        intro c; rw [checkStable_is]; unfold checkStableOf; rw [if_pos rfl]
      have hzc : ckCheck crypto codec (Private.mk st.nodes st.sched.signed) 0
          cert = if cert = ByteArray.empty then some ByteArray.empty else none := by
        unfold ckCheck; rw [if_pos rfl]; exact hz cert
      rw [hzc, hz cert]
      by_cases hc : cert = ByteArray.empty
      · rw [if_pos hc]
        have hho : AbstractLogManager.heldOrEmpty
            (interpretNodeHelper crypto codec st.nodes[id]!.get!) 0
            ByteArray.empty = ByteArray.empty := by
          unfold AbstractLogManager.heldOrEmpty; split <;> rfl
        have hlow0 : st.nodes[id]!.get!.ledger.low ≠ 0 := by
          intro hl0
          have hs := hck.2.1
          rw [hl0] at hs
          unfold ckCheck at hs
          rw [if_pos rfl] at hs
          have hs' := hs
          change LogManagerImplementation.checkStable codec
            (verifier crypto (Private.mk st.nodes st.sched.signed))
            st.nodes.length 0 st.nodes[id]!.get!.scert () = _ at hs'
          rw [hz] at hs'
          split_ifs at hs' with hsc
          exact hh hl0.symm (hc.trans hsc.symm)
        have hres : LogManagerImplementation.resolveState codec input.sys.hash
            st.nodes[id]!.get! 0 ByteArray.empty = none := by
          rw [resolveState_eq codec (by rw [h8]; exact hck.2.2)]
          unfold resolveStateH
          have h0s : 0 ∉ st.nodes[id]!.get!.snaps := fun hm =>
            Nat.not_lt_zero _ (hnc.snaps 0 hm).1
          rw [beq_false_of_ne (Ne.symm hlow0), Bool.false_and,
            if_neg Bool.false_ne_true, dif_neg h0s]
        simp only [Option.map_some, hho, hres, Option.getD_none]
      · rw [if_neg hc]
        rfl
    · have hn : 0 < num := Nat.pos_of_ne_zero h0
      rcases hcd : LogManagerImplementation.checkStable codec
          (verifier crypto (Private.mk st.nodes st.sched.signed))
          st.nodes.length num cert () with _ | d
      · have hnone : ckCheck crypto codec (Private.mk st.nodes st.sched.signed)
            num cert = none := by
          unfold ckCheck
          rw [if_neg h0]
          change (LogManagerImplementation.checkStable codec
            (verifier crypto (Private.mk st.nodes st.sched.signed))
            st.nodes.length num cert ()).bind _ = none
          rw [hcd]; rfl
        rw [hnone]
        rfl
      ·
        have hg := valid_digest_genuine crypto (addr := addr) codec cparams st
          h6 h7 hn hcd
        obtain ⟨s, rfl⟩ : ∃ s, d = crypto.hash s := ⟨_, hg.symm⟩
        rw [(ckCheck_iff crypto codec _ hn).2 hcd, Option.map_some, h8]
        dsimp only
        congr 1
        unfold AbstractLogManager.heldOrEmpty
        have hR := fun x => resolve_iff crypto codec
          (Private.mk st.nodes st.sched.signed) st.nodes[id]!.get! hnc h2 hck.2.1 hck.2.2 hn
          (s := s) (st := x)
        by_cases hH : AbstractLogManager.HeldState
            (interpretNodeHelper crypto codec st.nodes[id]!.get!) num s
        · rw [if_pos hH, (hR s).2 ⟨hH, rfl⟩]
          rfl
        · rw [if_neg hH]
          cases hr : LogManagerImplementation.resolveState codec crypto.hash
              st.nodes[id]!.get! num (crypto.hash s) with
          | none => rfl
          | some x => exact absurd ((hR x).1 hr).1 hH
  · show _ = (interpretParams st.nodes).window
    exact hwin
  · show LogManagerImplementation.nowStableHelper codec st.nodes[id]!.get! input () =
      nowStableOf crypto codec (Private.mk st.nodes st.sched.signed) id
        input.evt
    exact mc_nowStable_ext codec _ input _ rfl (fun a b c _ => h4 a b c) h8.symm
  · show LogManagerImplementation.installedAt codec st.nodes[id]!.get! input wf
        d run stable = _
    rw [hpar, ← hiss, ← hper]
    unfold LogManagerImplementation.installedAt AbstractLogManager.installedOver
    rcases stable with _ | ⟨num, cert, state⟩
    · rfl
    · dsimp only
      rw [hcs num cert, h8, stateDigest_eq hck.2.2]
      simp only [show (interpretNodeHelper crypto codec st.nodes[id]!.get!).ledger =
        st.nodes[id]!.get!.ledger from rfl]
      by_cases hl : num > (ExecutionLedger.step wf st.nodes[id]!.get!.params.issuers
          st.nodes[id]!.get!.params.period st.nodes[id]!.get!.ledger d run).1.low
      · have hc : (privateCall crypto codec).ckcheck
            (aState crypto codec cparams st).extra.priv num cert = some state ↔
            LogManagerImplementation.checkStable codec
              (verifier crypto (Private.mk st.nodes st.sched.signed))
              st.nodes.length num cert () = some (crypto.hash state) :=
          ckCheck_iff crypto codec _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
        simp only [hl, hc, decide_true, Bool.true_and, beq_iff_eq, true_and]
        rfl
      · rw [if_neg, if_neg]
        all_goals first
          | rfl
          | exact fun h => hl h.1
          | (simp only [Bool.and_eq_true, decide_eq_true_eq]
             exact fun h => hl h.1)
  · show (st.nodes[id]!.get!.snaps.size == 0) =
      decide (st.nodes[id]!.get!.snaps.size = 0)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  · show LogManagerImplementation.initLike st.nodes[id]!.get! = _
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (initial_iff codec _).symm
  · refine ⟨?_, ckcheckVoters_ok crypto (addr := addr) codec cparams st h6 h7⟩
    have hCk := (h7.pend h6).2.1
    have hnc := hinv.ck
    refine ⟨fun n hn => ⟨(hnc.snaps n hn).1, (hnc.snaps n hn).2.1⟩, ?_, ?_⟩
    · rintro n hl ⟨hm, hmem⟩
      have hmem' : id ∈ ckcastNum crypto codec st.nodes st.sched.signed n := by
        rw [← q_ckcast_get codec st n hm]; exact hmem
      simp only [ckcastNum, Dafny.Map.mem_ofFinset, Finset.mem_filter,
        Finset.mem_range] at hmem'
      obtain ⟨-, hhon, s, hs⟩ := hmem'
      rcases (hCk.1 id n s ⟨hhon, hs⟩).2.2.1 with hle | hin
      · exact absurd hl (Nat.not_lt.2 hle)
      · exact hin
    · intro n hn
      have hsig := hCk.2.2 id n ⟨h1, hn⟩
      obtain ⟨hm, hh, hget⟩ := q_ckcast_at codec st n id _ ⟨h6, hCk⟩ ⟨h1, hsig⟩
      refine ⟨hm, hh, hget.trans ?_⟩
      have hn' : n ∈ st.nodes[id]!.get!.snaps := hn
      show st.nodes[id]!.get!.snaps.get! n = st.nodes[id]!.get!.snaps.get n hn'
      rw [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hn']
      rfl
  · obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨voter, craw, -, -, hm, -⟩ :=
        mc_ckVote_shape crypto codec _ msg sigs v0 hv0
    simp [AbstractLogManager.fetchOf, hm]
  · obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨voter, craw, -, -, hm, -⟩ :=
        mc_ckVote_shape crypto codec _ msg sigs v0 hv0
    exact ⟨voter, craw, hm⟩

theorem mc_honestNodes_at (nodes : List (Option LogManagerImplementation.Node))
    (i : Nat) (h : i < (EnumeratedNetwork.honestNodes nodes).length) :
    (EnumeratedNetwork.honestNodes nodes)[i] = nodes[i]!.isSome := by
  have hi : i < nodes.length := by rw [EnumeratedNetwork.honestNodes_spec nodes]; exact h
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  rw [List.getElem!_eq_getElem _ _ hi]

def ParamInitC (params0 params1 : CoreAPI.Parameters) : Prop :=
  params0.toPublicParameters = params1.toPublicParameters

def ParamsFull (params : List (Option CoreAPI.Parameters)) : Prop :=
  ProofBuilder.Params.ParamsOkFull
    CoreAPI.Parameters.size CoreAPI.Parameters.id
      ParamInitC params

theorem ParamsFull.of_agree {params : List (Option CoreAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : CoreAPI.Parameters => p.toPublicParameters) params)
    (hI : CoreImplementation.implParamsOk params) :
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

theorem mc_find_ok (nodes : List (Option LogManagerImplementation.Node))
    (id0 : Nat) (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true) :
    SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
      nodes[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true := by
  have hlen := EnumeratedNetwork.honestNodes_spec nodes
  have hf := SeqUtil.find_spec (EnumeratedNetwork.honestNodes nodes)
  have hlt : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length := by
    by_contra hc
    have hle : id0 < SeqUtil.find (EnumeratedNetwork.honestNodes nodes) := by omega
    have := SeqUtil.find_at (EnumeratedNetwork.honestNodes nodes) id0 hle
    rw [mc_honestNodes_at] at this
    rw [h1.2] at this; cases this
  have hs1 := hf.2 (by omega)
  rw [mc_honestNodes_at] at hs1
  exact ⟨hlt, hs1⟩

theorem mc_interpretParams_is
    (nodes : List (Option LogManagerImplementation.Node)) (id0 : Nat)
    (pp : CoreAPI.Parameters)
    (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true)
    (h2 : ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
      ParamInitC nodes[id]!.get!.params pp) : interpretParams nodes =
      (⟨pp.duration, pp.capacity, pp.allotment, pp.vduration,
        pp.leader0, pp.period,
        pp.window, pp.issuers⟩ : AbstractLogManager.Parameters) := by
  have ht := mc_find_ok nodes id0 h1
  simp only [interpretParams]
  simp only [ht.1, ht.2, and_self, ↓reduceIte]
  exact h2 _ ht

theorem mc_initNodes_get (cparams : List (Option CoreAPI.Parameters))
    (i : Nat) : (EnumeratedNetwork.initNodes LogManagerImplementation.init cparams)[i]! =
      Option.map LogManagerImplementation.init cparams[i]! := by
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem mc_init_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (h2 : EnumeratedNetwork.Init LogManagerImplementation.init cparams st) :
    InvarHelper crypto addr codec cparams st ∧
    ProofBuilder.PublicInit (S := AbstractLogManager.sig
          (Codec.Bytes LogManagerImplementation.Message →
            AbstractLogManager.PrivateCall Private) Private
          LogManagerImplementation.Message) cparams
      (AbstractLogManager.Init (Private := Private))
        (aState crypto codec cparams st) := by
  obtain ⟨⟨_, hsig, hpm, hdon⟩, hnodes⟩ := h2
  have hsig' : st.sched.signed = ∅ := Finset.card_eq_zero.mp hsig
  have hpm' : st.sched.pendingm = ∅ := Finset.card_eq_zero.mp hpm
  have hdon' : ∀ k, k ∉ st.sched.donet := by
    intro k hk
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at hdon
    have : k ∈ st.sched.donet.keys := by simpa using hk
    rw [hdon] at this; simp at this
  have hget : ∀ i :
      Nat, st.nodes[i]! = Option.map LogManagerImplementation.init
      cparams[i]! := by intro i; rw [hnodes, mc_initNodes_get]
  have hlen : st.nodes.length =
      cparams.length := by rw [hnodes]; simp [EnumeratedNetwork.initNodes]
  obtain ⟨⟨i0, hi0, hi0s, hpi⟩, hmaj⟩ := ProofBuilder.Params.ParamsOkFull.old h1
  have hnode : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      ∃ p, cparams[i]! = some p ∧
        st.nodes[i]!.get! = LogManagerImplementation.init p ∧
        p.size = st.nodes.length ∧ p.id = i ∧
        ParamInitC p cparams[i0]!.get! := by
    intro i ⟨hi, hs⟩
    rw [hget] at hs ⊢
    cases hp : cparams[i]! with
    | none => rw [hp] at hs; cases hs
    | some p =>
      obtain ⟨a, c, d⟩ := hpi.get i ⟨by omega, by rw [hp]; rfl⟩
      simp only [hp, Option.get!_some] at a c d
      exact ⟨p, rfl, rfl, by rw [hlen]; exact c, d, a⟩
  have hs0 : st.nodes[i0]!.isSome = true := by
    rw [hget]; cases hc : cparams[i0]! with
    | none => rw [hc] at hi0s; cases hi0s
    | some p => rfl
  have hip :=
    mc_interpretParams_is st.nodes i0 cparams[i0]!.get! ⟨by omega, hs0⟩
    (fun id hid => by
      obtain ⟨p, _, hn, _, _, a⟩ := hnode id hid
      rw [hn]; exact a)
  have hcl : clocksOf st = Dafny.Map.empty := by
    apply Dafny.Map.ext; intro k
    simp only [clocksOf, Dafny.Map.get?_filter]
    split
    · rw [(Dafny.Map.get?_eq_none_iff _ _).2 (hdon' k)]; rfl
    · rfl
  have hseqS : AbstractCore.seqHonest st.nodes =
    EnumeratedNetwork.honestNodes cparams := by
    apply List.ext_getElem
    · simp [AbstractCore.seqHonest, EnumeratedNetwork.honestNodes,
          EnumeratedNetwork.honestNodes, hlen]
    · intro i ha hb
      have hi : i < st.nodes.length := by
        simpa [AbstractCore.seqHonest, EnumeratedNetwork.honestNodes] using ha
      simp only [AbstractCore.seqHonest, EnumeratedNetwork.honestNodes,
        EnumeratedNetwork.honestNodes, List.getElem_map]
      rw [← List.getElem!_eq_getElem _ _ hi, ← List.getElem!_eq_getElem _ _
          (by omega), hget]
      cases cparams[i]! <;> rfl
  have hmaj' : Quorum.supermajority st.nodes.length
      (Partition.count (AbstractCore.seqHonest st.nodes)) = true := by
    rw [hseqS]
    have : (EnumeratedNetwork.honestNodes cparams).length = st.nodes.length := by
      simp [EnumeratedNetwork.honestNodes, EnumeratedNetwork.honestNodes, hlen]
    rw [← this]; exact hmaj
  have hDinit : NodesAtDir crypto addr st := EnumeratedNetwork.NodesAtDirectory.init
      (dirOf := fun n : LogManagerImplementation.Node => n.params.dir) hD
      (fun i p hp => by
        have c := (hpi.get i ⟨hp.lt, hp.isSome⟩).2.1
        rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at c
        exact c)
      (fun _ => rfl) st hnodes
  refine ⟨⟨fun id hid => ?_, ⟨fun k hk => absurd hk (hdon' k),
    fun e he => ?_, fun e i ⟨he, _⟩ => ?_⟩, fun env ⟨he, _⟩ =>
      ?_, fun id hid => ?_, hmaj', hDinit,
    fun _ => ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · obtain ⟨p, _, hn, a, b, c⟩ := hnode id hid
    rw [hn]
    have c1 := congrArg CoreAPI.PublicParameters.duration c
    have c2 := congrArg CoreAPI.PublicParameters.capacity c
    have c3 := congrArg CoreAPI.PublicParameters.allotment c
    have c4 := congrArg CoreAPI.PublicParameters.vduration c
    have c5 := congrArg CoreAPI.PublicParameters.leader0 c
    have c6 := congrArg CoreAPI.PublicParameters.period c
    have c7 := congrArg CoreAPI.PublicParameters.window c
    have c8 := congrArg CoreAPI.PublicParameters.issuers c
    refine ⟨Nat.zero_le _, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try rwa [hip]
    · exact ⟨le_refl _, fun n hn => by
          simp [LogManagerImplementation.init, Dafny.Map.empty] at hn,
        fun d hd => by
          simp [LogManagerImplementation.init, Dafny.Map.empty] at hd⟩
    · intro n hn
      simp [LogManagerImplementation.init, Dafny.Map.empty] at hn
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · rw [hsig'] at he; simp at he
  · obtain ⟨p, _, hn, _⟩ := hnode id hid
    rw [hn]
    refine ⟨fun n i ⟨hn', _⟩ => by
      simp [LogManagerImplementation.init, Dafny.Map.empty] at hn', ?_, ?_⟩
    · simp [ckCheck, LogManagerImplementation.init,
        LogManagerImplementation.checkStable, ExecutionLedger.init]
    · intro n hn
      simp [LogManagerImplementation.init, Dafny.Map.empty] at hn
  · intro e ⟨he, _⟩; rw [hpm'] at he; simp at he
  · intro e he; rw [hpm'] at he; simp at he
  · intro e ⟨he, _⟩; rw [hpm'] at he; simp at he
  · intro h n s ⟨_, hs⟩; simp [SignedCheckpoint, SignedCk, hsig'] at hs
  · intro h n s s' ⟨_, hs, _⟩; simp [SignedCheckpoint, SignedCk, hsig'] at hs
  · intro h n ⟨hh, hn⟩
    obtain ⟨p, _, hq, _⟩ := hnode h hh
    rw [hq] at hn; simp [LogManagerImplementation.init, Dafny.Map.empty] at hn
  · intro e ⟨he, _⟩; rw [hpm'] at he; simp at he
  · intro i p hp
    have hp1 := (hpi.get i ⟨hp.lt, hp.isSome⟩).1
    rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at hp1
    show p.toPublicParameters = interpretParams st.nodes
    rw [hip]
    exact hp1
  · refine (AbstractLogManager.initNodes_iff _).2 ?_
    intro i ⟨hi, hs⟩
    rw [(a_nodeAt codec cparams st 0).1] at hi
    rw [(a_nodeAt codec cparams st i).2.1 hi] at hs
    rw [Option.get_eq_get!, (a_nodeAt codec cparams st i).2.2 ⟨hi, hs⟩]
    obtain ⟨p, _, hn, _⟩ := hnode i ⟨hi, hs⟩
    rw [hn]
    exact (interp_init codec (LogManagerImplementation.init p)).1 rfl
  · exact hcl
  · funext k
    show ckreachOf codec st k = none
    simp [ckreachOf, Dafny.IMap.ofPred, ckCreated, hpm']
  · funext k
    show fetchreachOf codec st k = none
    simp [fetchreachOf, Dafny.IMap.ofPred, fetchCreated, hpm']
  · funext k
    show decreachOf codec st k = none
    simp [decreachOf, Dafny.IMap.ofPred, decCreated, hpm']
  · funext k
    show stablereachOf codec st k = none
    simp [stablereachOf, Dafny.IMap.ofPred, stableCreated, hpm']
  · intro h
    have hm : Dafny.IMap.Mem (ckcastOf crypto codec st) h := by
      simp [Dafny.IMap.Mem, ckcastOf, ckcastParts, Dafny.IMap.ofPred]
    refine ⟨hm, ?_⟩
    have hv : Dafny.IMap.get (ckcastOf crypto codec st) h hm =
        ckcastNum crypto codec st.nodes st.sched.signed h := by
      have := Dafny.IMap.get_eq _ _ hm
      simp only [ckcastOf, ckcastParts, Dafny.IMap.ofPred, ite_true,
          Option.some.injEq] at this ⊢
      exact this.symm
    show Dafny.IMap.get (ckcastOf crypto codec st) h hm = _
    rw [hv]
    apply Dafny.Map.ext; intro k
    simp [ckcastNum, Dafny.Map.get?_ofFinset, SignedCk, hsig', Dafny.Map.empty]

theorem query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID) (evt : Event)
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      (interpretExtra crypto) (interpretNode crypto) LogManagerImplementation.program
        (AbstractLogManager.QueryValid (privateCall crypto codec) codec)
      LogManagerImplementation.interface st id evt := by
  intro ⟨hinit, hid, hs⟩
  have hinv := (mc_init_ok crypto (addr := addr) codec cparams st h1 hD hinit).1
  have hg : st.nodes[id]!.get hs = st.nodes[id]!.get! := Option.get_eq_get! _
  simp only
  rw [hg, LogManagerImplementation.interface]
  simp only [EnumeratedNetwork.procedures]
  rw [queryInput_at crypto (addr := addr) st id hinv.dir ⟨hid, hs⟩]
  exact queryOk crypto (addr := addr) codec cparams st id evt _ ⟨hid, hs⟩
    (hinv.nodes id ⟨hid, hs⟩).size (fun _ _ _ => rfl) rfl h2 hinv rfl

theorem query_next_of {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (id : NodeID) (evt : Event)
    (cond : AbstractLogManager.State Private →
      AbstractLogManager.Transition Private Nonce → Prop)
    (h : Codec.Invertible codec)
    (hnext : InvarHelper crypto addr codec cparams st →
      cond (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) →
      let st' := nextSt crypto addr codec st tr
      InvarHelper crypto addr codec cparams st' ∧
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
          st.nodes[i]!.isSome) ∧
      EnumeratedNetwork.honestNodes st'.nodes =
        EnumeratedNetwork.honestNodes st.nodes) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec
      cparams (interpretExtra crypto) (interpretNode crypto) (fun _ => interpretTransition crypto addr) (Invar crypto addr)
        LogManagerImplementation.program
      (AbstractLogManager.QueryValid (privateCall crypto codec) codec)
        LogManagerImplementation.interface cond st tr id evt :=
      by
  intro ⟨hinv, hid, hs, hc⟩ _
  obtain ⟨hinv', hlen, hsome, hhon⟩ := hnext hinv hc
  have hs' : (nextSt crypto addr codec st tr).nodes[id]!.isSome = true := by
    rw [hsome id hid]; exact hs
  have hid' : id < (nextSt crypto addr codec st tr).nodes.length := by
    rw [hlen]; exact hid
  have heq : (nextSt crypto addr codec st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := by
    revert hs'; cases (nextSt crypto addr codec st tr).nodes[id]! <;> simp
  have heq' : (EnumeratedNetwork.nextState crypto
      addr ((LogManagerImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).handle codec) st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := heq
  rw [heq']
  dsimp only
  rw [LogManagerImplementation.interface]
  simp only [EnumeratedNetwork.procedures]
  rw [← hhon, queryInput_at crypto (addr := addr) _ id hinv'.dir ⟨hid', hs'⟩]
  apply queryOk crypto (addr := addr) codec cparams (nextSt crypto addr codec st tr) id
    evt _ ⟨hid', hs'⟩
    (hinv'.nodes id ⟨hid', hs'⟩).size _ rfl h hinv' rfl
  intro a b c
  rfl

theorem mc_deadline_ok {K : Type} (P : K → Prop) [DecidablePred P]
    (C : K → Finset Nat) (delay time : Nat) (k : K)
    (hk : Dafny.IMap.Mem (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay))
        k) (hP : P k → (C k).card > 0 ∧ ∀ x, x ∈ C k → time ≤ x + delay) :
    time ≤
      Dafny.IMap.get (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay)) k
      hk := by
  have hp : P k := by
    unfold Dafny.IMap.Mem Dafny.IMap.ofPred at hk
    by_contra h; simp [h] at hk
  obtain ⟨hc, hx⟩ := hP hp
  have hg :
      Dafny.IMap.get (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay)) k
      hk = deadlineOf (C k) delay := by
    simp [Dafny.IMap.get, Dafny.IMap.ofPred, hp]
  rw [hg]
  obtain ⟨x, hxm⟩ := Finset.card_pos.1 hc
  exact hx _ (Set_.min_le_and_mem _ x hxm).2

theorem state_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (h : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      (interpretExtra crypto) (interpretNode crypto)
      (Invar crypto addr) LogManagerImplementation.program
        AbstractLogManager.TickOk
      (ProofBuilder.PublicInit (S := AbstractLogManager.sig
          (Codec.Bytes LogManagerImplementation.Message →
            AbstractLogManager.PrivateCall Private) Private
          LogManagerImplementation.Message) cparams
        (AbstractLogManager.Init (Private := Private))) st := by
  refine ⟨fun ⟨hinv, htick⟩ hst => ?_, fun hinit => mc_init_ok crypto (addr := addr) codec
      cparams st h hD hinit⟩
  have hstab : st.sched.stable = true := hst
  obtain ⟨hmd, htd⟩ := htick
  refine
    ⟨(AbstractLogManager.clocksOk_iff _).2 fun id hid => ?_,
      ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩⟩
  · have hA := a_nodeAt (crypto := crypto) codec cparams st id
    have hidA : id < (aState crypto codec cparams st).nodes.length ∧
        (aState crypto codec cparams st).nodes[id]!.isSome = true := hid
    have hid1 : id < st.nodes.length := by rw [← hA.1]; exact hidA.1
    have hid2 :
        st.nodes[id]!.isSome = true := by rw [← hA.2.1 hid1]; exact hidA.2
    obtain ⟨hd1, hd2⟩ := htd id ⟨hstab, hid1⟩
    have hH : HonestAt st.nodes id := ⟨hid1, hid2⟩
    have hm : id ∈ clocksOf st := by
      simp only [clocksOf, Dafny.Map.mem_filter, decide_eq_true_eq]
      exact ⟨hd1, hH⟩
    refine ⟨hm, ?_⟩
    have hgv : (clocksOf st).get id hm = st.sched.donet.get! id := by
      rw [Dafny.Map.get_eq_get!]
      simp only [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter,
          decide_eq_true_eq]
      simp only [hH, ↓reduceIte]
    show st.sched.time ≤ (clocksOf st).get id hm + st.sched.delay
    rw [hgv]; exact hd2
  · refine mc_deadline_ok _ (fun k => ckCreated codec st.sched.pendingm k) _ _ k
      hk (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, ⟨hed, -⟩, hec⟩ := (q_ckCreated_in codec _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩
  · refine mc_deadline_ok _ (fun k => fetchCreated codec st.sched.pendingm k) _
      _ k hk (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, ⟨hed, -⟩, hec⟩ := (q_fetchCreated_in codec _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩
  · refine mc_deadline_ok _ (fun k => decCreated codec st.sched.pendingm k) _ _
      k hk (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, ⟨hed, -⟩, hec⟩ := (q_decCreated_in codec _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩
  · refine mc_deadline_ok _ (fun k => stableCreated codec st.sched.pendingm k) _
      _ k hk (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, ⟨hed, -⟩, hec⟩ := (q_stableCreated_in codec _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩

end LogManagerRemoveNetwork
