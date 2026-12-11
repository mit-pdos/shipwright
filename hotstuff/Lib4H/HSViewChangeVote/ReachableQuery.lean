import Lib4H.HSViewChangeVote.Deadline

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

def CertificateRecordsWellFormed
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) : Prop :=
  ∀ i : Nat, i < voters.length → codec.dec voters[i]!.2.raw =
      some (HSViewChangeVoteImplementation.Message.rawVote voters[i]!.2.pcert)

theorem decodeNat_encodeNat (k : Nat) (suffix : Codec.BytesT) :
    StreamCodec.decodeNat (StreamCodec.encodeNat k ++ suffix) = (k, suffix) :=
  StreamCodec.decodeNat_encodeNat_append k suffix

theorem voter_records_lossless_aux
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (suffix : Codec.BytesT) (h : CertificateRecordsWellFormed codec voters) :
    HSViewChangeVoteImplementation.decodeVoterRecords codec
        (HSViewChangeVoteImplementation.encodeVoterRecords voters ++ suffix) =
      some (voters, suffix) := by
  induction voters with
  | nil =>
    rw [HSViewChangeVoteImplementation.encodeVoterRecords,
      HSViewChangeVoteImplementation.decodeVoterRecords]; simp
  | cons v vs ih =>
    have h0 := h 0 (by simp)
    have ht : CertificateRecordsWellFormed codec vs := by
      intro i hi
      have := h (i + 1) (by simp; omega)
      simpa using this
    simp only [List.getElem!_cons_zero] at h0
    rw [HSViewChangeVoteImplementation.encodeVoterRecords,
      HSViewChangeVoteImplementation.decodeVoterRecords]
    simp +arith [ih ht, h0]

theorem voter_records_well_formed_aux
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (data : Codec.BytesT)
    (h : (HSViewChangeVoteImplementation.decodeVoterRecords codec
      data).isSome) :
    CertificateRecordsWellFormed codec
      (HSViewChangeVoteImplementation.decodeVoterRecords codec
        data).get!.1 := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  rw [hr, Option.get!_some]
  clear h
  induction data using (measure ByteArray.size).wf.induction generalizing r with
  | _ data ih =>
  rw [HSViewChangeVoteImplementation.decodeVoterRecords] at hr
  dsimp only at hr
  have hl1 := ProtocolDefinitions.decodeNat_length_le (data.drop 1)
  generalize hA : StreamCodec.decodeNat (ByteArray.drop data 1) = A at hr hl1
  have hl2 := ProtocolDefinitions.decodeNat_length_le A.2
  generalize hB : StreamCodec.decodeNat A.2 = B at hr hl2
  simp only [ByteArray.size_drop] at hl1
  have hl3 := ProtocolDefinitions.decodeNat_length_le (B.2.drop B.1)
  generalize hC : StreamCodec.decodeNat (B.2.drop B.1) = C at hr hl3
  simp only [ByteArray.size_drop] at hl3
  split_ifs at hr with ha hb hc
  · cases hr; intro i hi; simp at hi
  · split at hr
    · next pcert heq =>
      obtain ⟨r', hr', hr⟩ := Option.map_eq_some_iff.mp hr
      cases hr
      have ih' := ih _ (by
        show (ByteArray.drop C.2 C.1).size < data.size
        subst hA hB hC
        simp only [ByteArray.size_drop]; omega) r' hr'
      intro i hi
      cases i with
      | zero => simpa using heq
      | succ i => simpa using ih' i (by simp at hi; omega)
    · simp at hr

theorem certificate_encoding_invertible
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cert : HSViewChangeVoteImplementation.Certificate)
    (h : CertificateRecordsWellFormed codec cert.voters) :
    HSViewChangeVoteImplementation.decodeCertificate codec
      (HSViewChangeVoteImplementation.encodeCertificate cert) = some cert := by
  have := voter_records_lossless_aux codec cert.voters ByteArray.empty h
  simp only [ByteArray.append_empty] at this
  simp [HSViewChangeVoteImplementation.decodeCertificate,
    HSViewChangeVoteImplementation.encodeCertificate, this]

def AllFuturesSome {T : Type} (res : List (RuntimeLibrary.FutureOption T)) :
    Prop :=
  ∀ id : Nat, id < res.length → (res[id]! ()).isSome

theorem resolveFutures_all_some {T : Type}
    (res : List (RuntimeLibrary.FutureOption T)) : AllFuturesSome res ↔
      (HSViewChangeVoteImplementation.resolveAllFutures res).isSome := by
  induction res with
  | nil =>
    rw [HSViewChangeVoteImplementation.resolveAllFutures]
    simp [AllFuturesSome]
  | cons f fs ih =>
    rw [HSViewChangeVoteImplementation.resolveAllFutures]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero]
    have hcons : AllFuturesSome (f :: fs) ↔ (f ()).isSome ∧
        AllFuturesSome fs := by
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
        simpa using h (i + 1) (by simp; omega)
      · rintro ⟨h0, h1⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => simpa using h1 i (by simp at hi; omega)
    rw [hcons, ih]
    split
    · next heq => simp [heq]
    · next restv heq =>
      split
      · next h0 => simp [h0, heq]
      · next v h0 => simp [h0, heq]

theorem resolveFutures_all_some_at {T : Type}
    (res : List (RuntimeLibrary.FutureOption T)) (idx : Nat)
    (h1 : (HSViewChangeVoteImplementation.resolveAllFutures res).isSome)
    (h2 : idx < res.length) : AllFuturesSome res ∧ (res[idx]! ()).isSome ∧
    ((HSViewChangeVoteImplementation.resolveAllFutures res).get h1)[idx]? =
      res[idx]! () := by
  have hall := (resolveFutures_all_some res).2 h1
  refine ⟨hall, hall idx h2, ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
  simp only [hr, Option.get_some]
  clear h1 hall
  induction res generalizing idx r with
  | nil => simp at h2
  | cons f fs ih =>
    rw [HSViewChangeVoteImplementation.resolveAllFutures] at hr
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at hr
    split at hr
    · simp at hr
    · next restv heq =>
      split at hr
      · simp at hr
      · next v h0 =>
        cases hr
        cases idx with
        | zero => simp [h0]
        | succ i => simpa using ih i (by simp at h2; omega) restv heq

theorem voterIDs_partition_lower_bound (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (h : ∀ i : Nat, i < voters.length → voters[i]!.1 < size) :
    (HSViewChangeVoteImplementation.voterIDs voters).card ≤
      Partition.count (voterPartition size voters) := by
  rw [voterPartition_count size voters h]

theorem voterIDs_partition_upper_bound (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) :
    Partition.count (voterPartition size voters) ≤
      (HSViewChangeVoteImplementation.voterIDs voters).card := by
  rw [count_eq_card]
  apply Finset.card_le_card
  intro x
  simp only [voterPartition, Dafny.Seq.length_gen, Finset.mem_filter,
      Finset.mem_range]
  rintro ⟨hx, hv⟩
  rw [Dafny.Seq.getElem!_gen _ _ x hx] at hv
  simpa using hv

theorem decodeCertificate_well_formed
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (vproof : ViewProof) (idx : Nat)
    (h : (HSViewChangeVoteImplementation.decodeCertificate codec
      vproof).isSome) :
    let cert :=
      (HSViewChangeVoteImplementation.decodeCertificate codec vproof).get!
    idx < cert.voters.length
    →
    codec.dec cert.voters[idx]!.2.raw = some
        (HSViewChangeVoteImplementation.Message.rawVote
          cert.voters[idx]!.2.pcert) := by
  intro cert hidx
  have hs :
      (HSViewChangeVoteImplementation.decodeVoterRecords codec vproof).isSome :=
      by
    revert h
    simp only [HSViewChangeVoteImplementation.decodeCertificate]
    split <;> simp_all
  have hwf := voter_records_well_formed_aux codec vproof hs
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  have hc : cert.voters = r.1 := by
    simp [cert, HSViewChangeVoteImplementation.decodeCertificate, hr]
  rw [hr, Option.get!_some] at hwf
  rw [hc] at hidx ⊢
  exact hwf idx hidx

def pcertKey (r : NodeID × HSViewChangeVoteImplementation.Record) : Nat :=
  if r.2.pcert.isNone then 0 else r.2.pcert.get!.view + 1

theorem gci_cons (size : NodeID)
    (a : NodeID × HSViewChangeVoteImplementation.Record)
    (t : List (NodeID × HSViewChangeVoteImplementation.Record)) :
    HSViewChangeVoteImplementation.greatestCertificateIndex size (a :: t) =
      let m := HSViewChangeVoteImplementation.greatestCertificateIndex size t
      if m ≥ t.length then (if a.1 < size then 0 else m + 1)
      else if a.1 < size then
        (if pcertKey a > pcertKey t[m]! then 0 else m + 1)
      else m + 1 := by
  rw [HSViewChangeVoteImplementation.greatestCertificateIndex]
  simp only [pcertKey, List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
    List.drop_succ_cons,
    List.drop_zero, List.getElem_cons_zero, decide_eq_true_eq]
  by_cases hm :
      HSViewChangeVoteImplementation.greatestCertificateIndex size t ≥ t.length
  · simp only [hm, ↓reduceDIte, ↓reduceIte]
  · have hlt : HSViewChangeVoteImplementation.greatestCertificateIndex size
        t < t.length := by omega
    simp only [hm, ↓reduceDIte, ↓reduceIte, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
theorem gci_valid (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) :
    (HSViewChangeVoteImplementation.greatestCertificateIndex size voters <
      voters.length →
      voters[HSViewChangeVoteImplementation.greatestCertificateIndex size
          voters]!.1 < size) ∧
    (HSViewChangeVoteImplementation.greatestCertificateIndex size voters ≥
      voters.length → ∀ i, i < voters.length → voters[i]!.1 ≥ size) := by
  induction voters with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [gci_cons]
    dsimp only
    by_cases hm :
        HSViewChangeVoteImplementation.greatestCertificateIndex size t ≥
          t.length
    · by_cases ha : a.1 < size
      · simp [hm, ha]
      · simp only [hm, ha, ↓reduceIte]
        refine ⟨fun h => by simp at h; omega, fun _ i hi => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using ih2 hm i (by simp at hi; omega)
    · have hm' : HSViewChangeVoteImplementation.greatestCertificateIndex size
          t < t.length := by omega
      have hsucc :
            (HSViewChangeVoteImplementation.greatestCertificateIndex size t +
              1 < (a :: t).length →
          (a :: t)[HSViewChangeVoteImplementation.greatestCertificateIndex size
              t + 1]!.1 < size) ∧
          (HSViewChangeVoteImplementation.greatestCertificateIndex size t + 1 ≥
            (a :: t).length →
            ∀ i, i < (a :: t).length → (a :: t)[i]!.1 ≥ size) :=
        ⟨fun _ => by simpa using ih1 hm', fun h => by simp at h; omega⟩
      by_cases ha : a.1 < size
      · simp only [hm, ha, ↓reduceIte]
        split_ifs
        · simp [ha]
        · exact hsucc
      · simp only [hm, ha, ↓reduceIte]
        exact hsucc

theorem greatestCertificateIndex_at (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) (idx : Nat)
    (h1 : HSViewChangeVoteImplementation.greatestCertificateIndex size
        voters < voters.length)
    (h2 : voters[HSViewChangeVoteImplementation.greatestCertificateIndex size
        voters]!.1 < size) (h3 : idx < voters.length) :
    let idx0 :=
      HSViewChangeVoteImplementation.greatestCertificateIndex size voters
    let voter0 := voters[idx0]!
    let voter := voters[idx]!

    voter.1 ≥ size ∨
    voter.2.pcert.isNone ∨
    (voter0.2.pcert.isSome ∧ voter0.2.pcert.get!.view ≥
        voter.2.pcert.get!.view) := by
  intro idx0 voter0 voter
  simp only [idx0, voter0, voter]
  clear idx0 voter0 voter
  induction voters generalizing idx with
  | nil => simp at h3
  | cons a t ih =>
    have hself : ∀ (r : NodeID × HSViewChangeVoteImplementation.Record),
        r.2.pcert.isNone ∨
          (r.2.pcert.isSome ∧ r.2.pcert.get!.view ≥ r.2.pcert.get!.view) := by
      intro r; cases r.2.pcert <;> simp
    obtain ⟨v1, v2⟩ := gci_valid size t
    rw [gci_cons] at h1 h2 ⊢
    dsimp only at h1 h2 ⊢
    by_cases hm :
        HSViewChangeVoteImplementation.greatestCertificateIndex size t ≥
          t.length
    · by_cases ha : a.1 < size
      · simp only [hm, ha, ↓reduceIte] at h1 h2 ⊢
        cases idx with
        | zero => exact Or.inr (by simpa using hself a)
        | succ j => exact Or.inl (by simpa using v2 hm j (by simp at h3; omega))
      · simp only [hm, ha, ↓reduceIte] at h1; simp at h1; omega
    · have hm' : HSViewChangeVoteImplementation.greatestCertificateIndex size
          t < t.length := by omega
      have hv1 := v1 hm'
      by_cases ha : a.1 < size
      · simp only [hm, ha, ↓reduceIte] at h1 h2 ⊢
        by_cases hk : pcertKey a > pcertKey
            t[HSViewChangeVoteImplementation.greatestCertificateIndex size t]!
        · simp only [hk, ↓reduceIte] at h1 h2 ⊢
          cases idx with
          | zero => exact Or.inr (by simpa using hself a)
          | succ j =>
            have ih' := ih j hm' hv1 (by simp at h3; omega)
            simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
                at ih' ⊢
            rcases ih' with ih' | ih' | ⟨hs, hge⟩
            · exact Or.inl ih'
            · exact Or.inr (Or.inl ih')
            · right; right
              revert hk hs hge
              unfold pcertKey
              generalize
                  t[HSViewChangeVoteImplementation.greatestCertificateIndex size
                  t]! = r
              generalize (t[j]!.2.pcert.get!.view) = w
              intro hs hge hk
              cases hp : a.2.pcert <;> cases hq : r.2.pcert <;>
                simp only [hp, hq, Option.isSome_some, Option.isSome_none,
                  Option.isNone_some, Option.isNone_none, Option.get!_some,
                    Bool.false_eq_true, ↓reduceIte,
                  true_and] at hs hge hk ⊢ <;>
                (try unfold View at *) <;> omega
        · simp only [hk, ↓reduceIte] at h1 h2 ⊢
          cases idx with
          | zero =>
            simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
            revert hk
            unfold pcertKey
            cases hp : a.2.pcert <;> cases hq :
                (t[HSViewChangeVoteImplementation.greatestCertificateIndex size
                  t]!).2.pcert <;>
              simp_all
          | succ j => simpa using ih j hm' hv1 (by simp at h3; omega)
      · simp only [hm, ha, ↓reduceIte] at h1 h2 ⊢
        cases idx with
        | zero => exact Or.inl (by simpa using ha)
        | succ j => simpa using ih j hm' hv1 (by simp at h3; omega)

theorem extractPrepareCertificateHelper_some {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (priv : Private)
    (pcertx : ValueCertificate → Option ViewValue) (vproof : ViewProof)
    (h : (extractPrepareCertificateHelper crypto codec priv pcertx
        vproof).isSome) :
    ∃ cert, HSViewChangeVoteImplementation.decodeCertificate codec vproof =
      some cert ∧ Quorum.supermajority priv.nodes.length
        (HSViewChangeVoteImplementation.voterIDs cert.voters).card ∧
      HSViewChangeVoteImplementation.greatestCertificateIndex
        priv.nodes.length cert.voters < cert.voters.length ∧
      ExtractPrepareCertificateAllVotersOk crypto priv pcertx cert ∧
      extractPrepareCertificateHelper crypto codec priv pcertx vproof =
        some cert.voters[HSViewChangeVoteImplementation.greatestCertificateIndex
          priv.nodes.length cert.voters]!.2.pcert := by
  unfold extractPrepareCertificateHelper at h ⊢
  rcases hc :
      HSViewChangeVoteImplementation.decodeCertificate codec vproof with
        _ | cert
  · simp [hc] at h
  · simp only [hc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.get!_some] at h ⊢
    have h1 : Quorum.supermajority priv.nodes.length
        (HSViewChangeVoteImplementation.voterIDs cert.voters).card = true := by
      by_contra hn; simp [hn] at h
    have h2 :
        HSViewChangeVoteImplementation.greatestCertificateIndex
          priv.nodes.length cert.voters < cert.voters.length := by
      by_contra hn; simp only [h1, ge_iff_le, not_lt.mp hn] at h; simp at h
    simp only [h1, not_true_eq_false, ↓reduceIte, ge_iff_le, not_le.mpr h2]
        at h ⊢
    split_ifs at h ⊢ with h3
    · exact ⟨cert, rfl, h1, h2, h3.1, by simp only [h3, and_self, ↓reduceIte]⟩
    · exact absurd h (by simp)

theorem extractPrepareCertificateHelper_of_ok {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (priv : Private)
    (pcertx : ValueCertificate → Option ViewValue) (vproof : ViewProof)
    (cert : HSViewChangeVoteImplementation.Certificate)
    (h1 : HSViewChangeVoteImplementation.decodeCertificate codec
        vproof = some cert) (h2 : Quorum.supermajority priv.nodes.length
      (HSViewChangeVoteImplementation.voterIDs cert.voters).card)
    (h3 : HSViewChangeVoteImplementation.greatestCertificateIndex
      priv.nodes.length cert.voters < cert.voters.length)
    (h4 : ExtractPrepareCertificateAllVotersOk crypto priv pcertx cert)
    (p : Option ValueCertificate) (h5 : codec.dec
      cert.voters[HSViewChangeVoteImplementation.greatestCertificateIndex
      priv.nodes.length cert.voters]!.2.raw = some (.rawVote p)) :
    extractPrepareCertificateHelper crypto codec priv pcertx vproof =
      some cert.voters[HSViewChangeVoteImplementation.greatestCertificateIndex
        priv.nodes.length cert.voters]!.2.pcert := by
  unfold extractPrepareCertificateHelper
  simp only [h1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    Option.get!_some, h2,
    not_true_eq_false, ge_iff_le, h5, Option.isSome_some, and_true, h4]
  simp only [not_le.mpr h3, ↓reduceIte]

theorem checkViewProofSecure {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) :
    let pcall0 := validator crypto
    let pcall := pcall0 codec
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractHSViewChangeVote.CheckViewProofSecure ast pcall.vcertx := by
  intro pcall0 pcall ast vproof pcertx pcert hsome
  have hpriv : ast.extra.priv = interpretPrivate st.nodes st.sched.signed := rfl
  have hv : pcall.vcertx ast.extra.priv pcertx vproof =
      extractPrepareCertificateHelper crypto codec
        (interpretPrivate st.nodes st.sched.signed) pcertx vproof := rfl
  simp only [pcert, hv] at hsome ⊢
  obtain ⟨cert, hc, hsup, hidx, hok, heq⟩ :=
    extractPrepareCertificateHelper_some crypto codec _ pcertx vproof hsome
  rw [heq, Option.get!_some]
  simp only [interpretPrivate] at hsup hidx hok ⊢
  set N := st.nodes.length with hN
  set idx0 := HSViewChangeVoteImplementation.greatestCertificateIndex N
      cert.voters with hidx0
  have hvok : ∀ i, i < cert.voters.length → cert.voters[i]!.1 < N ∧
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
        cert.voters[i]!.1 cert.voters[i]!.2.raw cert.voters[i]!.2.sig () := by
    intro i hi
    have := hok i hi
    exact ⟨this.1, this.2.1⟩
  have hcnt : Partition.count (voterPartition N cert.voters) =
      (HSViewChangeVoteImplementation.voterIDs cert.voters).card :=
    voterPartition_count N cert.voters (fun i hi => (hvok i hi).1)
  have hlenA : ast.nodes.length = N := by
    simp
        [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes, hN]
  have hhon : AbstractHSViewChangeVote.seqHonest ast.nodes =
      AbstractHSViewChangeVote.seqHonest st.nodes :=
    NodeStep.seqHonest_interp_n codec cparams st
  have hsupH : Quorum.supermajority N
      (Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes)) :=
    h2.2.2.2
  have hsig : SignedEnvelopesInvar codec st := h2.2.1
  have hsub : Partition.sub_
      (Partition.and_ (AbstractHSViewChangeVote.seqHonest ast.nodes)
      (voterPartition N cert.voters))
      (AbstractHSViewChangeVote.sendFreshPartition ast.nodes
          cert.voters[idx0]!.2.pcert) := by
    apply Partition.sub_and_of_pointwise _ _ _ N
    · rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenA]
    · simp [voterPartition]
    · rw [AbstractHSViewChangeVote.sendFreshPartition_spec, hlenA]
    intro i hi hh hv
    have hlen' : i < ast.nodes.length := by omega
    rw [NodeStep.seqHonest_get_n _ i hlen'] at hh
    have hsome : st.nodes[i]!.isSome := by
      simp only [ast, ProofBuilder.interpretStateExtra] at hh
      rw [NodeStep.interpretNodes_get_n codec cparams st i hi] at hh
      rcases h : st.nodes[i]! with _ | n <;> simp_all
    simp only [voterPartition] at hv
    rw [Dafny.Seq.getElem!_gen _ _ i hi] at hv
    have hv' : i ∈ HSViewChangeVoteImplementation.voterIDs
        cert.voters := by simpa using hv
    simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
      at hv'
    obtain ⟨idx, hidxl, hsrc⟩ := hv'
    have hver := (hvok idx hidxl).2
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
    have henv :
        ({ src := i, msg := cert.voters[idx]!.2.raw } :
          EnumeratedNetwork.Envelope) ∈
        st.sched.signed := by
      have := hver.2
      rw [hsrc] at this
      apply this
      refine ⟨by simp [EnumeratedNetwork.honestNodes]; exact hi, ?_⟩
      rw [getElem!_pos _ i (by simp [EnumeratedNetwork.honestNodes]; exact hi)]
      simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
      rw [getElem!_pos _ i hi] at hsome
      exact hsome
    obtain ⟨hsend, hmsg⟩ :=
        hsig { src := i, msg := cert.voters[idx]!.2.raw } ⟨henv, hi, hsome⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
    rw [hn, Option.get!_some] at hsend hmsg
    simp only at hmsg
    have hwf := decodeCertificate_well_formed codec vproof idx (by rw [hc]; rfl)
    simp only [hc, Option.get!_some] at hwf
    have hwf' := hwf hidxl
    rw [hmsg] at hwf'
    have hinv := h1 (rawVote n.send.get!)
    simp only [Codec.invertibleFor, beq_iff_eq] at hinv
    rw [hinv] at hwf'
    simp only [rawVote, Option.some.injEq,
      HSViewChangeVoteImplementation.Message.rawVote.injEq] at hwf'
    have hok0 := (hvok idx0 hidx).1
    have hat := greatestCertificateIndex_at N cert.voters idx hidx hok0 hidxl
    simp only at hat
    rw [getElem!_pos _ i
        (by rw [AbstractHSViewChangeVote.sendFreshPartition_spec]; exact hlen')]
    simp only [AbstractHSViewChangeVote.sendFreshPartition,
        Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have hai :
        ast.nodes[i]'hlen' = some (interpretNode codec cparams st i n) := by
      have := NodeStep.interpretNodes_get_n codec cparams st i hi
      rw [getElem!_pos _ i
        (by simpa [ast, ProofBuilder.interpretStateExtra] using hlen'),
        hn] at this
      exact this
    simp only [hai, Option.isSome_some, Option.get!_some, interpretNode,
      hsend, Bool.true_and, decide_eq_true_eq]
    unfold AbstractHSViewChangeVote.SendFresh
    rcases hs : n.send.get! with _ | ⟨c, v⟩
    · simp
    · rw [hs] at hwf'
      simp only [unwrapCert, Option.isSome_some, ↓reduceIte, Option.get!_some]
          at hwf'
      rw [← hwf'] at hat
      simp only [Option.isNone_some, Bool.false_eq_true, false_or,
          Option.get!_some] at hat
      rcases hat with hat | ⟨h0, hge⟩
      · exact absurd hat (not_le.mpr (hvok idx hidxl).1)
      · rw [← hidx0] at h0 hge
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            Option.get!_some]
        rcases hp : cert.voters[idx0]!.2.pcert with _ | p
        · rw [hp] at h0; simp at h0
        · rw [hp] at hge
          simpa using hge
  have hle := Partition.less_eq _ _ hsub
  have hc :=
    NodeStep.count_and_lower_n (AbstractHSViewChangeVote.seqHonest ast.nodes)
    (voterPartition N cert.voters) N
    (by rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenA])
      (by simp [voterPartition])
  rw [hhon] at hc hle
  simp only [AbstractHSViewChangeVote.PrepareCertificateFresh, Quorum.majority,
      decide_eq_true_eq, hhon]
  simp only [Quorum.supermajority, decide_eq_true_eq] at hsup hsupH
  omega

private theorem ite_is_some_q {β : Type} (c : Prop) [Decidable c] (x : Option β)
    (h : (if c then x else none).isSome = true) : c := by
  split at h
  · assumption
  · cases h

theorem now_sendable_message_majoritySent {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (evt : Event) (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ)
    (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) (h4 :
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let sys := idProcedures crypto addr honest st.sched.signed time
      let input : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
          evt := evt }
      ((HSViewChangeVoteImplementation.interfaceHelper codec st.nodes[id]!.get!
        input).nowSendableMessage ccheck pfcheck ()).isSome) :
    AbstractHSViewChangeVote.MajoritySent
      (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode st).nodes := by
  have _ := h1
  have hni := h2.1 id h3
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn, Option.get!_some] at hni
  simp only [hn, Option.get!_some,
    HSViewChangeVoteImplementation.interfaceHelper,
    HSViewChangeVoteImplementation.checkSendableMessage,
    HSViewChangeVoteImplementation.checkSendableMessageHelper] at h4
  cases evt with
  | message emsg esigs =>
    simp only at h4
    rcases hdec : codec.dec
        emsg with _ | (_ | ⟨src, raw, proof⟩) <;> simp only [hdec] at h4
    rotate_left 2
    rcases hraw :
        codec.dec raw with _ | (⟨pcert⟩ | _) <;> simp only [hraw] at h4
    rotate_left
    by_cases hg : (!decide (src ∈ n.votes) && decide (src < n.params.size) &&
        esigs.length == 1) = true
    · simp only [hg, ↓reduceIte] at h4
      have hg2 : ((idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed time).verify src
          raw esigs[0]! () && Quorum.supermajority n.params.size
          (n.voters ++ [(src,
              ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
              HSViewChangeVoteImplementation.Record))]).length) = true := by
        have hC := ite_is_some_q _ _ h4
        simp only [Bool.and_eq_true] at hC ⊢
        exact ⟨hC.1.1.1.2, hC.1.2⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq, decide_eq_false_iff_not] at hg hg2
      obtain ⟨⟨c1, c2⟩, c3⟩ := hg
      have hsize : n.params.size = st.nodes.length := hni.2.2.1
      rw [hsize] at c2 hg2
      obtain ⟨hver, hq⟩ := hg2
      simp only [idProcedures, List.length_append, List.length_singleton]
          at hver hq
      obtain ⟨hc1, hc2⟩ :=
        NodeStep.new_voter_count_n crypto codec cparams st id n
        src raw esigs[0]! pcert h2 hni c1 c2 hver hraw
      simp only [AbstractHSViewChangeVote.MajoritySent, Quorum.majority,
          decide_eq_true_eq]
      have hlenA : (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode st).nodes.length = st.nodes.length := by
        simp [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
      have hle : Partition.count (AbstractHSViewChangeVote.seqHonest
          (ProofBuilder.interpretStateExtra codec cparams
            interpretExtra interpretNode st).nodes) ≤ st.nodes.length := by
        have := Partition.count_spec (AbstractHSViewChangeVote.seqHonest
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
        rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenA] at this
        exact this
      simp only [Quorum.supermajority, decide_eq_true_eq] at hq hc2
      omega
    · simp [hg, RuntimeLibrary.futureNone] at h4
    all_goals simp [RuntimeLibrary.futureNone] at h4
  | _ => simp [RuntimeLibrary.futureNone] at h4

def sendRec (raw : Runtime.Message) (pcert : Option ValueCertificate)
    (sig : Signature) : HSViewChangeVoteImplementation.Record :=
  { raw := raw, pcert := pcert, sig := sig }

theorem sendable_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (time : Time)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (emsg : Runtime.Message) (esigs : List Signature)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ)
    (h : let honest := EnumeratedNetwork.honestNodes st.nodes
      let sys := idProcedures crypto addr honest st.sched.signed time
      let input : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
          evt := .message emsg esigs }
      ((HSViewChangeVoteImplementation.interfaceHelper codec n
        input).nowSendableMessage
        ccheck pfcheck ()).isSome) :
    ∃ src raw proof pcert, codec.dec emsg = some (.vote src raw proof) ∧
      codec.dec raw = some (.rawVote pcert) ∧
      src ∉ n.votes ∧ src < n.params.size ∧ esigs.length = 1 ∧
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed src
        raw esigs[0]! () ∧
      (pcert.isSome → (ccheck pcert.get! ()).isSome) ∧
      (n.vproof.isNone → pfcheck proof ()) ∧
      Quorum.supermajority n.params.size (n.voters.length + 1) ∧
      n.cert.isNone := by
  simp only [HSViewChangeVoteImplementation.interfaceHelper,
    HSViewChangeVoteImplementation.checkSendableMessage,
    HSViewChangeVoteImplementation.checkSendableMessageHelper] at h
  rcases hdec :
      codec.dec emsg with _ | (_ | ⟨src, raw, proof⟩) <;> simp only [hdec] at h
  rotate_left 2
  rcases hraw : codec.dec raw with _ | (⟨pcert⟩ | _) <;> simp only [hraw] at h
  rotate_left
  by_cases hg : (!decide (src ∈ n.votes) && decide (src < n.params.size) &&
      esigs.length == 1) = true
  · simp only [hg, ↓reduceIte] at h
    have hg2 :
        ((!pcert.isSome || ((if pcert.isSome = true then ccheck pcert.get! else
          RuntimeLibrary.futureNone) ()).isSome) &&
        (idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed time).verify src raw esigs[0]! () &&
        (if n.vproof.isSome =
            true then RuntimeLibrary.futureTrue else pfcheck proof) () &&
        Quorum.supermajority n.params.size
          (n.voters ++
            [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
            HSViewChangeVoteImplementation.Record))]).length &&
        n.cert.isNone) = true :=
      ite_is_some_q _ _ h
    simp only [Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq, decide_eq_false_iff_not] at hg hg2
    obtain ⟨⟨c1, c2⟩, c3⟩ := hg
    obtain ⟨⟨⟨⟨hc, hver⟩, hpf⟩, hq⟩, hcert⟩ := hg2
    refine ⟨src, raw, proof, pcert, rfl, hraw, c1, c2, c3, hver,
        ?_, ?_, ?_, hcert⟩
    · intro hp; simpa [hp] using hc
    · intro hv
      have : n.vproof.isSome = false := by simpa using hv
      simpa [this] using hpf
    · simpa using hq
  · simp [hg, RuntimeLibrary.futureNone] at h
  all_goals simp [RuntimeLibrary.futureNone] at h

theorem sendable_eq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (time : Time)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (emsg : Runtime.Message) (esigs : List Signature)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ)
    (src : NodeID) (raw : Runtime.Message) (proof : ViewProof)
    (pcert : Option ValueCertificate)
    (hdec : codec.dec emsg = some (.vote src raw proof))
    (hraw : codec.dec raw = some (.rawVote pcert))
    (c1 : src ∉ n.votes) (c2 : src < n.params.size) (c3 : esigs.length = 1)
    (hver : EnumeratedNetwork.verify crypto
        (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed src raw
      esigs[0]! ()) (hc : pcert.isSome → (ccheck pcert.get! ()).isSome)
    (hpf : n.vproof.isNone → pfcheck proof ())
    (hq : Quorum.supermajority n.params.size (n.voters.length + 1))
    (hcert : n.cert.isNone)
    (hidx : HSViewChangeVoteImplementation.greatestCertificateIndex
      n.params.size (n.voters ++ [(src, sendRec raw pcert esigs[0]!)]) <
        n.voters.length + 1)
    (hmem : (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])[
      HSViewChangeVoteImplementation.greatestCertificateIndex n.params.size
        (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])]!.1 ∈ n.votes ∨
      (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])[
      HSViewChangeVoteImplementation.greatestCertificateIndex n.params.size
        (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])]!.1 = src) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
        evt := .message emsg esigs }
    let voters := n.voters ++ [(src, sendRec raw pcert esigs[0]!)]
    let vval : ViewValue := if pcert.isSome then (ccheck pcert.get! ()).get!
      else none
    let votes := n.votes.insert src (sendRec raw pcert esigs[0]!, vval)
    let v := voters[HSViewChangeVoteImplementation.greatestCertificateIndex
        n.params.size voters]!.1
    (HSViewChangeVoteImplementation.interfaceHelper codec n
      input).nowSendableMessage
      ccheck pfcheck () = some ((votes.get! v).2, (votes.get! v).1.pcert,
        HSViewChangeVoteImplementation.encodeCertificate
          { voters := voters }) := by
  intro honest sys input voters vval votes v
  simp only [input, HSViewChangeVoteImplementation.interfaceHelper,
    HSViewChangeVoteImplementation.checkSendableMessage,
    HSViewChangeVoteImplementation.checkSendableMessageHelper, hdec, hraw]
  have hg : (!decide (src ∈ n.votes) && decide (src < n.params.size) &&
      esigs.length == 1) = true := by simp [c1, c2, c3]
  simp only [hg, ↓reduceIte]
  have hsv : sys.verify = EnumeratedNetwork.verify crypto
      (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed := rfl
  have hvv : sys.verify src raw esigs[0]! () = true := by rw [hsv]; exact hver
  have hidx' :
      HSViewChangeVoteImplementation.greatestCertificateIndex n.params.size
      (n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
        HSViewChangeVoteImplementation.Record))]) <
      (n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
        HSViewChangeVoteImplementation.Record))]).length := by
          simpa [sendRec] using hidx
  have hq' : Quorum.supermajority n.params.size
      (n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
        HSViewChangeVoteImplementation.Record))]).length =
          true := by simpa using hq
  have hA :
      ((!pcert.isSome || ((if pcert.isSome = true then ccheck pcert.get! else
        RuntimeLibrary.futureNone) ()).isSome) &&
      sys.verify src raw esigs[0]! () &&
      (if n.vproof.isSome =
          true then RuntimeLibrary.futureTrue else pfcheck proof) () &&
      Quorum.supermajority n.params.size
        (n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
          HSViewChangeVoteImplementation.Record))]).length &&
      n.cert.isNone) = true := by
    rw [hvv, hq', hcert]
    simp only [Bool.and_true]
    by_cases hp : pcert.isSome = true
    · by_cases hvp : n.vproof.isSome = true
      · simp [hp, hvp, hc hp, RuntimeLibrary.futureTrue]
      · have := hpf (by simpa using hvp); simp [hp, hvp, hc hp, this]
    · by_cases hvp : n.vproof.isSome = true
      · simp [hp, hvp, RuntimeLibrary.futureTrue]
      · have := hpf (by simpa using hvp); simp [hp, hvp, this]
  simp only [hA, ↓reduceIte, hidx', ↓reduceDIte]
  have hC :
      (n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
      HSViewChangeVoteImplementation.Record))])[
        HSViewChangeVoteImplementation.greatestCertificateIndex
        n.params.size (n.voters ++
          [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
          HSViewChangeVoteImplementation.Record))])].1 ∈
      n.votes.insert src (({ raw := raw, pcert := pcert, sig := esigs[0]! } :
          HSViewChangeVoteImplementation.Record),
        if pcert.isSome = true then
          ((if pcert.isSome =
              true then ccheck pcert.get! else RuntimeLibrary.futureNone)
              ()).get!
        else none) := by
    rw [Dafny.Map.mem_insert]
    rw [← getElem!_pos]
    simpa [sendRec, or_comm] using hmem
  simp only [hC, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
  have e := Dafny.Map.get_eq_get? _ _ hC
  have hvotes : votes =
      n.votes.insert src (({ raw := raw, pcert := pcert, sig := esigs[0]! } :
      HSViewChangeVoteImplementation.Record), if pcert.isSome = true then
        ((if pcert.isSome =
            true then ccheck pcert.get! else RuntimeLibrary.futureNone) ()).get!
      else none) := by
    simp only [votes, vval, sendRec]; by_cases hp :
        pcert.isSome = true <;> simp [hp]
  have hvk : v =
      ((n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
      HSViewChangeVoteImplementation.Record))])[
        HSViewChangeVoteImplementation.greatestCertificateIndex
        n.params.size (n.voters ++
          [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
          HSViewChangeVoteImplementation.Record))])]'hidx').1 := by
    simp only [v, voters, sendRec]
    rw [getElem!_pos]
  rw [Dafny.Map.get!, hvotes, hvk, e, Option.get!_some]
  exact ⟨rfl, rfl, rfl⟩

theorem interpretPrepareCertificates_mem (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (id : Nat) (n : HSViewChangeVoteImplementation.Node LazySignature)
    (src : NodeID) (c : ValueCertificate)
    (hd : id < nodes.length) (hn : nodes[id]! = some n) (hs : src ∈ n.votes)
    (hc : (n.votes.get! src).1.pcert = some c) :
    (c, (n.votes.get! src).2) ∈ interpretPrepareCertificates nodes := by
  simp only [interpretPrepareCertificates, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  refine ⟨id, ⟨hd, hd, by simp [hn]⟩, src,
      ⟨by simp only [hn, Option.get!_some, Dafny.Map.mem_keys]; exact hs, ?_⟩,
      ?_⟩
  · simp [hn, hs, hc]
  · simp [hn, hc]

theorem sendable_voters_facts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : NodeID)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (src : NodeID) (raw : Runtime.Message) (sig : Signature)
    (pcert : Option ValueCertificate) (vval : ViewValue)
    (hni : NodeInvar crypto codec st id n)
    (c1 : src ∉ n.votes) (hsrc : src < st.nodes.length)
    (hver : EnumeratedNetwork.verify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        src raw sig ()) (hraw : codec.dec raw = some (.rawVote pcert))
    (hvv : pcert.isNone → vval.isNone) :
    let voters := n.voters ++ [(src, sendRec raw pcert sig)]
    let votes := n.votes.insert src (sendRec raw pcert sig, vval)
    let idx := HSViewChangeVoteImplementation.greatestCertificateIndex
      st.nodes.length voters
    NodeVotersInvar crypto codec st votes voters ∧
    idx < voters.length ∧
    (idx < n.voters.length → voters[idx]! = n.voters[idx]! ∧
      voters[idx]!.1 ∈ n.votes ∧ voters[idx]!.1 ≠ src) ∧
    (¬ idx < n.voters.length → idx = n.voters.length ∧ voters[idx]! =
        (src, sendRec raw pcert sig)) ∧
    (HSViewChangeVoteImplementation.voterIDs voters).card =
      n.voters.length + 1 ∧
    CertificateRecordsWellFormed codec voters := by
  intro voters votes idx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hk, hc, hv⟩ := hni
  have hinv : NodeVotersInvar crypto codec st votes voters :=
    NodeStep.nodeVotersInvar_extend_n crypto codec st n.votes n.voters src raw
      sig pcert vval hv c1 hsrc hver hraw hvv
  have hlast : voters[n.voters.length]! = (src, sendRec raw pcert sig) := by
    rw [getElem!_pos _ _ (by simp [voters])]; simp [voters]
  have hidx : idx < voters.length :=
    NodeStep.gci_valid_n _ _ n.voters.length (by simp [voters])
      (by rw [hlast]; exact hsrc)
  have hnotin : src ∉ HSViewChangeVoteImplementation.voterIDs n.voters := by
    rw [hk]; simpa using c1
  refine ⟨hinv, hidx, ?_, ?_, ?_, ?_⟩
  · intro hlt
    have he : voters[idx]! = n.voters[idx]! := by
      rw [getElem!_pos voters idx hidx, getElem!_pos n.voters idx hlt]
      simp [voters, List.getElem_append_left hlt]
    have hm : voters[idx]!.1 ∈ n.votes := by
      rw [he]
      have : n.voters[idx]!.1 ∈ HSViewChangeVoteImplementation.voterIDs
          n.voters := by
        simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
        exact ⟨idx, hlt, rfl⟩
      rw [hk] at this; simpa using this
    exact ⟨he, hm, fun h => c1 (h ▸ hm)⟩
  · intro hlt
    have : idx = n.voters.length := by simp [voters] at hidx; omega
    exact ⟨this, by rw [this]; exact hlast⟩
  · have hs :
        HSViewChangeVoteImplementation.voterIDs [(src, sendRec raw pcert sig)] =
        {src} := by
      ext x; simp [HSViewChangeVoteImplementation.voterIDs, eq_comm]
    rw [voterIDs_union, hs, Finset.card_union_of_disjoint
      (by simpa using hnotin), Finset.card_singleton]
    have hlow := voterIDs_partition_lower_bound st.nodes.length n.voters
      (fun i hi => (hv i hi).2.1)
    have hup := voterIDs_partition_upper_bound st.nodes.length n.voters
    omega
  · intro i hi
    obtain ⟨-, -, -, hm⟩ := hinv i hi
    revert hm
    split
    · next pcert heq => intro hm; rw [heq, hm.1]
    · intro hm; exact hm.elim

theorem vote_of_decode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (emsg : Runtime.Message) (esigs : List Signature)
    (src : NodeID) (raw : Runtime.Message) (proof : ViewProof)
    (pcert : Option ValueCertificate)
    (hdec : codec.dec emsg = some (.vote src raw proof))
    (hraw : codec.dec raw = some (.rawVote pcert)) (c3 : esigs.length = 1)
    (hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]!) :
    (validator crypto codec).vote emsg esigs =
      some { src := src, raw := raw, pcert := pcert, proof := proof } := by
  simp only [validator, decodeVoteAnyway, hdec, c3, hvs, hraw,
    Option.isSome_some, and_self, ↓reduceIte]

theorem vote_some {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (emsg : Runtime.Message) (esigs : List Signature)
    (h : ((validator crypto codec).vote emsg esigs).isSome) :
    ∃ src raw proof pcert, codec.dec emsg = some (.vote src raw proof) ∧
      codec.dec raw = some (.rawVote pcert) ∧ esigs.length = 1 ∧
      EnumeratedNetwork.ValidSig crypto src raw esigs[0]! ∧
      (validator crypto codec).vote emsg esigs =
        some { src := src, raw := raw, pcert := pcert, proof := proof } := by
  simp only [validator, decodeVoteAnyway] at h
  rcases hdec :
      codec.dec emsg with _ | (_ | ⟨src, raw, proof⟩) <;> simp only [hdec] at h
  · simp at h
  · simp at h
  swap
  · simp at h
  rcases hraw : codec.dec raw with _ | (⟨pcert⟩ | _)
  · simp [hraw] at h
  · by_cases c3 : esigs.length = 1
    · by_cases hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]!
      · exact ⟨src, raw, proof, pcert, rfl, hraw, c3, hvs,
          vote_of_decode crypto codec emsg esigs src raw proof pcert
            hdec hraw c3 hvs⟩
      · simp only [c3, hvs, false_and, ↓reduceIte] at h; simp at h
    · simp [c3] at h
  all_goals simp [hraw] at h

theorem voteNewCertificate_not_mem {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (id : Nat)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (src : Nat) (raw : Runtime.Message) (sigs : List Signature)
    (hn : st.nodes[id]! = some n)
    (h : ((validator crypto codec).voteNewCertificate ccheck
      (interpretPrivate st.nodes st.sched.signed) id src raw sigs).isSome) :
    src ∉ n.votes := by
  intro c1
  simp only [validator, voteNewCertificate, voteNewCertificateHelper,
    interpretPrivate, hn, Option.get!_some] at h
  split_ifs at h with hh hh' hh''
  all_goals (try (simp at h; done))
  all_goals (rename_i hx; exact hx.1 c1)

theorem now_sendable_message_correspondence {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (evt : Event) (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) (pcertx : ValueCertificate →
        Option ViewValue)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let pcall0 := validator crypto
    let _pcall := pcall0 codec

    let _rte := refinement crypto addr
    let iface := @HSViewChangeVoteImplementation.interfaceHelper LazySignature

    let pcall0 := validator crypto
    let pcall := pcall0 codec
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let csys : NodeRuntime.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys.verify, hash := sys.hash }
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := csys, evt := evt }
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    let qy := iface codec st.nodes[id]!.get! input

    ast.nodes[id]!.isSome
    →
    let asp := AbstractHSViewChangeVote.proxy pcall ast evt ast.nodes[id]!.get!
    ((qy.nowSendableMessage ccheck pfcheck ()).isSome = true ↔
      AbstractHSViewChangeVote.MessageReceiveOk pcall codec asp.size
        asp.xz.msent asp.extra.priv asp.node asp.snode id evt ccheck pfcheck) ∧
    ((qy.nowSendableMessage ccheck pfcheck ()).isSome →
      AbstractHSViewChangeVote.PrepareCertificateFresh ast.nodes
        (qy.nowSendableMessage ccheck pfcheck ()).get!.2.1) ∧
    ((qy.nowSendableMessage ccheck pfcheck ()).isSome →
      ProtocolDefinitions.NewViewProofShape
        (qy.nowSendableMessage ccheck pfcheck ()).get!.2.2) ∧
    ((qy.nowSendableMessage ccheck pfcheck ()).isSome ∧
        AbstractHSViewChangeVote.CheckPrepareCertificateLocalizes ccheck
          pcertx ∧
        AbstractHSViewChangeVote.CheckPrepareCertificateConsistent pcertx
          asp.extra.pcerts →
      let res := (qy.nowSendableMessage ccheck pfcheck ()).get!
      match evt with
      | .message emsg esigs =>
        let vote := (pcall.vote emsg esigs).get!
        let pcerts :=
          if vote.pcert.isSome ∧ (pcertx vote.pcert.get!).isSome then
            ast.extra.pcerts ∪
                {(vote.pcert.get!, (pcertx vote.pcert.get!).get!)}
          else ast.extra.pcerts
        let pcert := pcall.vcertx ast.extra.priv pcertx res.2.2
        pcert.isSome ∧
        (res.2.1.isSome = pcert.get!.isSome) ∧
        (res.2.1.isSome → pcert.get!.get! = res.2.1.get!) ∧
        (pcert.get!.isNone → res.1.isNone) ∧
        (pcert.get!.isSome → (pcert.get!.get!, res.1) ∈ pcerts)
      | _ => True) := by
  intro pcall0 pcall rte iface pcall0' pcall' honest sys csys input
      ast qy hast asp
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hni : NodeInvar crypto codec st id n := by
    have := h2.1 id ⟨hd, hs⟩; simpa [hn] using this
  have hlenA : ast.nodes.length = st.nodes.length :=
    NodeStep.interpretNodes_length_n codec cparams st
  have hastn : ast.nodes[id]! = some (interpretNode codec cparams st id n) := by
    have := NodeStep.interpretNodes_get_n codec cparams st id hd; rw
        [hn] at this; exact this
  have hqy :
      qy = HSViewChangeVoteImplementation.interfaceHelper codec n input := by
    simp only [qy, iface, hn, Option.get!_some]
  have hsize : n.params.size = st.nodes.length := hni.2.2.1
  have haspnode : asp.node = interpretNode codec cparams st id n := by
    simp only [asp, AbstractHSViewChangeVote.proxy, hastn, Option.get!_some]
  have haspsize : asp.size = st.nodes.length := by
    simp only [asp, AbstractHSViewChangeVote.proxy, hlenA]
  have haspextra : asp.extra = ast.extra := rfl
  have hpriv : ast.extra.priv = interpretPrivate st.nodes st.sched.signed := rfl
  rw [hqy]
  cases evt with
  | message emsg esigs =>
    set Q := (HSViewChangeVoteImplementation.interfaceHelper codec n
        input).nowSendableMessage
      ccheck pfcheck () with hQdef
    have hverif :
        csys.verify = EnumeratedNetwork.verify crypto
            (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed := rfl
    have hval : ∀ src raw proof pcert,
        codec.dec emsg = some (.vote src raw proof) →
        codec.dec raw = some (.rawVote pcert) →
        src ∉ n.votes → src < st.nodes.length → esigs.length = 1 →
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed src
          raw esigs[0]! () →
        (pcert.isSome → (ccheck pcert.get! ()).isSome) →
        (n.vproof.isNone → pfcheck proof ()) →
        Quorum.supermajority st.nodes.length (n.voters.length + 1) →
        n.cert.isNone →
        let voters := n.voters ++ [(src, sendRec raw pcert esigs[0]!)]
        let vval : ViewValue :=
          if pcert.isSome then (ccheck pcert.get! ()).get! else none
        let votes := n.votes.insert src (sendRec raw pcert esigs[0]!, vval)
        let v := voters[HSViewChangeVoteImplementation.greatestCertificateIndex
          st.nodes.length voters]!.1
        Q = some ((votes.get! v).2, (votes.get! v).1.pcert,
          HSViewChangeVoteImplementation.encodeCertificate
            { voters := voters }) := by
      intro src raw proof pcert hdec hraw c1 c2 c3 hver hc hpf hq hcert
      obtain ⟨-, hidx, hlt, hge, -, -⟩ :=
        sendable_voters_facts crypto codec st id n src raw esigs[0]!
        pcert (if pcert.isSome then (ccheck pcert.get! ()).get! else none) hni
          c1 c2 hver hraw
        (by intro hp; simp [Option.isNone_iff_eq_none.mp hp])
      have :=
        sendable_eq (addr := addr) crypto codec st time n emsg esigs ccheck pfcheck src raw
        proof pcert hdec hraw c1 (by rw [hsize]; exact c2) c3 hver hc hpf
          (by rw [hsize]; exact hq) hcert
        (by rw [hsize]; simpa using hidx)
        (by
          rw [hsize]
          by_cases h : HSViewChangeVoteImplementation.greatestCertificateIndex
            st.nodes.length
            (n.voters ++ [(src, sendRec raw pcert esigs[0]!)]) < n.voters.length
          · exact Or.inl (hlt h).2.1
          · exact Or.inr (by rw [(hge h).2]))
      simp only [hsize] at this
      exact this
    have hF : Q.isSome → _ :=
      fun h => sendable_facts crypto (addr := addr) codec st time n emsg esigs ccheck pfcheck h
    have hsnode : ∀ v :
        AbstractHSViewChangeVote.Vote, pcall'.vote emsg esigs = some v →
        asp.snode =
          if v.src < ast.nodes.length then ast.nodes[v.src]! else none := by
      intro v hv
      simp only [asp, AbstractHSViewChangeVote.proxy, hv,
        Option.isSome_some, ↓reduceIte, Option.get!_some]
    have hmsent :
        asp.xz.msent =
          decide (AbstractHSViewChangeVote.MajoritySent ast.nodes) :=
        rfl
    have hrecv : asp.node.recv = n.cert.isSome := by rw [haspnode]; rfl
    have hvproof : asp.node.vproof = n.vproof := by rw [haspnode]; rfl
    have hiff : Q.isSome = true ↔
        AbstractHSViewChangeVote.MessageReceiveOk pcall' codec asp.size
        asp.xz.msent asp.extra.priv asp.node asp.snode id
          (.message emsg esigs) ccheck
        pfcheck := by
      constructor
      · intro hQ
        obtain ⟨src, raw, proof, pcert, hdec, hraw, c1, c2, c3, hver, hc, hpf,
            hq, hcert⟩ := hF hQ
        rw [hsize] at c2 hq
        have hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]! := by
          simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
          exact hver.1
        have hvote := vote_of_decode crypto codec emsg esigs src raw proof pcert
            hdec hraw c3 hvs
        have hmaj :=
          now_sendable_message_majoritySent crypto (addr := addr) codec cparams st time id
          (.message emsg esigs) ccheck pfcheck h1 h2 ⟨hd, hs⟩
          (by simp only [hn, Option.get!_some]; exact hQ)
        have hent := (NodeStep.enter_ok_iff_n crypto codec cparams st src raw
          esigs[0]! pcert proof asp.node pfcheck h1 h2 c2 hraw hvs).2
            ⟨hver, by rw [hvproof]; exact hpf⟩
        have hvnc := NodeStep.voteNewCertificate_is_some_n crypto codec st id n
          ccheck src raw esigs pcert hd hn hni c1 c2 c3 hraw
        simp only [AbstractHSViewChangeVote.MessageReceiveOk, hdec,
            Option.isSome_some, true_and]
        refine ⟨by rw [hvote]; rfl, ?_, ?_⟩
        · rw [hvote, haspsize]; exact c2
        rw [hvote, Option.get!_some]
        refine ⟨by rw [hmsent]; simpa using hmaj, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hsnode _ hvote]; exact hent
        · exact hc
        · rw [hrecv]; simpa using hcert
        · exact hvnc.trans hq
      · intro hR
        simp only [AbstractHSViewChangeVote.MessageReceiveOk] at hR
        obtain ⟨-, hvs0, hsrc0, hmsent0, ⟨hent0, hc0⟩, hrecv0, hvnc0⟩ := hR
        obtain ⟨src, raw, proof, pcert, hdec, hraw, c3, hvs, hvote⟩ :=
          vote_some crypto codec emsg esigs hvs0
        rw [hvote, Option.get!_some] at hsrc0 hc0 hvnc0 hent0
        simp only at hsrc0 hvnc0 hc0
        rw [haspsize] at hsrc0
        rw [hsnode _ hvote] at hent0
        obtain ⟨hver, hpf⟩ :=
          (NodeStep.enter_ok_iff_n crypto codec cparams st src raw esigs[0]!
          pcert proof asp.node pfcheck h1 h2 hsrc0 hraw hvs).1 hent0
        have c1 := voteNewCertificate_not_mem crypto codec st id n ccheck src
            raw esigs hn hvnc0
        have hvnc := NodeStep.voteNewCertificate_is_some_n crypto codec st id n
          ccheck src raw esigs pcert hd hn hni c1 hsrc0 c3 hraw
        replace hvnc0 :
            Quorum.supermajority st.nodes.length (n.voters.length + 1) :=
            hvnc ▸ hvnc0
        rw [hval src raw proof pcert hdec hraw c1 hsrc0 c3 hver hc0
          (by rw [← hvproof]; exact hpf)
          hvnc0 (by rw [hrecv] at hrecv0; simpa using hrecv0)]
        rfl
    refine ⟨hiff, ?_⟩
    by_cases hQ : Q.isSome = true
    swap
    · simp only [hQ, Bool.false_eq_true, false_implies, false_and, and_self]
    obtain ⟨src, raw, proof, pcert, hdec, hraw, c1, c2, c3, hver, hc, hpf, hq,
        hcert⟩ := hF hQ
    rw [hsize] at c2 hq
    have hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]! := by
      simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
      exact hver.1
    have hvote := vote_of_decode crypto codec emsg esigs src raw proof pcert
        hdec hraw c3 hvs
    set vval : ViewValue :=
      if pcert.isSome then (ccheck pcert.get! ()).get! else none with hvval
    obtain ⟨hinv, hidx, hlt, hge, hcard, hwf⟩ :=
      sendable_voters_facts crypto codec st id n src raw
      esigs[0]! pcert vval hni c1 c2 hver hraw
      (by intro hp; simp [hvval, Option.isNone_iff_eq_none.mp hp])
    have hQv := hval src raw proof pcert hdec hraw c1 c2 c3 hver hc hpf hq hcert
    simp only at hQv hinv hidx hlt hge hcard hwf
    set voters := n.voters ++ [(src, sendRec raw pcert esigs[0]!)] with hvoters
    set votes :=
        n.votes.insert src (sendRec raw pcert esigs[0]!, vval) with hvotes
    set idx0 := HSViewChangeVoteImplementation.greatestCertificateIndex
      st.nodes.length voters
      with hidx0
    set v := voters[idx0]!.1 with hv
    have hrec := hinv idx0 hidx
    obtain ⟨-, -, -, hrm⟩ := hrec
    have hraw0 : codec.dec voters[idx0]!.2.raw = some
          (HSViewChangeVoteImplementation.Message.rawVote
            voters[idx0]!.2.pcert) := hwf idx0 hidx
    rw [hraw0] at hrm
    obtain ⟨-, -, hres1, hres0⟩ := hrm
    simp only [← hv] at hres1 hres0
    have hpriv' : (interpretPrivate st.nodes st.sched.signed).nodes.length =
        st.nodes.length := rfl
    have hext : ∀ px : ValueCertificate → Option ViewValue,
        (∀ i, i < voters.length → voters[i]!.2.pcert.isSome →
            (px voters[i]!.2.pcert.get!).isSome) →
        extractPrepareCertificateHelper crypto codec
          (interpretPrivate st.nodes st.sched.signed) px
          (HSViewChangeVoteImplementation.encodeCertificate
              { voters := voters }) =
          some voters[idx0]!.2.pcert := by
      intro px hpx
      exact extractPrepareCertificateHelper_of_ok crypto codec _ px _
        { voters := voters }
        (certificate_encoding_invertible codec { voters := voters } hwf)
        (by rw [hpriv', hcard]; exact hq) hidx
        (fun i hi => ⟨(hinv i hi).2.1, (hinv i hi).1, hpx i hi⟩) _ hraw0
    have hvc : ∀ px, pcall'.vcertx ast.extra.priv px
        (HSViewChangeVoteImplementation.encodeCertificate
          { voters := voters }) =
        extractPrepareCertificateHelper crypto codec
          (interpretPrivate st.nodes st.sched.signed) px
          (HSViewChangeVoteImplementation.encodeCertificate
              { voters := voters }) := fun _ => rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hvn⟩ := _root_.id hni
    rw [hQv]
    simp only [Option.get!_some]
    refine ⟨fun _ => ?_,
        fun _ => HSViewChangeVoteImplementation.encodeCertificate_shape _, ?_⟩
    · rw [hres1]
      have he := hext (fun _ => some none) (by intro i _ _; rfl)
      have hs := checkViewProofSecure crypto codec cparams st h1 h2
        (HSViewChangeVoteImplementation.encodeCertificate { voters := voters })
          (fun _ => some none)
        (by show (pcall'.vcertx ast.extra.priv _ _).isSome = true; rw
             [hvc, he]; rfl)
      rw [hvc, he, Option.get!_some] at hs
      exact hs
    · rintro ⟨-, hloc, hcons⟩
      rw [hvote, Option.get!_some]
      simp only
      have hpx : ∀ i, i < voters.length → voters[i]!.2.pcert.isSome →
          (pcertx voters[i]!.2.pcert.get!).isSome := by
        intro i hi hp
        by_cases hlt' : i < n.voters.length
        · have hgi : voters[i]! = n.voters[i]! := by
            rw [getElem!_pos voters i hi, getElem!_pos n.voters i hlt']
            simp [voters, List.getElem_append_left hlt']
          have hw := hwf i hi
          have hold := hvn i hlt'
          obtain ⟨-, -, -, hm⟩ := hold
          rw [hgi] at hw hp ⊢
          rw [hw] at hm
          obtain ⟨-, hmem, hpc, -⟩ := hm
          obtain ⟨c, hcq⟩ := Option.isSome_iff_exists.mp hp
          rw [hcq] at hpc
          have := hcons _ (interpretPrepareCertificates_mem st.nodes id n _ c
              hd hn hmem hpc)
          rw [hcq, Option.get!_some]
          simp only at this
          rw [this]; rfl
        · have hieq : i = n.voters.length := by simp [voters] at hi; omega
          have hgi : voters[i]! = (src, sendRec raw pcert esigs[0]!) := by
            rw [getElem!_pos voters i hi]; simp [voters, hieq]
          rw [hgi] at hp ⊢
          simp only [sendRec] at hp ⊢
          rw [← hloc]
          exact hc hp
      have he := hext pcertx hpx
      rw [hvc, he, Option.get!_some]
      refine ⟨rfl, by rw [hres1], fun _ => by rw [hres1], hres0, ?_⟩
      intro hsome
      obtain ⟨c, hcq⟩ := Option.isSome_iff_exists.mp hsome
      rw [hcq, Option.get!_some]
      have hmemP : ∀ x, x ∈ ast.extra.pcerts →
          x ∈ (if pcert.isSome = true ∧ (pcertx pcert.get!).isSome = true then
            ast.extra.pcerts ∪ {(pcert.get!, (pcertx pcert.get!).get!)} else
              ast.extra.pcerts) := by
        intro x hx; split
        · exact Finset.mem_union_left _ hx
        · exact hx
      by_cases hlt' : idx0 < n.voters.length
      · obtain ⟨hgi, hmem, hne⟩ := hlt hlt'
        have hgv : votes.get! v = n.votes.get! v := by
          simp only [hvotes, Dafny.Map.get!,
              Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
        rw [hgv] at hres1 ⊢
        rw [hcq] at hres1
        apply hmemP
        exact interpretPrepareCertificates_mem st.nodes id n v c
            hd hn hmem hres1
      · obtain ⟨-, hgi⟩ := hge hlt'
        have hvs' : v = src := by rw [hv, hgi]
        have hpc : pcert = some c := by rw [hgi] at hcq; exact hcq
        have hgv : votes.get! v = (sendRec raw pcert esigs[0]!, vval) := by
          rw [hvs']; simp [hvotes, Dafny.Map.get!]
        rw [hgv]
        have hcc : (pcertx c).isSome = true := by
          rw [← hloc]; have :=
                        hc (by rw [hpc]; rfl); rw [hpc] at this; exact this
        simp only [hpc, Option.isSome_some, Option.get!_some, hcc,
            and_self, ↓reduceIte]
        apply Finset.mem_union_right
        simp only [Finset.mem_singleton, Prod.mk.injEq, true_and]
        simp only [hvval, hpc, Option.isSome_some, ↓reduceIte, Option.get!_some]
        rw [hloc]
  | _ =>
    simp [HSViewChangeVoteImplementation.interfaceHelper,
      HSViewChangeVoteImplementation.checkSendableMessage,
      HSViewChangeVoteImplementation.checkSendableMessageHelper, input,
        RuntimeLibrary.futureNone,
      AbstractHSViewChangeVote.MessageReceiveOk]

theorem step_honest_q {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) :
    EnumeratedNetwork.honestNodes (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      EnumeratedNetwork.honestNodes st.nodes := by
  have hl := NodeStep.ns_length_n (addr := addr) crypto codec st tr
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, hl]
  · intro i h1 h2
    have hi : i < st.nodes.length := by
      simpa [EnumeratedNetwork.honestNodes] using h2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    have := NodeStep.ns_is_some_n (addr := addr) crypto codec st tr i
    rwa [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at this

theorem sendable_value_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (emsg : Runtime.Message) (esigs : List Signature)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ)
    (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h : let honest := EnumeratedNetwork.honestNodes st.nodes
      let sys := idProcedures crypto addr honest st.sched.signed time
      let input : NodeRuntime.QueryInput LazySignature :=
        { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
          evt := .message emsg esigs }
      ((HSViewChangeVoteImplementation.interfaceHelper codec st.nodes[id]!.get!
        input).nowSendableMessage ccheck pfcheck ()).isSome) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
        evt := .message emsg esigs }
    let priv := interpretPrivate st.nodes st.sched.signed
    let vote := ((validator crypto codec).vote emsg esigs).get!
    ((HSViewChangeVoteImplementation.interfaceHelper codec st.nodes[id]!.get!
        input).nowSendableMessage ccheck pfcheck ()).get!.1 =
      ((validator crypto codec).voteNewCertificate ccheck priv id vote.src
          vote.raw esigs).get! ∧
    (validator crypto codec).Pcert' priv id emsg esigs ccheck pfcheck := by
  intro honest sys input priv vote
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hni : NodeInvar crypto codec st id n := by
    have := h2.1 id ⟨hd, hs⟩; simpa [hn] using this
  have hsize : n.params.size = st.nodes.length := hni.2.2.1
  simp only [hn, Option.get!_some] at h ⊢
  obtain ⟨src, raw, proof, pcert, hdec, hraw, c1, c2, c3, hver, hc,
      hpf, hq, hcert⟩ :=
    sendable_facts crypto (addr := addr) codec st time n emsg esigs ccheck pfcheck h
  rw [hsize] at c2 hq
  have hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]! := by
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
    exact hver.1
  have hvote :
      vote = { src := src, raw := raw, pcert := pcert, proof := proof } := by
    simp only [vote, vote_of_decode crypto codec emsg esigs src raw proof pcert
      hdec hraw c3 hvs, Option.get!_some]
  rw [hvote]
  obtain ⟨-, hidx, hlt, hge, -, -⟩ :=
    sendable_voters_facts crypto codec st id n src raw esigs[0]!
    pcert (if pcert.isSome then (ccheck pcert.get! ()).get! else none) hni
      c1 c2 hver hraw
    (by intro hp; simp [Option.isNone_iff_eq_none.mp hp])
  have hmem : (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])[
      HSViewChangeVoteImplementation.greatestCertificateIndex n.params.size
        (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])]!.1 ∈ n.votes ∨
      (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])[
      HSViewChangeVoteImplementation.greatestCertificateIndex n.params.size
        (n.voters ++ [(src, sendRec raw pcert esigs[0]!)])]!.1 = src := by
    rw [hsize]
    by_cases h :
      HSViewChangeVoteImplementation.greatestCertificateIndex st.nodes.length
      (n.voters ++ [(src, sendRec raw pcert esigs[0]!)]) < n.voters.length
    · exact Or.inl (hlt h).2.1
    · exact Or.inr (by rw [(hge h).2])
  rw [sendable_eq crypto (addr := addr) codec st time n emsg esigs ccheck pfcheck src raw proof
    pcert hdec hraw c1
    (by rw [hsize]; exact c2) c3 hver hc hpf (by rw [hsize]; exact hq) hcert
    (by rw [hsize]; simpa using hidx) hmem]
  rw [Option.get!_some]
  constructor
  · simp only [validator, voteNewCertificate, voteNewCertificateHelper, priv,
      interpretPrivate,
      hn, hd, Option.isSome_some, c2, c3, hraw, and_self, ↓reduceIte,
        Option.get!_some]
    have hvv : (if
        (if pcert.isSome = true then ccheck pcert.get! () else none).isSome =
        true then
        (if pcert.isSome = true then ccheck pcert.get! () else none).get! else
          none) =
        (if pcert.isSome = true then (ccheck pcert.get! ()).get! else none) :=
            by
      by_cases hp : pcert.isSome = true
      · simp [hp, hc hp]
      · simp [hp]
    rw [hvv]
    rw [hsize] at hmem ⊢
    simp only [sendRec] at hidx hmem ⊢
    generalize
        (if pcert.isSome = true then (ccheck pcert.get! ()).get! else none) = vv
    split_ifs with hcond
    · rfl
    · exfalso; apply hcond
      refine ⟨c1, hidx, ?_, hq⟩
      rw [Dafny.Map.mem_insert]
      exact hmem.symm
  · simp only [validator, AddPrepareCertificate, priv, interpretPrivate, hn, hd,
      Option.isSome_some, hdec, hraw, Option.get!_some, true_and]
    exact ⟨c1, by rw [hsize]; exact c2, c3, hver, hc, hpf⟩

theorem reachable_query_next_sendable_message {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let prog := @HSViewChangeVoteImplementation.program Buffer LazySignature
    let iface := @HSViewChangeVoteImplementation.interfaceHelper LazySignature

    let st' := EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr

    let pcall0 := validator crypto
    let pcall := pcall0 codec
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let time := match tr with
      | .local_ dest _ _ =>
          if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      | _ => 0
    let time' := match tr with
      | .local_ dest _ _ =>
          if dest ∈ st'.sched.donet then st'.sched.donet.get! dest else 0
      | _ => 0
    let sys := idProcedures crypto addr honest st.sched.signed time
    let sys' := idProcedures crypto addr honest st'.sched.signed time'
    let csys : NodeRuntime.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys.verify, hash := sys.hash }
    let csys' : NodeRuntime.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys'.verify, hash := sys'.hash }
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := csys, evt := evt }
    let input' : NodeRuntime.QueryInput LazySignature :=
        { sys := csys', evt := evt }
    let qy := iface codec st.nodes[id]!.get! input
    let qy' := iface codec st'.nodes[id]!.get! input'

    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    AbstractHSViewChangeVote.QueryValid (pcall0 codec) codec ast id evt qy ∧
    ast'.nodes[id]!.isSome
    →
    AbstractHSViewChangeVote.NowSendableMessageOk pcall codec ast' id evt
      ast'.nodes[id]!.get! qy'.nowSendableMessage := by
  intro prog iface st' pcall0 pcall honest time time' sys sys' csys csys' input
      input' qy qy' ast ast'
  rintro ⟨-, hsome'⟩
  have h2' : Invar crypto codec cparams st' :=
      reachable_invar crypto (addr := addr) codec cparams st tr h1 h2 hD
  have hl : st'.nodes.length = st.nodes.length :=
      NodeStep.ns_length_n crypto (addr := addr) codec st tr
  have hs' : st'.nodes[id]!.isSome := by
    rw
      [show st' = EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec)
      st tr from rfl, NodeStep.ns_is_some_n]; exact h3.2
  have hh : EnumeratedNetwork.honestNodes st'.nodes =
      EnumeratedNetwork.honestNodes st.nodes :=
      step_honest_q crypto (addr := addr) codec st tr
  have h3' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome :=
      ⟨by rw [hl]; exact h3.1, hs'⟩
  intro ccheck pfcheck pcertx
  have hc :=
    now_sendable_message_correspondence (addr := addr) crypto codec cparams st' time' id
    evt ccheck pfcheck pcertx h1 h2' h3' hsome'
  have hqeq : qy' = iface codec st'.nodes[id]!.get!
      { sys := { sign := (idProcedures crypto addr
                   (EnumeratedNetwork.honestNodes st'.nodes) st'.sched.signed
                   time').sign,
                 verify := (idProcedures crypto addr
                   (EnumeratedNetwork.honestNodes st'.nodes) st'.sched.signed
                   time').verify,
                 hash := crypto.hash },
        evt := evt } := by
    simp only [qy', input', csys', sys', sys, honest, hh]; rfl
  rw [hqeq]
  simp only at hc
  obtain ⟨hiff, hfresh, hshape, hcorr⟩ := hc
  refine ⟨hiff, ?_⟩
  intro hQ
  cases evt with
  | message emsg esigs =>
    obtain ⟨hv1, hpc⟩ :=
      sendable_value_ok crypto (addr := addr) codec cparams st' time' id emsg
      esigs ccheck pfcheck h2' h3' hQ
    refine ⟨hv1, hfresh hQ, hshape hQ, fun hlc => ?_⟩
    have := hcorr ⟨hQ, hlc⟩
    have hpc' : (validator crypto codec).Pcert' ast'.extra.priv id emsg esigs
        ccheck pfcheck := hpc
    simp only at this
    simp only [pcall, pcall0, iface, ast']
    have hpc'' : (validator crypto codec).Pcert'
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st').extra.priv
        id emsg esigs ccheck pfcheck := hpc
    simp only [AbstractHSViewChangeVote.proxy] at this ⊢
    simp only [hpc'', true_and]
    exact this
  | _ =>
    exfalso
    revert hQ
    simp [iface, HSViewChangeVoteImplementation.interfaceHelper,
      HSViewChangeVoteImplementation.checkSendableMessage,
      HSViewChangeVoteImplementation.checkSendableMessageHelper,
        RuntimeLibrary.futureNone]

theorem enter_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (time : Time)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (emsg : Runtime.Message) (esigs : List Signature)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
        evt := .message emsg esigs }
    let E :=
      (HSViewChangeVoteImplementation.interfaceHelper codec n
        input).nowEnterView ccheck pfcheck ()
    (E.isSome → n.vproof.isNone ∧
      ((∃ src raw proof pcert, codec.dec emsg = some (.vote src raw proof) ∧
        codec.dec raw = some (.rawVote pcert) ∧
        src ∉ n.votes ∧ src < n.params.size ∧ esigs.length = 1 ∧
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed src
          raw esigs[0]! () ∧
        pfcheck proof () ∧ E = some proof) ∨
       (∃ eproof, codec.dec emsg = some (.entry eproof) ∧
        pfcheck eproof () ∧ E = some eproof))) ∧
    (∀ src raw proof pcert, n.vproof.isNone →
      codec.dec emsg = some (.vote src raw proof) →
      codec.dec raw = some (.rawVote pcert) →
      src ∉ n.votes → src < n.params.size → esigs.length = 1 →
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed src
        raw esigs[0]! () →
      pfcheck proof () → E = some proof) := by
  intro honest sys input E
  have hconv : ∀ src raw proof pcert, n.vproof.isNone →
      codec.dec emsg = some (.vote src raw proof) →
      codec.dec raw = some (.rawVote pcert) →
      src ∉ n.votes → src < n.params.size → esigs.length = 1 →
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed src
        raw esigs[0]! () →
      pfcheck proof () → E = some proof := by
    intro src raw proof pcert hv hdec hraw c1 c2 c3 hver hpf
    have hvs : n.vproof.isSome = false := by simpa using hv
    have hg : (!decide (src ∈ n.votes) && decide (src < n.params.size) &&
        esigs.length == 1) = true := by simp [c1, c2, c3]
    have hvv : sys.verify src raw esigs[0]! () = true := hver
    simp only [E, input, HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.checkEnterView,
      HSViewChangeVoteImplementation.checkEnterViewHelper, hv, ↓reduceIte,
        hdec, hraw, hg, hvs,
      Bool.false_eq_true, hvv, hpf, Bool.and_self]
  have hsv : sys.verify = EnumeratedNetwork.verify crypto
      (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed := rfl
  constructor
  · intro h
    simp only [E, input, HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.checkEnterView,
      HSViewChangeVoteImplementation.checkEnterViewHelper] at h
    by_cases hv : n.vproof.isNone = true
    swap
    · simp [hv, RuntimeLibrary.futureNone] at h
    simp only [hv, ↓reduceIte] at h
    rcases hdec : codec.dec
        emsg with _ | (_ | ⟨src, raw, proof⟩ | eproof) <;> simp only [hdec] at h
    pick_goal 4
    · have hpf : pfcheck eproof () = true := by revert h; split_ifs <;> simp_all
      refine ⟨hv, Or.inr ⟨eproof, rfl, hpf, ?_⟩⟩
      simp only [E, input, HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.checkEnterView,
        HSViewChangeVoteImplementation.checkEnterViewHelper, hv, ↓reduceIte, hdec, hpf]
    rotate_left 2
    rcases hraw : codec.dec raw with _ | (⟨pcert⟩ | _) <;> simp only [hraw] at h
    rotate_left
    by_cases hg : (!decide (src ∈ n.votes) && decide (src < n.params.size) &&
        esigs.length == 1) = true
    · simp only [hg, ↓reduceIte] at h
      have hvs : n.vproof.isSome = false := by simpa using hv
      simp only [hvs, Bool.false_eq_true, ↓reduceIte] at h
      have hok :
          (sys.verify src raw esigs[0]! () && pfcheck proof ()) = true := by
        revert h; split_ifs with hh <;> simp_all
      simp only [hok, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq, decide_eq_false_iff_not] at hg hok
      obtain ⟨⟨c1, c2⟩, c3⟩ := hg
      refine ⟨hv, Or.inl ⟨src, raw, proof, pcert, rfl, hraw, c1, c2, c3,
          hok.1, hok.2, ?_⟩⟩
      exact hconv src raw proof pcert hv hdec hraw c1 c2 c3 hok.1 hok.2
    · simp [hg, RuntimeLibrary.futureNone] at h
    all_goals simp [RuntimeLibrary.futureNone] at h
  · exact hconv

theorem enter_view_correspondence {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (evt : Event) (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ)
    (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let pcall := validator crypto codec
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
        evt := evt }
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let qy :=
      HSViewChangeVoteImplementation.interfaceHelper codec st.nodes[id]!.get!
        input
    AbstractHSViewChangeVote.NowEnterViewOkAt pcall codec
      (AbstractHSViewChangeVote.proxy pcall ast evt ast.nodes[id]!.get!) evt
      (qy.nowEnterView ccheck pfcheck ()) ccheck pfcheck := by
  intro pcall honest sys input ast qy
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hni : NodeInvar crypto codec st id n := by
    have := h2.1 id ⟨hd, hs⟩; simpa [hn] using this
  have hastn : ast.nodes[id]! = some (interpretNode codec cparams st id n) := by
    have := NodeStep.interpretNodes_get_n codec cparams st id hd; rw
        [hn] at this; exact this
  have hlenA : ast.nodes.length = st.nodes.length :=
    NodeStep.interpretNodes_length_n codec cparams st
  have hsize : n.params.size = st.nodes.length := hni.2.2.1
  simp only [qy, hn, Option.get!_some, hastn]
  have hvproof : (AbstractHSViewChangeVote.proxy pcall ast evt
      (interpretNode codec cparams st id n)).node.vproof = n.vproof := rfl
  have hsize' : (AbstractHSViewChangeVote.proxy pcall ast evt
      (interpretNode codec cparams st id n)).size = st.nodes.length := by
    simp only [AbstractHSViewChangeVote.proxy, hlenA]
  cases evt with
  | message emsg esigs =>
    obtain ⟨hF, hC⟩ :=
        enter_facts crypto (addr := addr) codec st time n emsg esigs ccheck pfcheck
    have hsnode : ∀ v :
        AbstractHSViewChangeVote.Vote, pcall.vote emsg esigs = some v →
        (AbstractHSViewChangeVote.proxy pcall ast
          (.message emsg esigs) (interpretNode codec cparams st id n)).snode =
          if v.src < ast.nodes.length then ast.nodes[v.src]! else none := by
      intro v hv
      simp only [AbstractHSViewChangeVote.proxy, hv, Option.isSome_some,
        ↓reduceIte, Option.get!_some]
    simp only [AbstractHSViewChangeVote.NowEnterViewOkAt,
        AbstractHSViewChangeVote.AcceptVote, AbstractHSViewChangeVote.AcceptEntry]
    rw [hvproof, hsize']
    refine ⟨⟨fun hE => ?_, fun hR => ?_⟩, fun hE => ?_⟩
    · obtain ⟨hv, ⟨src, raw, proof, pcert, hdec, hraw, c1, c2, c3, hver,
          hpf, hEq⟩ | ⟨eproof, hdec, hpf, hEq⟩⟩ := hF hE
      swap
      · exact ⟨hv, Or.inr ⟨by simp [pcall, validator, hdec], hv,
          by simpa [pcall, validator, hdec] using hpf, by simp [hdec],
          by simp [pcall, validator, decodeVoteAnyway, hdec]⟩⟩
      rw [hsize] at c2
      have hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]! := by
        simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
        exact hver.1
      have hvote := vote_of_decode crypto codec emsg esigs src raw proof pcert
          hdec hraw c3 hvs
      refine
          ⟨hv, Or.inl ⟨by rw [hdec]; rfl, by
                   rw [hvote]; rfl, by rw [hvote]; exact c2, ?_⟩⟩
      rw [hvote, Option.get!_some, hsnode _ hvote]
      exact (NodeStep.enter_ok_iff_n crypto codec cparams st src raw
        esigs[0]! pcert proof
        _ pfcheck h1 h2 c2 hraw hvs).2 ⟨hver, fun _ => hpf⟩
    · obtain ⟨hv, hRv | ⟨he0, -, hpf0, -, -⟩⟩ := hR
      swap
      · rcases hdec : codec.dec emsg with _ | (_ | _ | eproof) <;>
          simp [pcall, validator, hdec] at he0
        simp [pcall, validator, hdec] at hpf0
        simp [input, HSViewChangeVoteImplementation.interfaceHelper,
          HSViewChangeVoteImplementation.checkEnterView,
          HSViewChangeVoteImplementation.checkEnterViewHelper, hv, hdec, hpf0]
      obtain ⟨-, hvs0, hsrc0, hent0⟩ := hRv
      obtain ⟨src, raw, proof, pcert, hdec, hraw, c3, hvs, hvote⟩ :=
        vote_some crypto codec emsg esigs hvs0
      rw [hvote, Option.get!_some] at hsrc0 hent0
      rw [hsnode _ hvote] at hent0
      obtain ⟨hver, hpf⟩ :=
        (NodeStep.enter_ok_iff_n crypto codec cparams st src raw esigs[0]!
        pcert proof _ pfcheck h1 h2 hsrc0 hraw hvs).1 hent0
      have c1 : src ∉ n.votes := by
        intro hm
        have h0 := hni.2.2.2.2.2.1 hv
        have hk : src ∈ n.votes.keys := by simpa using hm
        rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at h0
        rw [h0] at hk; simp at hk
      rw [hC src raw proof pcert hv hdec hraw c1 (by rw [hsize]; exact hsrc0)
          c3 hver (hpf hv)]
      rfl
    · obtain ⟨-, ⟨src, raw, proof, pcert, hdec, hraw, -, -, c3, hver, -, hEq⟩ |
          ⟨eproof, hdec, -, hEq⟩⟩ := hF hE
      swap
      · refine ⟨fun hAV => ?_, fun _ => ?_⟩
        · simp [pcall, validator, decodeVoteAnyway, hdec] at hAV
        · rw [hEq]; simp [pcall, validator, decodeVoteAnyway, hdec]
      have hvs : EnumeratedNetwork.ValidSig crypto src raw esigs[0]! := by
        simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
        exact hver.1
      have hvote := vote_of_decode crypto codec emsg esigs src raw proof pcert
          hdec hraw c3 hvs
      refine ⟨fun _ => ?_, fun hAE => ?_⟩
      · rw [hEq, hvote]; rfl
      · exfalso; simp [pcall, hvote] at hAE
  | _ =>
    simp [AbstractHSViewChangeVote.NowEnterViewOkAt, input,
      HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.checkEnterView,
      HSViewChangeVoteImplementation.checkEnterViewHelper,
        RuntimeLibrary.futureNone]

theorem reachable_query_next_enter_view {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let prog := @HSViewChangeVoteImplementation.program Buffer LazySignature
    let iface := @HSViewChangeVoteImplementation.interfaceHelper LazySignature

    let st' := EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr

    let pcall0 := validator crypto
    let pcall := pcall0 codec
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let time := match tr with
      | .local_ dest _ _ =>
          if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      | _ => 0
    let time' := match tr with
      | .local_ dest _ _ =>
          if dest ∈ st'.sched.donet then st'.sched.donet.get! dest else 0
      | _ => 0
    let sys := idProcedures crypto addr honest st.sched.signed time
    let sys' := idProcedures crypto addr honest st'.sched.signed time'
    let csys : NodeRuntime.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys.verify, hash := sys.hash }
    let csys' : NodeRuntime.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys'.verify, hash := sys'.hash }
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := csys, evt := evt }
    let input' : NodeRuntime.QueryInput LazySignature :=
        { sys := csys', evt := evt }
    let qy := iface codec st.nodes[id]!.get! input
    let qy' := iface codec st'.nodes[id]!.get! input'

    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    AbstractHSViewChangeVote.QueryValid (pcall0 codec) codec ast id evt qy ∧
    ast'.nodes[id]!.isSome
    →
    AbstractHSViewChangeVote.NowEnterViewOk pcall codec ast' evt
      ast'.nodes[id]!.get! qy'.nowEnterView := by
  intro prog iface st' pcall0 pcall honest time time' sys sys' csys csys' input
      input' qy qy' ast ast'
  rintro ⟨-, hsome'⟩
  have h2' : Invar crypto codec cparams st' :=
      reachable_invar crypto (addr := addr) codec cparams st tr h1 h2 hD
  have hl : st'.nodes.length = st.nodes.length :=
      NodeStep.ns_length_n crypto (addr := addr) codec st tr
  have hs' : st'.nodes[id]!.isSome := by
    rw
      [show st' = EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec)
      st tr from rfl, NodeStep.ns_is_some_n]; exact h3.2
  have hh : EnumeratedNetwork.honestNodes st'.nodes =
      EnumeratedNetwork.honestNodes st.nodes :=
    step_honest_q crypto (addr := addr) codec st tr
  have h3' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome :=
      ⟨by rw [hl]; exact h3.1, hs'⟩
  intro ccheck pfcheck
  have hc :=
      enter_view_correspondence (addr := addr) crypto codec cparams st' time' id evt ccheck
      pfcheck h1 h2' h3'
  have hqeq : qy' = iface codec st'.nodes[id]!.get!
      { sys := { sign := (idProcedures crypto addr
                   (EnumeratedNetwork.honestNodes st'.nodes) st'.sched.signed
                   time').sign,
                 verify := (idProcedures crypto addr
                   (EnumeratedNetwork.honestNodes st'.nodes) st'.sched.signed
                   time').verify,
                 hash := crypto.hash },
        evt := evt } := by
    simp only [qy', input', csys', sys', sys, honest, hh]; rfl
  rw [hqeq]
  exact hc

theorem async_future_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (priv : Private)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pcertx : ValueCertificate → Option ViewValue)
    (hloc : AbstractHSViewChangeVote.CheckPrepareCertificateLocalizes ccheck
        pcertx) (cert : HSViewChangeVoteImplementation.Certificate) (i : Nat)
    (hi : i < cert.voters.length) :
    let verify :=
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes priv.nodes)
        priv.signed
    let fut := (HSViewChangeVoteImplementation.asyncVerifyCertificateSigs
      ccheck codec verify priv.nodes.length cert)[i]! ()
    (fut.isSome ↔ ExtractPrepareCertificateVoterOk crypto priv pcertx cert i) ∧
    (fut.isSome → fut.get! = if cert.voters[i]!.2.pcert.isSome then
      some ((pcertx cert.voters[i]!.2.pcert.get!).get!,
          cert.voters[i]!.2.pcert.get!) else none) := by
  intro verify fut
  have hfut : fut = (if cert.voters[i]!.1 ≥ priv.nodes.length then none
      else if verify cert.voters[i]!.1 cert.voters[i]!.2.raw
          cert.voters[i]!.2.sig () then
        (if cert.voters[i]!.2.pcert.isNone then some none
         else if (pcertx cert.voters[i]!.2.pcert.get!).isSome then
           some (some ((pcertx cert.voters[i]!.2.pcert.get!).get!,
               cert.voters[i]!.2.pcert.get!))
         else none)
      else none) := by
    simp only [fut, HSViewChangeVoteImplementation.asyncVerifyCertificateSigs]
    rw [Dafny.Seq.getElem!_gen _ _ i hi, getElem!_pos cert.voters i hi]
    rcases hp : (cert.voters[i]'hi).2.pcert with _ | c
    · simp
    · simp [← hloc c]
  simp only [ExtractPrepareCertificateVoterOk]
  rw [hfut]
  simp only [hi, forall_const]
  generalize cert.voters[i]! = vr
  obtain ⟨s, ⟨raw, pc, sig⟩⟩ := vr
  simp only [verify]
  rcases pc with _ | c
  · by_cases h1 : s < priv.nodes.length
    · by_cases h2 : EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes priv.nodes)
          priv.signed s raw sig ()
      · simp [h1, h2, Nat.not_le.mpr h1]
      · simp [h1, h2, Nat.not_le.mpr h1]
    · simp [h1, Nat.le_of_not_lt h1]
  · by_cases h1 : s < priv.nodes.length
    · by_cases h2 : EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes priv.nodes)
          priv.signed s raw sig ()
      · by_cases h3 : (pcertx c).isSome
        · simp [h1, h2, h3, Nat.not_le.mpr h1]
        · simp [h1, h2, h3, Nat.not_le.mpr h1]
      · simp [h1, h2, Nat.not_le.mpr h1]
    · simp [h1, Nat.le_of_not_lt h1]

theorem checkViewProofLocalizes_correspondence {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (evt : Event) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let pcall0 := validator crypto
    let pcall := pcall0 codec

    let _rte := refinement crypto addr
    let iface := @HSViewChangeVoteImplementation.interfaceHelper LazySignature

    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let csys : NodeRuntime.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys.verify, hash := sys.hash }
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := csys, evt := evt }
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    let qy := iface codec st.nodes[id]!.get! input

    ast.nodes[id]!.isSome
    →
    AbstractHSViewChangeVote.CheckViewProofLocalizes ast.extra.priv pcall.vcertx
      qy.checkReceivedMessage := by
  intro pcall0 pcall rte iface honest sys csys input ast qy _
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hni : NodeInvar crypto codec st id n := by
    have := h2.1 id ⟨hd, hs⟩; simpa [hn] using this
  have hsize : n.params.size = st.nodes.length := hni.2.2.1
  have _ := h1
  intro pcertx ccheck vproof hloc
  set priv := interpretPrivate st.nodes st.sched.signed with hpriv
  have hpc : pcall.vcertx ast.extra.priv pcertx vproof =
      extractPrepareCertificateHelper crypto codec priv pcertx vproof := rfl
  have hqy : qy.checkReceivedMessage ccheck vproof () =
      HSViewChangeVoteImplementation.checkReceivedMessageHelper codec n input
        ccheck vproof () := by
    simp only [qy, iface, hn, Option.get!_some,
      HSViewChangeVoteImplementation.interfaceHelper,
      HSViewChangeVoteImplementation.checkReceivedMessage]
  have hver :
      input.sys.verify = EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes priv.nodes)
      priv.signed := rfl
  simp only
  rw [hpc, hqy]
  unfold HSViewChangeVoteImplementation.checkReceivedMessageHelper
      extractPrepareCertificateHelper
  rcases hc :
      HSViewChangeVoteImplementation.decodeCertificate codec vproof with
        _ | cert
  · simp [RuntimeLibrary.futureNone]
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.get!_some]
  unfold HSViewChangeVoteImplementation.verifyCertificate
  rw [hsize, hver]
  have hN : priv.nodes.length = st.nodes.length := rfl
  rw [← hN]
  have hall : (HSViewChangeVoteImplementation.resolveAllFutures
      (HSViewChangeVoteImplementation.asyncVerifyCertificateSigs ccheck codec
        (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
          priv.nodes.length
        cert)).isSome ↔
          ExtractPrepareCertificateAllVotersOk crypto priv pcertx cert := by
    rw [← resolveFutures_all_some]
    constructor
    · intro h idx
      by_cases hi : idx < cert.voters.length
      · exact ((async_future_at crypto codec priv ccheck pcertx hloc
          cert idx hi).1).1
          (h idx
              (by simpa
                   [HSViewChangeVoteImplementation.asyncVerifyCertificateSigs]
                   using hi))
      · intro hi'; exact absurd hi' hi
    · intro h idx hi
      have hi' : idx < cert.voters.length := by
        simpa [HSViewChangeVoteImplementation.asyncVerifyCertificateSigs]
          using hi
      exact ((async_future_at crypto codec priv ccheck pcertx hloc cert idx
          hi').1).2 (h idx)
  by_cases hsup : Quorum.supermajority priv.nodes.length
    (HSViewChangeVoteImplementation.voterIDs cert.voters).card = true
  swap
  · simp [hsup, RuntimeLibrary.futureNone]
  by_cases hidx :
      HSViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
      cert.voters < cert.voters.length
  swap
  · simp [hsup, Nat.le_of_not_lt hidx, RuntimeLibrary.futureNone]
  have hfa := async_future_at crypto codec priv ccheck pcertx hloc cert
      (HSViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
      cert.voters) hidx
  simp only at hfa
  simp only [hsup, not_true_eq_false, ↓reduceIte, ge_iff_le,
    Nat.not_le.mpr hidx, ↓reduceDIte,
    Bool.not_true, Bool.false_eq_true, getElem!_pos cert.voters
      (HSViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
        cert.voters) hidx] at hfa ⊢
  generalize hvoter :
      cert.voters[(HSViewChangeVoteImplementation.greatestCertificateIndex
      priv.nodes.length cert.voters)] = voter at hfa ⊢
  rcases hraw : codec.dec voter.2.raw with _ | (⟨p⟩ | _ | _)
  · simp [RuntimeLibrary.futureNone]
  swap
  · simp [RuntimeLibrary.futureNone]
  swap
  · simp [RuntimeLibrary.futureNone]
  by_cases hok : ExtractPrepareCertificateAllVotersOk crypto priv pcertx cert
  swap
  · have hn' : HSViewChangeVoteImplementation.resolveAllFutures
        (HSViewChangeVoteImplementation.asyncVerifyCertificateSigs ccheck codec
          (EnumeratedNetwork.verify crypto
            (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
            priv.nodes.length
          cert) = none := by
      rcases h : HSViewChangeVoteImplementation.resolveAllFutures _ with _ | fs
      · rfl
      · exact absurd (hall.1 (by rw [h]; rfl)) hok
    simp [hok, hn', RuntimeLibrary.futureNone]
  have hs1 := hall.2 hok
  obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.mp hs1
  have hat := (resolveFutures_all_some_at _
      (HSViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
      cert.voters) hs1 (by
    simpa [HSViewChangeVoteImplementation.asyncVerifyCertificateSigs]
        using hidx)).2.2
  simp only [hfs, Option.get_some] at hat
  have hokI := hok
      (HSViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
      cert.voters) hidx
  simp only [getElem!_pos cert.voters
      (HSViewChangeVoteImplementation.greatestCertificateIndex priv.nodes.length
      cert.voters) hidx, hvoter] at hokI
  have hFs := hfa.1.2 (hok
      (HSViewChangeVoteImplementation.greatestCertificateIndex
      priv.nodes.length cert.voters))
  have hF :
      fs[HSViewChangeVoteImplementation.greatestCertificateIndex
        priv.nodes.length cert.voters]! = if voter.2.pcert.isSome = true then
      some ((pcertx voter.2.pcert.get!).get!, voter.2.pcert.get!) else
        none := by
    rw [← hfa.2 hFs, ← hat]
    rw [getElem!_pos fs
        (HSViewChangeVoteImplementation.greatestCertificateIndex
          priv.nodes.length cert.voters) (by
      have := HSViewChangeVoteImplementation.resolveAllFutures_length _ fs hfs
      simp [HSViewChangeVoteImplementation.asyncVerifyCertificateSigs]
          at this; omega)]
    rw [List.getElem?_eq_getElem, Option.get!_some]
  simp only [hok, Option.isSome_some, true_and, and_self, ↓reduceIte, hfs,
    RuntimeLibrary.futureSome, Option.get!_some, hF]
  rcases hp : voter.2.pcert with _ | c
  · simp
  · have hx := hokI.2.2 (by rw [hp]; rfl)
    rw [hp] at hx
    simp only [Option.get!_some] at hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    simp [hv]

theorem sendable_ok_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (evt : Event) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let pcall := validator crypto codec
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
        evt := evt }
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractHSViewChangeVote.NowSendableMessageOk pcall codec ast id evt
      ast.nodes[id]!.get!
      (HSViewChangeVoteImplementation.interfaceHelper codec st.nodes[id]!.get!
          input).nowSendableMessage := by
  intro pcall honest sys input ast
  have hsome : ast.nodes[id]!.isSome := by
    have := NodeStep.interpretNodes_get_n codec cparams st id h3.1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [hn] at this; simp only [ast, ProofBuilder.interpretStateExtra, this];
                rfl
  intro ccheck pfcheck pcertx
  have hc := now_sendable_message_correspondence (addr := addr) crypto codec cparams st time id
    evt ccheck pfcheck pcertx h1 h2 h3 hsome
  obtain ⟨hiff, hfresh, hshape, hcorr⟩ := hc
  refine ⟨hiff, ?_⟩
  intro hQ
  cases evt with
  | message emsg esigs =>
    obtain ⟨hv1, hpc⟩ := sendable_value_ok crypto (addr := addr) codec cparams st time id emsg
      esigs ccheck pfcheck h2 h3 hQ
    refine ⟨hv1, hfresh hQ, hshape hQ, fun hlc => ?_⟩
    have := hcorr ⟨hQ, hlc⟩
    simp only [pcall, ast, AbstractHSViewChangeVote.proxy] at this ⊢
    have hpc'' : (validator crypto codec).Pcert'
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).extra.priv
        id emsg esigs ccheck pfcheck := hpc
    simp only [hpc'', true_and]
    exact this
  | _ =>
    exfalso
    revert hQ
    simp [HSViewChangeVoteImplementation.interfaceHelper,
      HSViewChangeVoteImplementation.checkSendableMessage,
      HSViewChangeVoteImplementation.checkSendableMessageHelper,
        RuntimeLibrary.futureNone]

theorem queryValid_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (time : Time) (id : NodeID)
    (evt : Event) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let sys := idProcedures crypto addr honest st.sched.signed time
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sys.sign, verify := sys.verify, hash := sys.hash },
        evt := evt }
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractHSViewChangeVote.QueryValid ((validator crypto) codec)
      codec ast id evt (HSViewChangeVoteImplementation.interfaceHelper codec
          st.nodes[id]!.get! input) := by
  intro honest sys input ast
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hni : NodeInvar crypto codec st id n := by
    have := h2.1 id ⟨hd, hs⟩; simpa [hn] using this
  have hastn : ast.nodes[id]! = some (interpretNode codec cparams st id n) := by
    have := NodeStep.interpretNodes_get_n codec cparams st id hd; rw
        [hn] at this; exact this
  have hsome : ast.nodes[id]!.isSome := by rw [hastn]; rfl
  simp only [AbstractHSViewChangeVote.QueryValid,
      AbstractHSViewChangeVote.QueryValidHelper]
  refine ⟨?_, (forall_honestNode_iff_get! _ _ _).2 fun _ =>
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    privateViewProofCheckMonotonic_ok crypto codec,
    voteNewCertificateEquivalent_ok codec,
      addPrepareCertificateEquivalent_ok crypto codec⟩
  · simp only [hn, Option.get!_some,
      HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.getView]
    exact hni.2.1
  · intro ccheck pfcheck
    exact enter_view_correspondence crypto (addr := addr) codec cparams st time id evt ccheck
        pfcheck h1 h2 ⟨hd, hs⟩
  · exact sendable_ok_at crypto (addr := addr) codec cparams st time id evt h1 h2 ⟨hd, hs⟩
  · simp [hn, hastn, HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.getCertificateImpl,
      interpretNode]
  · simp [hn, hastn, HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.checkTimedOut,
      interpretNode]
  · simp [hn, hastn, HSViewChangeVoteImplementation.interfaceHelper,
        HSViewChangeVoteImplementation.checkCurrent,
      interpretNode]
  · exact checkViewProofLocalizes_correspondence crypto (addr := addr) codec cparams st time id
      evt h1 h2 ⟨hd, hs⟩ hsome
  · exact checkViewProofSecure crypto codec cparams st h1 h2

theorem reachable_query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h : Codec.Invertible codec) :
    let rte := refinementP crypto addr
    let prog := @HSViewChangeVoteImplementation.program Buffer LazySignature
    let iface := @HSViewChangeVoteImplementation.interface LazySignature
    let vx := AbstractHSViewChangeVote.spec (Private := Private)
      (Message := HSViewChangeVoteImplementation.Message) (Nonce := Nonce)
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec cparams
      rte.refst rte.refn rte.reftr rte.Invar prog
        (vx.Qyp crypto codec (validator crypto)) iface
        AbstractHSViewChangeVote.ContextStep st tr id evt := by
  intro rte prog iface vx
  rintro ⟨⟨h2, hD⟩, hd, hs, _⟩ _
  have hinv : Invar crypto codec cparams st := h2
  have h2' := reachable_invar crypto (addr := addr) codec cparams st tr h hinv hD
  have hD' := nodesAtDir_next crypto (addr := addr) codec st tr hD
  have hl := NodeStep.ns_length_n crypto (addr := addr) codec st tr
  have hs' := NodeStep.ns_is_some_n crypto (addr := addr) codec st tr id
  rw [hs] at hs'
  have hh := step_honest_q crypto (addr := addr) codec st tr
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
  have hq := queryValid_at crypto (addr := addr) codec cparams
    (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr)
    (if id ∈ (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      tr).sched.donet then (EnumeratedNetwork.nextState crypto
                             addr (HSViewChangeVoteImplementation.program.handle
      codec) st tr).sched.donet.get! id else 0) id evt h h2'
                             ⟨by rw [hl]; exact hd, hs'⟩
  simp only [hn', Option.get!_some, hh] at hq
  split
  · next n'' hn'' =>
    have e : n'' = n' := Option.some.inj (hn''.symm.trans hn')
    subst e
    have hI := interface_procedures_at crypto (addr := addr) codec _ hD' id _ hn'
      (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).sched.signed
      EnumeratedNetwork.sign evt
    simp only [hh] at hI
    simp only [iface, prog, EnumeratedNetwork.procedures, hI]
    exact hq
  · next hn'' => exact absurd (hn''.symm.trans hn') (by simp)

theorem checkPrepareCertificateEquivalence_symmetric
    (a : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (b : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h : AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence a b) :
    AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence b a := by
  intro pcert
  exact (h pcert).symm

theorem checkReceivedMessageEquivalence_at
    (c : HSViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate)))
    (c' : HSViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate)))
    (checkp : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkp' : HSViewChangeVoteAPI.CheckPrepareCertificateQ) (pf : ViewProof)
    (h1 : AbstractHSViewChangeVote.CheckReceivedMessageEquivalence c c')
    (h2 : AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence
        checkp checkp') : c checkp pf () = c' checkp' pf () :=
  h1 checkp checkp' h2 pf

theorem checkReceivedMessageEquivalence_symmetric
    (c : HSViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate)))
    (c' : HSViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate)))
    (h : AbstractHSViewChangeVote.CheckReceivedMessageEquivalence c c') :
    AbstractHSViewChangeVote.CheckReceivedMessageEquivalence c' c := by
  intro checkp checkp' hp pf
  exact (checkReceivedMessageEquivalence_at c c' checkp' checkp pf h
    (checkPrepareCertificateEquivalence_symmetric checkp checkp' hp)).symm

theorem queryEquivalence_symmetric (x : HSViewChangeVoteAPI.Query)
    (y : HSViewChangeVoteAPI.Query)
    (h : AbstractHSViewChangeVote.QueryEquivalence x y) :
    AbstractHSViewChangeVote.QueryEquivalence y x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1.symm, h2.symm, h3.symm, ?_, ?_, h6.symm, ?_⟩
  · intro checkp checkp' checkv checkv' ⟨hp, hv⟩
    exact (h4 checkp' checkp checkv' checkv
      ⟨checkPrepareCertificateEquivalence_symmetric _ _ hp, fun pf =>
          (hv pf).symm⟩).symm
  · intro checkp checkp' checkv checkv' ⟨hp, hv⟩
    exact (h5 checkp' checkp checkv' checkv
      ⟨checkPrepareCertificateEquivalence_symmetric _ _ hp, fun pf =>
          (hv pf).symm⟩).symm
  · exact checkReceivedMessageEquivalence_symmetric _ _ h7

theorem queryEquivalence_transitive (x : HSViewChangeVoteAPI.Query)
    (y : HSViewChangeVoteAPI.Query) (z : HSViewChangeVoteAPI.Query)
    (h1 : AbstractHSViewChangeVote.QueryEquivalence x y)
    (h2 : AbstractHSViewChangeVote.QueryEquivalence y z) :
    AbstractHSViewChangeVote.QueryEquivalence x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, ?_, ?_, a6.trans b6, ?_⟩
  · intro checkp checkp' checkv checkv' hpv
    exact (a4 checkp checkp' checkv checkv' hpv).trans
      (b4 checkp' checkp' checkv' checkv' ⟨fun _ => rfl, fun _ => rfl⟩)
  · intro checkp checkp' checkv checkv' hpv
    exact (a5 checkp checkp' checkv checkv' hpv).trans
      (b5 checkp' checkp' checkv' checkv' ⟨fun _ => rfl, fun _ => rfl⟩)
  · intro checkp checkp' hp pf
    exact (a7 checkp checkp' hp pf).trans (b7 checkp' checkp' (fun _ => rfl) pf)

theorem reachable_equivalence_relation :
    Equivalence_.Relation AbstractHSViewChangeVote.QueryEquivalence := by
  refine ⟨fun x y =>
      ⟨queryEquivalence_symmetric x y, queryEquivalence_symmetric y x⟩, ?_⟩
  intro x y z ⟨h1, h2⟩
  exact queryEquivalence_transitive x y z h1 h2

end HSViewChangeRemoveNetwork
