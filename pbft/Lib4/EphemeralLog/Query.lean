import Lib4.EphemeralLog.Side

open Runtime (NodeID Event Signature Future)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

theorem nodesOverNat_at_q (nodes : List (Option Node)) (k : SeqNum)
    (id : Nat) (hid : id < nodes.length) (hs : nodes[id]!.isSome)
    (hm : Dafny.IMap.Mem nodes[id]!.get! k) :
    id < (ProofBuilder.nodesOverNat nodes k).length ∧
    (ProofBuilder.nodesOverNat nodes k)[id]! =
      some (nodes[id]!.get! k).get! := by
  have hlen : id < (ProofBuilder.nodesOverNat nodes k).length := by
    simpa [ProofBuilder.nodesOverNat] using hid
  refine ⟨hlen, ?_⟩
  rw [getElem!_pos (ProofBuilder.nodesOverNat nodes k) id hlen]
  rw [getElem!_pos nodes id hid] at hs hm ⊢
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.gen, Fin.getElem_fin,
      List.getElem_ofFn]
  cases hn : nodes[id] with
  | none => rw [hn] at hs; simp at hs
  | some m =>
    rw [hn] at hm
    simp only [Option.get!_some] at hm ⊢
    simp only [hm, Dafny.IMap.get, dite_true]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
    simp [hv]

theorem entry_queryValid {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (h2 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy)
    (k : SeqNum) (e : AbstractEphemeralBroadcast.ExtraState P)
    (he : st.extra k = some e) :
    AbstractEphemeralBroadcast.QueryValidHelper
      (pcall0 (JoinProgram.codecAt codec k)) crypto
      (JoinProgram.codecAt codec k)
      ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes k⟩
      id (JoinProgram.eventFor k codec.dec evt) (qy.fn k) := by
  obtain ⟨h, hv⟩ := h2 k
  have : Dafny.IMap.get st.extra k h = e := by
    have := Dafny.IMap.get_eq _ _ h
    rw [he] at this
    exact (Option.some.inj this).symm
  rw [this] at hv
  exact hv

theorem get_prepare_certificate_scan_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (num : SeqNum) (budget : Nat) (h1 : InvarAt st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    let node := st.nodes[id]!.get!
    let r := nodePrepareHelper node num budget
    EphemeralLogImplementation.getPrepareCertificateHelper qy num budget
      = r := by
  intro node r
  induction budget generalizing num with
  | zero =>
    simp only [r]
    rw [EphemeralLogImplementation.getPrepareCertificateHelper.eq_def,
        nodePrepareHelper]
    simp
  | succ b ih =>
    have hm : Dafny.IMap.Mem node num := h1.2.1 id num h2
    simp only [r]
    rw [EphemeralLogImplementation.getPrepareCertificateHelper.eq_def,
      nodePrepareHelper_succ node num b hm]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih (num+1)]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 num)
    have hq :=
        entry_queryValid pcall0 crypto codec aparams st id evt qy h3 num e he
    obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes num id h2.1 h2.2 hm
    have hq2 := (hq.2.1 _ (honestNode_iff_get!.2 ⟨hl, by rw [hat]; rfl, rfl⟩)).1
    simp only [hat, Option.get!_some] at hq2
    rw [hq2]

theorem nodesOverNat_some (nodes : List (Option Node)) (k : SeqNum)
    (idx : Nat) (h1 : idx < (ProofBuilder.nodesOverNat nodes k).length)
    (h2 : (ProofBuilder.nodesOverNat nodes k)[idx]!.isSome) :
    idx < nodes.length ∧ nodes[idx]!.isSome := by
  have hid : idx < nodes.length := by simpa [ProofBuilder.nodesOverNat] using h1
  refine ⟨hid, ?_⟩
  rw [getElem!_pos _ idx h1] at h2
  rw [getElem!_pos _ idx hid]
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.gen, Fin.getElem_fin,
      List.getElem_ofFn] at h2
  revert h2; split <;> simp_all

theorem entry_intact_at_aux {P : Type} (st : State P) (num : SeqNum)
    (h1 : InvarAt st) (h2 : EntriesIntact st) : Dafny.IMap.Mem st.extra num ∧
    AbstractEphemeralBroadcast.NoneRetiredNodes
      (ProofBuilder.nodesOverNat st.nodes num) := by
  refine ⟨h1.1 num, ?_⟩
  · rw [AbstractEphemeralBroadcast.noneRetiredNodes_iff]
    intro idx ⟨hl, hs⟩
    obtain ⟨hid, hsi⟩ := nodesOverNat_some st.nodes num idx hl hs
    have hm := h1.2.1 idx num ⟨hid, hsi⟩
    obtain ⟨-, hat⟩ := nodesOverNat_at_q st.nodes num idx hid hsi hm
    rw [hat, Option.get!_some]
    exact h2 idx num ⟨hid, hsi, hm⟩

theorem entry_intact_of {P : Type} (st : State P)
    (num : SeqNum) (h1 : InvarAt st) (h2 : EntriesIntact st)
    (e : AbstractEphemeralBroadcast.ExtraState P) :
    AbstractEphemeralBroadcast.NoneRetiredNodes
      (ProofBuilder.nodesOverNat st.nodes num) :=
  (entry_intact_at_aux st num h1 h2).2

theorem cert_value_route {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (cert : ValueCertificate)
    (h : (interpretCertValue pcall0 codec (interpretPrivate st) cert).isSome) :
    ∃ (v : Message M) (e : AbstractEphemeralBroadcast.ExtraState P),
      codec.dec cert.votedata = some v ∧ st.extra v.1 = some e ∧
      interpretCertValue pcall0 codec (interpretPrivate st) cert =
        (pcall0 (JoinProgram.codecAt codec v.1)).certx e.priv cert := by
  unfold interpretCertValue at h ⊢
  simp only [interpretPrivate] at h ⊢
  split at h
  · simp at h
  next v hv =>
    split at h
    · simp at h
    next e he => exact ⟨v, e, hv, he, rfl⟩

theorem send_held_in_values {P : Type} (st : State P) (h1 : InvarAt st)
    (num : SeqNum)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra num = some e)
    (hsph : AbstractEphemeralBroadcast.SendProofHeld
      (⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
        st.nodes num⟩ :
        AbstractEphemeralBroadcast.State P)) (hs : e.send.isSome) :
    ∃ pf : ViewProof, (e.send.get!.1, pf) ∈ entryValues st.extra st.nodes := by
  cases hp : e.send.get!.2 with
  | some pf =>
    refine ⟨pf, Or.inl ⟨num, ?_⟩⟩
    simp [he, hs, hp]
  | none =>
    obtain ⟨idx, hl, hsm, hpr, hpv⟩ :=
        ((AbstractEphemeralBroadcast.sendProofHeld_iff _).1 hsph)
        ⟨hs, by simp [hp]⟩
    obtain ⟨hid, hsi⟩ := nodesOverNat_some st.nodes num idx hl hsm
    have hm := h1.2.1 idx num ⟨hid, hsi⟩
    obtain ⟨-, hat⟩ := nodesOverNat_at_q st.nodes num idx hid hsi hm
    simp only [hat, Option.get!_some] at hpr hpv
    refine ⟨(st.nodes[idx]!.get! num).get!.precv.get!.2,
      Or.inr (Or.inl ⟨idx, num, hid, hsi, hm, hpr, hpv, rfl⟩)⟩

theorem cert_value_current_view_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    let certx := (interpretPrivateCall pcall0 codec).certx
    let priv := interpretPrivate st
    let view := (interpretParams st.extra).view
    ∀ cert : ValueCertificate, (certx priv cert).isSome → cert.view = view := by
  intro certx priv view cert hc
  obtain ⟨v, e, hv, he, heq⟩ := cert_value_route pcall0 codec st cert hc
  have hq :=
      entry_queryValid pcall0 crypto codec aparams st id evt qy h2 v.1 e he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcv, -⟩ := hq
  have hc' :
      ((pcall0 (JoinProgram.codecAt codec v.1)).certx e.priv cert).isSome := by
    rw [← heq]; exact hc
  have := hcv cert hc'
  rw [this]
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h1.1 0)
  have hu := h1.2.2 v.1
  simp only [theEntry, he, he0] at hu
  simp only [view, interpretParams, he0, hu]

theorem cert_value_at_sentry_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (h3 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    let apcall := interpretPrivateCall pcall0 codec
    let priv := interpretPrivate st
    ∀ cert : ValueCertificate,
      (apcall.certx priv cert).isSome ∧ apcall.entryx priv cert = some theEntry
      → (entrySend st.extra).isSome ∧
        apcall.certx priv cert = some (entrySend st.extra).get!.1 := by
  intro apcall priv cert ⟨hc, hent⟩
  obtain ⟨v, e, hv, he, heq⟩ := cert_value_route pcall0 codec st cert hc
  have hv1 : v.1 = theEntry := by
    have : interpretEntryOf codec priv cert = some v.1 := by
      simp only [interpretEntryOf, hv]
    have h' : interpretEntryOf codec priv cert = some theEntry := hent
    rw [this] at h'
    exact Option.some.inj h'
  have hq :=
      entry_queryValid pcall0 crypto codec aparams st id evt qy h3 v.1 e he
  obtain ⟨-, -, hsec, -, -, -, -, -, hloc, -⟩ := hq
  have hc' :
      ((pcall0 (JoinProgram.codecAt codec v.1)).certx e.priv cert).isSome := by
    rw [← heq]; exact hc
  have hl := hloc cert
  simp only at hl
  rw [← hl] at hc'
  have hs := (hsec cert hc').2
  have hs' := hs
  simp only at hs'
  rw [hl] at hs'
  have hes : entrySend st.extra = e.send := by unfold entrySend; rw [← hv1, he]
  rw [hes]
  show _ ∧ interpretCertValue pcall0 codec priv cert = _
  rw [heq, hs']
  cases hsd : e.send with
  | none => simp [hsd] at hs'; rw [hl, hs'] at hc'; simp at hc'
  | some sd => simp

theorem cert_value_in_values_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (h0 : EntriesIntact st) (h1 : InvarAt st)
    (h3 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    let apcall := interpretPrivateCall pcall0 codec
    let priv := interpretPrivate st
    ∀ cert : ValueCertificate, (apcall.certx priv cert).isSome
      → ∃ pf : ViewProof, ((apcall.certx priv cert).get!, pf) ∈ entryValues
            st.extra st.nodes := by
  intro apcall priv cert hc
  obtain ⟨v, e, hv, he, heq⟩ := cert_value_route pcall0 codec st cert hc
  have hq :=
      entry_queryValid pcall0 crypto codec aparams st id evt qy h3 v.1 e he
  obtain ⟨-, -, hsec, -, hsph, -, -, -, hloc, -⟩ := hq
  have hc' :
      ((pcall0 (JoinProgram.codecAt codec v.1)).certx e.priv cert).isSome := by
    rw [← heq]; exact hc
  have hl := hloc cert
  simp only at hl
  rw [← hl] at hc'
  have hs' := (hsec cert hc').2
  simp only at hs'
  rw [hl] at hs'
  have hval : (apcall.certx priv cert) = interpretCertValue pcall0 codec
      (interpretPrivate st) cert := rfl
  rw [hval, heq, hs']
  cases hsd : e.send with
  | none => simp [hsd] at hs'; rw [hl, hs'] at hc'; simp at hc'
  | some sd =>
    have := send_held_in_values st h1 v.1 e he
      (hsph (entry_intact_of st v.1 h1 h0 e)) (by simp [hsd])
    simpa [hsd] using this

theorem send_value_is_in_values_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (num : SeqNum) (h0 : EntriesIntact st) (h1 : InvarAt st)
    (h2 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    (match st.extra num with
      | some e =>
        e.send.isSome →
          ∃ pf : ViewProof, (e.send.get!.1, pf) ∈ entryValues st.extra st.nodes
      | none => True) ∧
    (match st.extra num with
      | some e =>
        e.send.isSome ∧ e.send.get!.2.isSome →
          (e.send.get!.1, e.send.get!.2.get!) ∈ entryValues st.extra st.nodes
      | none => True) := by
  cases he : st.extra num with
  | none => exact ⟨trivial, trivial⟩
  | some e =>
    refine ⟨fun hs => ?_, fun ⟨hs, hp⟩ => ?_⟩
    · have hq :=
          entry_queryValid pcall0 crypto codec aparams st id evt qy h2 num e he
      exact send_held_in_values st h1 num e he
          (hq.2.2.2.2.1 (entry_intact_of st num h1 h0 e)) hs
    · refine Or.inl ⟨num, ?_⟩
      simp [he, hs, hp]

theorem cert_value_correct_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    let apcall := interpretPrivateCall pcall0 codec
    let priv := interpretPrivate st
    ∀ nid : NodeID, nid < st.nodes.length ∧ st.nodes[nid]!.isSome →
      let pcert := (interpretNodeAt st.nodes[nid]!.get!).pcert
      pcert.isSome ∧ apcall.entryx priv pcert.get!.1 = some theEntry
      → apcall.certx priv pcert.get!.1 = some pcert.get!.2 := by
  intro apcall priv nid hn pcert
  rintro ⟨hps, -⟩
  set node := st.nodes[nid]!.get! with hnode
  have hall : ∀ k, Dafny.IMap.Mem node k := fun k => h1.2.1 nid k hn
  obtain ⟨k, -, -, hk⟩ :=
      nodePrepare_at node 0 EphemeralLogAPI.logWindow hall hps
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 k)
  have hq := entry_queryValid pcall0 crypto codec aparams st id evt qy h2 k e he
  obtain ⟨-, -, -, -, -, -, hcor, -, -, -, -, -, -, -, hdec⟩ := hq
  obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes k nid hn.1 hn.2 (hall k)
  have hpk : (node k).get!.pcert.isSome := by rw [hk]; exact hps
  have hc :=
      ((AbstractEphemeralBroadcast.checkPrepareCertificateCorrect_iff _ _).1
      hcor) nid ⟨hl, by rw [hat]; rfl, by rw [hat]; exact hpk⟩
  simp only [hat, Option.get!_some] at hc
  rw [hk] at hc
  have hd := hdec _ (by rw [hc]; rfl)
  simp only [JoinProgram.codecAt, JoinProgram.decoderAt] at hd
  show interpretCertValue pcall0 codec (interpretPrivate st) _ = _
  unfold interpretCertValue
  simp only [interpretPrivate]
  split at hd
  next kmsg hkm =>
    split at hd
    next hk1 =>
      have hpc : pcert = nodePrepareHelper node 0 EphemeralLogAPI.logWindow :=
          rfl
      rw [hpc, hkm]
      simp only [hk1, he]
      exact hc
    · simp at hd
  · simp at hd

theorem eventFor_at {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (sigs : List Signature) (m : Message M)
    (hm : codec.dec msg = some m) :
    JoinProgram.eventFor m.1 codec.dec (.message msg sigs) =
      .message msg sigs := by
  simp [JoinProgram.eventFor, hm]

theorem nextMessageViewProof_unseals {P Message Nonce : Type}
    (unseal_ : PreprepareAPI.UnsealQ) (cto : Bool)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (sp : AbstractEphemeralBroadcast.StateProxy P)
    (id : NodeID) (evt : Event) (hn : sp.node.vproof.isNone)
    (hs : (AbstractEphemeralBroadcast.nextMessageViewProof unseal_ cto pcall
      crypto codec sp id evt).isSome) :
    let r := (AbstractEphemeralBroadcast.nextMessageViewProof unseal_ cto pcall
      crypto codec sp id evt).get!
    unseal_ r.1 () = some (r.2.1, r.2.2) := by
  have hn' : sp.node.vproof = none := by simpa using hn
  intro r
  simp only [r]
  unfold AbstractEphemeralBroadcast.nextMessageViewProof at hs ⊢
  cases evt with
  | message msg sigs =>
    simp only at hs ⊢
    split_ifs at hs ⊢ with hc0 hc1 hc2
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc1.2
      simp [hu]
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc2.2.1
      simp [hu]
    · simp [hn'] at hs
    · simp [hn'] at hs
  | _ => simp [hn'] at hs

theorem nowEnterView_proof_unseals_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    let iface := EphemeralLogImplementation.interface codec evt qy
    ∀ (unseal_ : EphemeralLogAPI.UnsealQ) (ok : Future),
      (iface.nowEnterView unseal_ ok).isSome
      → match (generalizing := false) evt with
        | .message msg _ =>
          (codec.dec msg).isSome ∧
          (let res := (iface.nowEnterView unseal_ ok).get!
           unseal_ res.2.1 () = some (res.2.2.1, res.2.2.2))
        | _ => False := by
  intro iface unseal_ ok hs
  have hdef : iface.nowEnterView unseal_ ok =
      EphemeralLogImplementation.nowEnterViewHelper codec evt qy unseal_ ok :=
        rfl
  rw [hdef] at hs ⊢
  unfold EphemeralLogImplementation.nowEnterViewHelper at hs ⊢
  cases evt with
  | message msg sigs =>
    simp only at hs ⊢
    cases hm : codec.dec msg with
    | none => rw [hm] at hs; simp at hs
    | some m =>
      rw [hm] at hs
      simp only [Option.isSome_some, true_and]
      simp only at hs
      split at hs
      next hr =>
        simp only [hr, ↓reduceIte, Option.get!_some]
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 m.1)
        have hq := entry_queryValid pcall0 crypto codec aparams st id
          (.message msg sigs) qy h3 m.1 e he
        have hmem := h1.2.1 id m.1 h2
        obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes m.1 id h2.1 h2.2 hmem
        obtain ⟨-, -, -, -, -, -, -, hnev⟩ :=
            hq.2.1 _ (honestNode_iff_get!.2 ⟨hl, by rw [hat]; rfl, rfl⟩)
        have hk := hnev unseal_ ok
        simp only [eventFor_at codec msg sigs m hm, hat, Option.get!_some] at hk
        obtain ⟨hk1, hk2⟩ := hk
        have hk2' := hk2 hr
        rw [hr] at hk1
        simp only [Bool.and_true, Bool.true_eq, Bool.and_eq_true] at hk1
        obtain ⟨hnv, hk1⟩ := hk1
        rw [hk2']
        exact nextMessageViewProof_unseals _ _ _ _ _ _ _ _ hnv hk1
      · simp at hs
  | _ => simp at hs

theorem interpretCommit_at {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P)
    (unseal_ : EphemeralLogAPI.UnsealQ) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) (m : Message M) (hm : codec.dec msg = some m)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra m.1 = some e) :
    interpretCommit pcall0 codec unseal_ (interpretPrivate st) id msg sigs =
      match (pcall0 (JoinProgram.codecAt codec m.1)).phase
          (EphemeralBroadcastAPI.checkViewProof unseal_) e.priv id msg sigs with
      | .commit cert val => some (m.1, cert, val)
      | .noop => none := by
  simp only [interpretCommit, interpretPrivate, hm, he]
  rfl

theorem nowCommit_backed_by_commit_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (h0 : EntriesIntact st) (h1 : InvarAt st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    (let apcall := interpretPrivateCall pcall0 codec
     let priv := interpretPrivate st
     let iface := EphemeralLogImplementation.interface codec evt qy
     ∀ unseal_ : EphemeralLogAPI.UnsealQ, (iface.nowCommit unseal_).isSome
       → match (generalizing := false) evt with
         | .message msg sigs =>
           let res := apcall.commit unseal_ priv id msg sigs
           res.isSome ∧
           res.get!.1 = (iface.nowCommit unseal_).get!.1 ∧
           res.get!.2.2 = (iface.nowCommit unseal_).get!.2 ∧
           (∃ pf : ViewProof,
             ((iface.nowCommit unseal_).get!.2, pf) ∈ entryValues
               st.extra st.nodes)
         | _ => False) ∧
    (let apcall := interpretPrivateCall pcall0 codec
     let priv := interpretPrivate st
     let iface := EphemeralLogImplementation.interface codec evt qy
     ∀ unseal_ : EphemeralLogAPI.UnsealQ,
       match (generalizing := false) evt with
       | .message msg sigs =>
         (apcall.commit unseal_ priv id msg sigs).isSome
         → let res := apcall.commit unseal_ priv id msg sigs
           iface.nowCommit unseal_ = some (res.get!.1, res.get!.2.2)
       | _ => True) := by
  have hent : ∀ msg sigs (m : Message M), evt = .message msg sigs →
      codec.dec msg = some m →
      ∃ e : AbstractEphemeralBroadcast.ExtraState P, st.extra m.1 = some e ∧
        AbstractEphemeralBroadcast.NowCommitOk
          (pcall0 (JoinProgram.codecAt codec m.1)) crypto
          (JoinProgram.codecAt codec m.1)
          ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
              st.nodes m.1⟩ id
          (.message msg sigs) (st.nodes[id]!.get! m.1).get!
            (qy.fn m.1).nowCommit ∧
        AbstractEphemeralBroadcast.PhaseCommitAccepted
          (pcall0 (JoinProgram.codecAt codec m.1))
          crypto (JoinProgram.codecAt codec m.1)
          ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
              st.nodes m.1⟩ id
          (.message msg sigs) (st.nodes[id]!.get! m.1).get! ∧
        AbstractEphemeralBroadcast.SendProofHeld
          (⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
            st.nodes m.1⟩ : AbstractEphemeralBroadcast.State P) := by
    intro msg sigs m hevt hm
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 m.1)
    have hq :=
        entry_queryValid pcall0 crypto codec aparams st id evt qy h4 m.1 e he
    have hmem := h1.2.1 id m.1 h3
    obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes m.1 id h3.1 h3.2 hmem
    obtain ⟨-, -, hnc, hpca, -⟩ :=
        hq.2.1 _ (honestNode_iff_get!.2 ⟨hl, by rw [hat]; rfl, rfl⟩)
    have hint := entry_intact_of st m.1 h1 h0 e
    have hret :
        ¬ ((ProofBuilder.nodesOverNat st.nodes m.1)[id]!.get!).retired :=
      ((AbstractEphemeralBroadcast.noneRetiredNodes_iff _).1 hint) id
        ⟨hl, by rw [hat]; rfl⟩
    have hnc' := hnc hret
    have hpca' := hpca
    rw [hevt, eventFor_at codec msg sigs m hm] at hnc' hpca'
    simp only [hat, Option.get!_some] at hnc' hpca'
    exact ⟨e, he, hnc', hpca', hq.2.2.2.2.1 hint⟩
  refine ⟨?_, ?_⟩
  · intro apcall priv iface unseal_ hs
    have hdef : iface.nowCommit unseal_ =
        EphemeralLogImplementation.nowCommitHelper codec evt qy unseal_ := rfl
    rw [hdef] at hs ⊢
    unfold EphemeralLogImplementation.nowCommitHelper at hs ⊢
    cases evt with
    | message msg sigs =>
      simp only at hs ⊢
      cases hm : codec.dec msg with
      | none => rw [hm] at hs; simp at hs
      | some m =>
        rw [hm] at hs
        simp only at hs ⊢
        split at hs
        next hr =>
          simp only [hr, ↓reduceIte, Option.get!_some]
          obtain ⟨e, he, hnc, -, hsph⟩ := hent msg sigs m rfl hm
          have hk := hnc unseal_
          simp only [AbstractEphemeralBroadcast.NowCommitOkAt] at hk
          obtain ⟨hk1, hk2⟩ := hk
          have hcr := hk1.1 hr
          obtain ⟨hcs, hval, hk3, hk4⟩ := hk2 hr
          simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk]
              at hcr
          obtain ⟨-, -, -, hphv, -⟩ := hcr
          dsimp only [AbstractEphemeralBroadcast.proxy] at hphv hval
          have hcm : apcall.commit unseal_ priv id msg sigs =
              interpretCommit pcall0 codec unseal_ (interpretPrivate st) id
                msg sigs := rfl
          rw [hcm, interpretCommit_at pcall0 codec st unseal_ id msg
              sigs m hm e he]
          revert hphv
          cases (pcall0 (JoinProgram.codecAt codec m.1)).phase
            (EphemeralBroadcastAPI.checkViewProof unseal_) e.priv
              id msg sigs with
          | commit cert val =>
            intro hphv
            simp only [Option.isSome_some, Option.get!_some, true_and]
            refine ⟨?_, ?_⟩
            · rw [hphv, hval]
            · rw [hk4]
              exact send_held_in_values st h1 m.1 e he hsph hk3
          | noop => intro hphv; exact hphv.elim
        · simp at hs
    | _ => simp at hs
  · intro apcall priv iface unseal_
    cases evt with
    | message msg sigs =>
      simp only
      intro hs
      have hcm : apcall.commit unseal_ priv id msg sigs =
          interpretCommit pcall0 codec unseal_ (interpretPrivate st) id
            msg sigs := rfl
      have hs' := hs
      rw [hcm] at hs' ⊢
      have hdef : iface.nowCommit unseal_ =
          EphemeralLogImplementation.nowCommitHelper codec (.message msg sigs)
            qy unseal_ := rfl
      rw [hdef]
      unfold interpretCommit at hs'
      simp only [interpretPrivate] at hs'
      cases hm : codec.dec msg with
      | none => rw [hm] at hs'; simp at hs'
      | some m =>
        obtain ⟨e, he, hnc, hpca, -⟩ := hent msg sigs m rfl hm
        rw [interpretCommit_at pcall0 codec st unseal_ id msg sigs m hm e he]
        rw [hcm, interpretCommit_at pcall0 codec st unseal_ id msg sigs
            m hm e he] at hs
        unfold EphemeralLogImplementation.nowCommitHelper
        simp only [hm]
        have hpc := hpca unseal_
        dsimp only at hpc
        have hk := hnc unseal_
        simp only [AbstractEphemeralBroadcast.NowCommitOkAt] at hk
        obtain ⟨hk1, hk2⟩ := hk
        revert hs hpc
        cases hph : (pcall0 (JoinProgram.codecAt codec m.1)).phase
            (EphemeralBroadcastAPI.checkViewProof unseal_) e.priv
              id msg sigs with
        | commit cert val =>
          intro _ hpc
          simp only at hpc
          have hcr := hpc trivial
          have hr := hk1.2 hcr
          obtain ⟨-, hval, -, -⟩ := hk2 hr
          simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk, hph]
              at hcr
          obtain ⟨-, -, -, hphv, -⟩ := hcr
          simp only [hr, ↓reduceIte, Option.get!_some]
          simp only [AbstractEphemeralBroadcast.proxy_old] at hval hphv
          rw [hval, hphv]
        | noop => intro hs; simp at hs
    | _ => simp

theorem privateCall_equivalences_aux {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) :
    let apcall := interpretPrivateCall pcall0 codec
    ∀ (unseal_ : EphemeralLogAPI.UnsealQ) (unseal' : EphemeralLogAPI.UnsealQ)
      (priv : Private P) (nid : NodeID) (msg : Runtime.Message)
      (sigs : List Signature),
      AbstractEphemeralLog.UnsealEquivalence unseal_ unseal'
      → apcall.commit unseal_ priv nid msg sigs =
        apcall.commit unseal' priv nid msg sigs ∧
        apcall.vproof unseal_ priv nid msg sigs =
          apcall.vproof unseal' priv nid msg sigs := by
  intro apcall unseal_ unseal' priv nid msg sigs h
  rw [unsealEquivalence_eq h]
  exact ⟨rfl, rfl⟩

theorem held_value_is_proposal_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) (num : SeqNum) (h1 : InvarAt st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : let spec := AbstractEphemeralBroadcast.spec (Private := P)
           (Message := M) (Nonce := Nonce)
      ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
          crypto codec pcall0) st id evt qy) :
    Dafny.IMap.Mem st.nodes[id]!.get! num ∧
      (st.nodes[id]!.get! num).get!.ccert.isSome
    → match st.extra num with
      | some e =>
        e.send.isSome ∧
        (st.nodes[id]!.get! num).get!.ccert.get!.2 = e.send.get!.1
      | none => False := by
  rintro ⟨hmem, hc⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 num)
  have hq :=
      entry_queryValid pcall0 crypto codec aparams st id evt qy h4 num e he
  obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes num id h3.1 h3.2 hmem
  obtain ⟨-, -, -, -, hccp, -⟩ :=
      hq.2.1 _ (honestNode_iff_get!.2 ⟨hl, by rw [hat]; rfl, rfl⟩)
  have := ((AbstractEphemeralBroadcast.commitCertificateIsProposalAt_iff _ _).1
    (hccp id)) ⟨hl, by rw [hat]; rfl, by rw [hat]; exact hc⟩
  simp only [hat, Option.get!_some] at this
  simp only [he]
  exact this

theorem semi_interpret_honest {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (id : Nat)
    (h : id < (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
      (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.isSome) :
    id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.get! =
      interpretNodeAt st.nodes[id]!.get! := by
  obtain ⟨hl, hs⟩ := h
  have hid : id < st.nodes.length := by
    simpa [ProofBuilder.semiInterpretNodes] using hl
  rw [getElem!_pos (ProofBuilder.semiInterpretNodes interpretNode codec st) id
      hl] at hs ⊢
  rw [getElem!_pos st.nodes id hid]
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.gen, Fin.getElem_fin,
    List.getElem_ofFn] at hs ⊢
  refine ⟨hid, ?_⟩
  revert hs
  split
  next n hn =>
    intro _
    simp [hn, interpretNode]
  · simp

theorem query_condition_at_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let vx := ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec
    let avx := AbstractEphemeralLog.spec (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt
      crypto codec (Invar pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode EphemeralLogImplementation.interface st
        id evt qy := by
  intro spec vx avx
  rintro ⟨⟨h1, -, h0⟩, h2⟩
  show AbstractEphemeralLog.QueryValid ((interpretPrivateCall pcall0) codec)
    codec
    (⟨st.stable, st.delay, st.time, interpretExtra codec st,
      ProofBuilder.semiInterpretNodes interpretNode codec st⟩ :
      AbstractEphemeralLog.State (Private P)) id evt
    (EphemeralLogImplementation.interface codec evt qy)
  unfold AbstractEphemeralLog.QueryValid
  dsimp only
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h1.1 theEntry)
  have hsentry : ∀ x, (interpretExtra codec st).sentry = some x →
      x = theEntry := by
    intro x hx
    simp only [interpretExtra] at hx
    split at hx
    · exact (Option.some.inj hx).symm
    · simp at hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro cert
    show EphemeralLogImplementation.checkPrepareCertificateHelper
      codec qy cert () =
      interpretCertValue pcall0 codec (interpretPrivate st) cert
    unfold EphemeralLogImplementation.checkPrepareCertificateHelper
      EphemeralLogImplementation.entryOf interpretCertValue
    simp only [interpretPrivate]
    cases hv : codec.dec cert.votedata with
    | none => rfl
    | some v =>
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 v.1)
      have hq :=
          entry_queryValid pcall0 crypto codec aparams st id evt qy h2 v.1 e he
      obtain ⟨-, -, -, -, -, -, -, -, hloc, -⟩ := hq
      simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, he]
      exact hloc cert
  ·
    exact cert_value_current_view_aux pcall0 crypto codec aparams st
        id evt qy h1 h2
  ·
    rintro cert ⟨hc, hsn, hent⟩
    have hs0 : (interpretExtra codec st).sentry.get! = theEntry := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsn
      rw [hx, hsentry x hx]; rfl
    rw [hs0] at hent
    exact cert_value_at_sentry_aux pcall0 crypto codec aparams st id evt qy
        h2 cert ⟨hc, hent⟩
  ·
    intro cert hc
    exact cert_value_in_values_aux pcall0 crypto codec aparams st id evt qy h0
        h1 h2 cert hc
  ·
    have := send_value_is_in_values_aux pcall0 crypto codec aparams st id evt qy
        theEntry h0 h1 h2
    have hes : (interpretExtra codec st).send = e0.send := by
      simp only [interpretExtra, entrySend, he0]
    simp only [he0] at this
    show _ ∧ _
    rw [hes]
    exact this
  ·
    refine
        (AbstractEphemeralLog.checkPrepareCertificateCorrectAtEntry_iff _ _ _).2
        ?_
    rintro nid ⟨hl, hs, hp⟩ ⟨hsn, hent⟩
    dsimp only at hl hs hp hsn hent ⊢
    obtain ⟨hid, hsi, hat⟩ := semi_interpret_honest codec st nid ⟨hl, hs⟩
    show interpretCertValue pcall0 codec (interpretPrivate st) _ = _
    simp only [hat] at hp hent ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsn
    have hx0 := hsentry x hx
    rw [hx, hx0] at hent
    exact cert_value_correct_aux pcall0 crypto codec aparams st id evt qy h1
      h2 nid ⟨hid, hsi⟩ ⟨hp, hent⟩
  ·
    refine (AbstractEphemeralLog.getPrepareCertificateIsNodes_iff _ _ _).2 ?_
    intro hh
    dsimp only at hh ⊢
    obtain ⟨hid, hsi, hat⟩ := semi_interpret_honest codec st id hh
    show EphemeralLogImplementation.getPrepareCertificateHelper qy 0
        EphemeralLogAPI.logWindow = _
    simp only [hat]
    exact get_prepare_certificate_scan_aux pcall0 crypto codec
      aparams st id evt qy 0 EphemeralLogAPI.logWindow h1 ⟨hid, hsi⟩ h2
  ·
    intro u u' priv nid msg sigs h
    exact (privateCall_equivalences_aux pcall0 codec u u' priv nid msg sigs h).1
  ·
    intro u priv nid msg sigs h
    show (codec.dec msg).isSome
    have h' : (interpretCommit pcall0 codec u priv nid msg sigs).isSome := h
    unfold interpretCommit at h'
    revert h'
    cases codec.dec msg <;> simp
  ·
    intro u u' priv nid msg sigs h
    exact (privateCall_equivalences_aux pcall0 codec u u' priv nid msg sigs h).2
  ·
    rintro ⟨node, hh⟩
    obtain ⟨hid, hsi, -⟩ := semi_interpret_honest codec st id hh.guard
    exact nowEnterView_proof_unseals_aux pcall0 crypto codec aparams st id evt
        qy h1 ⟨hid, hsi⟩ h2
  ·
    rintro ⟨node, hn⟩
    obtain ⟨hid, hsi, -⟩ := semi_interpret_honest codec st id hn.guard
    intro u
    exact
      ⟨(nowCommit_backed_by_commit_aux pcall0 crypto codec aparams st id evt qy
      h0 h1 ⟨hid, hsi⟩ h2).1 u,
        (nowCommit_backed_by_commit_aux pcall0 crypto codec aparams st
          id evt qy h0 h1 ⟨hid, hsi⟩ h2).2 u⟩
  ·
    intro node hn
    obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 hn
    obtain ⟨hid, hsi, hat⟩ := semi_interpret_honest codec st id ⟨hl, hs⟩
    simp only [hat]
    intro hv
    set node := st.nodes[id]!.get! with hnode
    have hvc : (interpretNodeAt node).vcommit = valueCommit node := rfl
    rw [hvc] at hv ⊢
    have hks : (valueCommitEntry node).isSome := by
      unfold valueCommit at hv
      cases hk : valueCommitEntry node <;> simp_all
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hks
    have hlv := (valueCommitEntry_spec node).1 hks
    rw [hk] at hlv
    simp only [Option.get!_some] at hlv
    have hvk : valueCommit node = some (node k).get!.ccert.get!.2 := by
      unfold valueCommit; simp [hk]
    rw [hvk]
    obtain ⟨hmem, hcs, hcv⟩ := hlv.1
    refine ⟨hcv, ?_⟩
    have hp :=
      held_value_is_proposal_aux pcall0 crypto codec aparams st id evt qy
      k h1 ⟨hid, hsi⟩ h2 ⟨hmem, hcs⟩
    have hsv :=
        (send_value_is_in_values_aux pcall0 crypto codec aparams st id evt
        qy k h0 h1 h2).1
    cases hek : st.extra k with
    | none => rw [hek] at hp; exact hp.elim
    | some e =>
      rw [hek] at hp hsv
      simp only [Option.get!_some]
      rw [hp.2]
      exact hsv hp.1
  ·
    intro node hn hcn
    obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 hn
    obtain ⟨hid, hsi, hat⟩ := semi_interpret_honest codec st id ⟨hl, hs⟩
    simp only [hat] at hcn
    have hmem := h1.2.1 id theEntry ⟨hid, hsi⟩
    have hc0 : (st.nodes[id]!.get! theEntry).get!.ccert.isSome = false := by
      simp only [interpretNodeAt] at hcn
      cases hcc : (st.nodes[id]!.get! theEntry).get!.ccert.isSome
      · rfl
      · have hmem' : Dafny.IMap.Mem st.nodes[id]!.get! theEntry = True :=
          propext ⟨fun _ => trivial, fun _ => hmem⟩
        simp only [hmem', hcc, and_self, ↓reduceIte, Option.isNone_some,
          Bool.false_eq_true] at hcn
    have hq := entry_queryValid pcall0 crypto codec aparams st id evt qy h2
        theEntry e0 he0
    obtain ⟨hl0, hat0⟩ := nodesOverNat_at_q st.nodes theEntry id hid hsi hmem
    obtain ⟨-, -, -, -, -, hisc, -⟩ :=
        hq.2.1 _ (honestNode_iff_get!.2 ⟨hl0, by rw [hat0]; rfl, rfl⟩)
    simp only [hat0, Option.get!_some] at hisc
    rw [hc0] at hisc
    show EphemeralLogImplementation.nextUnusedHelper qy 0
      EphemeralLogAPI.logWindow = (interpretParams st.extra).entry
    have hp : (interpretParams st.extra).entry = theEntry := by
      unfold interpretParams; split <;> rfl
    rw [hp]
    rw [EphemeralLogImplementation.nextUnusedHelper.eq_def]
    simp only [EphemeralLogAPI.logWindow]
    simp only [theEntry] at hisc
    simp [hisc, theEntry]

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let vx := ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec
    let avx := AbstractEphemeralLog.spec (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt
      crypto codec (Invar pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode EphemeralLogImplementation.interface
        st id evt qy :=
  query_condition_at_aux pcall0 crypto codec aparams st id evt qy

end EphemeralLogRestriction
