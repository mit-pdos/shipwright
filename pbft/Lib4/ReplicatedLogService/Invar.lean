import Lib4.ReplicatedLogService.Good
import Lib4.ReplicatedLogService.Proof
import Lib4.ReplicatedLogService.RunsReady

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (SeqNum Counter ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace LedgerLogService

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, ∀ h : id < nodes.length ∧ nodes[id]!.isSome = true,
        nodes[id]!.get h.2 =
          { ledger := ExecutionLedger.init, held := ∅ } := by
  simp only [InitNodes]
  constructor
  · intro h id g
    have := h id _ (honestNode_of_guard g)
    simpa using this
  · intro h id node hn
    have := h id hn.guard
    rw [hn.get hn.guard] at this
    exact this

theorem node_mk_injEq (a b : ExecutionLedger.Ledger) (c d : Finset CoreAPI.Key) :
    (({ ledger := a, held := c } : Node) = { ledger := b, held := d }) =
      (a = b ∧ c = d) :=
  Node.mk.injEq a c b d

end LedgerLogService

namespace ReplicatedLogServiceRestriction

theorem inv_mapM_zip_checked (u : ViewProof → Option ProtocolDefinitions.Value) :
    ∀ (ps : List ViewProof) (vs : List ProtocolDefinitions.Value),
      ps.mapM u = some vs → ∀ x ∈ ps.zip vs, u x.1 = some x.2
  | [], vs, _ => by simp
  | p :: ps, vs, h => by
    rcases hp1 : u p with _ | a
    · simp [hp1] at h
    rcases hps : ps.mapM u with _ | bs
    · simp [hp1, hps] at h
    have h' : a :: bs = vs := by simpa [hp1, hps] using h
    subst h'
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hp1
    · exact inv_mapM_zip_checked u ps bs hps x hx

theorem inv_batchUnseal_pieces (chk : ReplicatedLogServiceAPI.CheckQ)
    (P : ViewProof) (v : ProtocolDefinitions.Value)
    (hu : ReplicatedLogServiceImplementation.batchUnseal (fun q => chk q ()) P =
      some v) :
    ∀ x ∈ piecesOf P v, chk x.1 () = some x.2 := by
  unfold ReplicatedLogServiceImplementation.batchUnseal at hu
  unfold piecesOf
  by_cases hb : ClientValueCodec.isBatch P = true
  · rw [ite_eq_left hb] at hu ⊢
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 hu
    rw [ClientValueCodec.batchValues_encodeBatch]
    exact inv_mapM_zip_checked (fun q => chk q ()) _ _ hvs
  · rw [ite_eq_right hb] at hu ⊢
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hu

theorem inv_unsealsTo_pieces (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (w : ViewValue)
    (h : UnsealsTo cc (stateU chk) c m num e pf w) :
    ∀ x ∈ proofPieces pf w, chk x.1 () = some x.2 := by
  intro x hx
  unfold UnsealsTo at h
  unfold proofPieces at hx
  rcases hd : EpochProofCodec.decode pf with _ | ep
  · simp [hd] at hx
  rcases w with _ | y
  · simp [hd] at hx
  rcases hr : ep.request with _ | P
  · simp [hd, hr] at hx
  simp only [hd, hr] at hx
  have hv := epochUnseal_req_val cc (stateU chk) c m num e pf ep P hd hr h.1
  rw [h.2] at hv
  simp only [stateU] at hv
  obtain ⟨y', hy', hyw⟩ := Option.map_eq_some_iff.1 hv
  simp only [Option.some.injEq] at hyw
  subst hyw
  exact inv_batchUnseal_pieces chk P _ hy' x hx

theorem vouched_step_checked {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    ∀ x ∈ vouchedOf (nextState wf pcall0 cparams crypto codec st tr qy),
      stepCheck tr x.1 () = some x.2 := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hLI : LiveInvar pcall0 codec st := h4.2.2.2.2.2.2.2.2.2.2.1
  have hMH := mc_held_step wf pcall0 cparams crypto codec st tr qy h1 h2 hLI
  obtain ⟨-, -, -, hpf, -⟩ :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hc : CtxOk st ctx := hctx
  show ∀ x ∈ vouchedOf _, ctx.checkRequest x.1 () = some x.2
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  dsimp only at hcl h1 h3 hMH
  obtain ⟨hltr, -⟩ := hcl
  obtain ⟨hlen, hsome, hheld, hdk⟩ := hMH
  intro x hx
  rcases hx with ⟨h, hh, hhs, k, hk, rfl⟩ | ⟨p, hp, hxp⟩
  ·
    rw [hlen] at hh
    have hhs0 : st.nodes[h]!.isSome = true := by rw [← hsome h hh]; exact hhs
    by_cases hd : h = dest
    · subst hd
      rcases hdk k hk with ⟨hko, he⟩ |
          ⟨cc, cevt, c, ⟨hinc, hrr⟩, hoc, hok, rfl, hv, -, -⟩
      · rw [he]
        exact hc.1 _ _ (Or.inl ⟨h, hh, hhs0, k, hko, rfl⟩)
      · rw [hv]
        exact (offered_unseals st ctx hc _ cc hinc hrr cevt c hoc hok).1
    · have e := hheld h ⟨hh, hhs0, hd⟩
      rw [e] at hk ⊢
      exact hc.1 _ _ (Or.inl ⟨h, hh, hhs0, k, hk, rfl⟩)
  ·
    rcases hpf p hp with hp' | hp'
    · exact hc.1 _ _ (Or.inr ⟨p, hp', hxp⟩)
    · have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q
        h3 h1
      obtain ⟨hcu, hcc, hcm, -⟩ :=
          cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
      rw [hltr] at hp'
      simp only [AbstractLog.unsealCtx] at hp'
      rw [hcu, hcc, hcm] at hp'
      have hpin' :
          ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
          st.extra.first.first.priv
          u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
            hpin
      rw [hpin', step_checks_are_state wf pcall0 cparams crypto codec st dest
        _ q _ _ _ _ h3 h1] at hp'
      have he' : edgeUnseal (stepCheck (⟨.local_ dest ctx l, abs⟩ :
            Transition P1 P2 P4 Nonce)) =
          stateU (stepCheck (⟨.local_ dest ctx l, abs⟩ :
            Transition P1 P2 P4 Nonce)) :=
        funext fun P => RuntimeLibrary.FutureOption.ext <| funext fun _ => edgeUnseal_is_stateU _ _
      rw [he'] at hp'
      unfold stateUnsealWith at hp'
      exact inv_unsealsTo_pieces _ (stepCheck (⟨.local_ dest ctx l, abs⟩ :
        Transition P1 P2 P4 Nonce)) _ _ _ _ _ _ hp' x hxp

theorem vouchedF_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    VouchedFunctional (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have H := vouched_step_checked wf pcall0 cparams crypto codec st tr qy h1 h2
    h3 h4 hctx
  intro P v v' hv hv'
  have a := H _ hv
  have b := H _ hv'
  exact Option.some.inj (a.symm.trans b)

theorem invar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    (CtxOk st (stepCtx (M := M) tr) → InvarHelper wf pcall0 codec st') ∧
    LogExtends st.extra.first.first.log st'.extra.first.first.log ∧
    LogAuthentic st' st'.extra.first.first.log ∧
    interpretParams st' = interpretParams st := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hMC := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  have hNL :=
      new_logAuthentic wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨hext, hbnd, hva, hla⟩ := hNL
  intro st'
  have hpar : interpretParams st' = interpretParams st := by
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · exact h1.elim
    simp only at hMC
    obtain ⟨hp, -⟩ := hMC
    simp only [interpretParams, st', hp]
  refine ⟨fun hctx => ?_, hext, hla, hpar⟩
  have hVF' :=
      vouchedF_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 hctx
  have hLI : LiveInvar pcall0 codec st := h4.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hbnd, hla, hva,
    invar_local_node wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    ixInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    pfsInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 hVF',
    propsSealed_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    ecertInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    hVF',
    countedInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    liveInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    heldSub_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2 h3 hLI
      h4.2.2.2.2.2.2.2.2.2.2.2.1 hctx,
    held_wf_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2 hLI
      h4.2.2.2.2.2.2.2.2.2.2.2.2.1,
    epInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
      h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    goodInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
      h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ckInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    winInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    timeInvar_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    coreInvar_next wf pcall0 cparams crypto codec st tr qy hcore⟩

theorem coreInvar_init {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)) st) :
    CoreInvar codec st :=
  (core_init wf pcall0 crypto codec aparams st hpat h).1

private theorem inv_initNodes {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)) st) :
    ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.first.first =
        { done := ∅, active := ∅, flags := ∅, entered := ∅, retired := ∅ } ∧
      CoreView.mergeNode st.nodes[i]!.get!.first.second = AbstractCore.initNode ∧
      st.nodes[i]!.get!.second = AbstractEpochs.initNode := by
  intro i hi
  obtain ⟨hl, -, -, he⟩ := init_parts_aux wf pcall0 aparams st h
  have hm := (core_init wf pcall0 crypto codec aparams st hpat h).2.2
  obtain ⟨⟨hlen1, hlen2, hlen3⟩, hsome, hget⟩ := nodes_honest_m st
  obtain ⟨s1, s2, s3⟩ := hsome i hi.1
  obtain ⟨g1, g2, g3⟩ := hget i hi
  refine ⟨?_, ?_, ?_⟩
  · rw [← g1]; exact (AbstractLog.initNodes_iff _).1 hl.1 i
        ⟨by rw [hlen1]; exact hi.1, by rw [s1]; exact hi.2⟩
  · rw [← g2]
    have hs : (mSt st).nodes[i]!.isSome = true := by rw [s2]; exact hi.2
    have := (AbstractCore.initNodes_iff _).1 hm.1 i
        ⟨by rw [hlen2]; exact hi.1, hs⟩
    rw [← this]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp [hv]
  · rw [← g3]; exact (AbstractEpochs.initNodes_iff _).1 he.1 i
        ⟨by rw [hlen3]; exact hi.1, by rw [s3]; exact hi.2⟩

private theorem inv_decode_empty :
      (CheckpointCodec.decodeState ByteArray.empty).cnts = [] ∧
      (CheckpointCodec.decodeState ByteArray.empty).snapshot =
        ByteArray.empty := by
  simp [CheckpointCodec.decodeState, CheckpointCodec.decodeCounters]

private theorem inv_init_cks {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)) st) :
    (∀ n, Dafny.IMap.Mem st.extra.first.second.first.ckcast n ∧
      (st.extra.first.second.first.ckcast n).get! = Dafny.Map.empty) ∧
    checkpointsOf st = ∅ := by
  have hm := (core_init wf pcall0 crypto codec aparams st hpat h).2.2
  obtain ⟨-, -, -, -, -, -, -, hckc⟩ := hm
  have hckc' : ∀ n, Dafny.IMap.Mem st.extra.first.second.first.ckcast n ∧
      (st.extra.first.second.first.ckcast n).get! = Dafny.Map.empty := by
    intro n
    obtain ⟨hmem, hget⟩ := hckc n
    refine ⟨hmem, ?_⟩
    rw [← hget]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmem
    have hv' : st.extra.first.second.first.ckcast n = some v := hv
    simp only [Dafny.IMap.get, hv, hv', Option.get!_some, Option.get_some]
  have hcks : checkpointsOf st = ∅ := by
    ext x
    simp only [checkpointsOf, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
    rintro ⟨num, i, -, hi, -⟩
    rw [(hckc' num).2] at hi
    simp [Dafny.Map.empty] at hi
  exact ⟨hckc', hcks⟩

private theorem inv_init_invar {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams)
    (hq : ProofBuilder.Params.HonestQuorum aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
        st) :
    InvarHelper wf pcall0 codec st := by
  obtain ⟨hl, -, -, he⟩ := init_parts_aux wf pcall0 aparams st h
  have hn := inv_initNodes wf pcall0 crypto codec aparams st hpat h
  have hsup : HonestSuper st :=
    ProofBuilder.Params.HonestQuorum.of_honestNodes_eq hpat hq
  obtain ⟨-, -, hlog, hpfs, -, -, -, hprops⟩ := hl
  obtain ⟨-, hcerts, hcast⟩ := he
  have hlog' : st.extra.first.first.log = fun _ => none := hlog
  have hnomem : ∀ n, ¬ Dafny.IMap.Mem st.extra.first.first.log n := by
    intro n hn'; rw [hlog'] at hn'; simp [Dafny.IMap.Mem] at hn'
  have hcast' : ∀ e, st.extra.second.cast e = Dafny.Map.empty := hcast
  obtain ⟨hckc', hcks⟩ := inv_init_cks wf pcall0 crypto codec aparams st hpat h
  refine ⟨⟨0, fun n hn' => absurd hn' (hnomem n)⟩, fun n hn' =>
    absurd hn'.1 (hnomem n), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    goodInvar_init (Nonce := Nonce) wf pcall0 aparams crypto codec st
      hpat h, ?_, ?_,
    timeInvar_init (Nonce := Nonce) wf pcall0 aparams crypto codec st hpat h,
    coreInvar_init (Nonce := Nonce) wf pcall0 crypto codec aparams st hpat h⟩
  ·
    rintro v ⟨n, e, hv⟩; have : (n, e, some v) ∈ (∅ : Set _) := by
      rw [← hprops]; exact hv
    exact absurd this (Set.notMem_empty _)
  ·
    intro id hid
    obtain ⟨n1, n2, -⟩ := hn id hid
    dsimp only
    merge_norm
    rw [n2, n1]
    refine ⟨⟨fold_size _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro n hn'; simp [AbstractCore.initNode, ExecutionLedger.init,
          Dafny.Map.empty] at hn'
    · intro n hn'; simp [AbstractCore.initNode, ExecutionLedger.init,
          Dafny.Map.empty] at hn'
    · simp [AbstractCore.initNode, ExecutionLedger.init]
    · intro n hn'; simp [AbstractCore.initNode, ExecutionLedger.init]
          at hn'
    · intro n hn'; simp [AbstractCore.initNode, ExecutionLedger.init]
          at hn'
    · intro src hsrc
      have hf : fold wf st.extra.first.first.log (issuers st)
          AbstractCore.initNode.ledger.exec =
            initLogged (issuers st) := rfl
      rw [hf]
      simp only [initLogged]
      rw [getElem!_pos _ src (by simpa using hsrc)]
      simp [ExecutionLedger.expected, AbstractCore.initNode,
        ExecutionLedger.init, Dafny.Map.empty]
    · intro n hn'; simp at hn'
  ·
    refine ⟨hsup, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨-, n2, n3⟩ := hn i hi
      merge_norm
      rw [n2, n3]
      exact ⟨le_refl _, fun e he' => by simp [AbstractEpochs.initNode] at he'⟩
    · intro i e hi
      obtain ⟨-, -, n3⟩ := hn i hi
      rw [n3, hcast' e]
      simp [AbstractEpochs.initNode, Dafny.Map.empty]
    · intro i hi n hn'
      obtain ⟨n1, -, -⟩ := hn i hi
      rw [n1] at hn'; simp at hn'
    · rintro e i ⟨-, -, hm'⟩
      rw [hcast' e] at hm'
      simp [Dafny.Map.empty] at hm'
  ·
    intro p hp
    have : p ∈ (∅ : Set _) := by rw [← hpfs]; exact hp
    exact absurd this (Set.notMem_empty p)
  ·
    intro p hp
    have : p ∈ (∅ : Set _) := by rw [← hprops]; exact hp
    exact absurd this (Set.notMem_empty p)
  ·
    intro i hi
    obtain ⟨-, n2, -⟩ := hn i hi
    merge_norm
    rw [n2]
    exact ⟨fun _ => rfl, fun h0 => absurd h0
        (by simp [AbstractCore.initNode])⟩
  ·
    intro P v v' hv
    exfalso
    rcases hv with ⟨i, hi, his, k, hk, -⟩ | ⟨p, hp, -⟩
    · obtain ⟨-, n2, -⟩ := hn i ⟨hi, his⟩
      merge_norm at hk
      rw [n2] at hk
      simp [AbstractCore.initNode, Dafny.Map.empty] at hk
    · have : p ∈ (∅ : Set _) := by rw [← hpfs]; exact hp
      exact Set.notMem_empty p this
  ·
    intro i c ⟨hi, his, hc⟩
    obtain ⟨-, -, n3⟩ := hn i ⟨hi, his⟩
    rw [n3] at hc
    simp [AbstractEpochs.initNode] at hc
  ·
    intro i hi
    obtain ⟨n1, n2, -⟩ := hn i hi
    simp only [LiveNodeOk, LeafStep.AllocOk, LeafStep.heldOf, AbstractCoreReq.allocation]
    merge_norm
    simp only [n1, n2]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp [AbstractCore.initNode, Dafny.Map.empty] at hk
    · intro s'
      simp
        [AbstractCore.initNode,
        keys_empty_aux, Dafny.Map.empty, Dafny.Map.not_mem_empty]
    · intro s'
      simp [AbstractCore.initNode,
          Dafny.Map.empty]
    · simp [AbstractCore.initNode, keys_empty_aux, Dafny.Map.empty]
    · intro k hk; simp [AbstractCore.initNode, Dafny.Map.empty] at hk
    · intro m hm'; simp [AbstractCore.initNode, ExecutionLedger.init,
          Dafny.Map.empty] at hm'
    · intro p hp; simp at hp
    · intro m hm'; simp [AbstractCore.initNode, Dafny.Map.empty] at hm'
  ·
    intro i hi k hk
    obtain ⟨-, n2, -⟩ := hn i hi
    merge_norm at hk
    rw [n2] at hk
    simp [AbstractCore.initNode, Dafny.Map.empty] at hk
  ·
    intro i hi k hk
    obtain ⟨-, n2, -⟩ := hn i hi
    merge_norm at hk
    rw [n2] at hk
    simp [AbstractCore.initNode, Dafny.Map.empty] at hk
  ·
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he'
      have : e ∈ ({0} : Set Nat) := by rw [← hcerts]; exact he'
      rw [Set.mem_singleton_iff] at this
      subst this
      obtain ⟨i, hi, his⟩ := honest_exists st hsup
      exact ⟨i, hi, his, Nat.zero_le _⟩
    · rintro e i hm'
      rw [hcast' e] at hm'
      simp [Dafny.Map.empty] at hm'
    · rintro e i ⟨hm', -⟩
      rw [hcast' e] at hm'
      simp [Dafny.Map.empty] at hm'
    ·
      intro i hi
      obtain ⟨-, n2, -⟩ := hn i hi
      left
      have e1 := congrArg AbstractCore.Node.wm n2
      have e2 := congrArg AbstractCore.Node.wmcert n2
      exact ⟨e1, e2⟩
  ·
    refine ⟨?_, ⟨fun n => (hckc' n).1, ?_⟩, ?_, ?_, ?_⟩
    · intro c hc; rw [hcks] at hc; exact absurd hc (Set.notMem_empty c)
    · rintro n i ⟨-, -, hm'⟩
      rw [(hckc' n).2] at hm'
      simp [Dafny.Map.empty] at hm'
    · rintro i n ⟨hi, his, hr⟩
      obtain ⟨n1, -, -⟩ := hn i ⟨hi, his⟩
      rw [n1] at hr; simp at hr
    · rintro n i ⟨-, hm'⟩
      rw [(hckc' n).2] at hm'
      simp [Dafny.Map.empty] at hm'
    · rintro _ i c ⟨hi, his, -⟩
      obtain ⟨-, n2, -⟩ := hn i ⟨hi, his⟩
      refine ⟨i, hi, his, ?_⟩
      simp only [AbstractLogManager.votes]
      merge_norm
      simp only [n2]
      simp [AbstractCore.initNode, Dafny.Map.empty]
  ·
    intro i hi
    obtain ⟨n1, -, -⟩ := hn i hi
    rw [n1]
    obtain ⟨-, n2, -⟩ := hn i hi
    have e1 := congrArg AbstractCore.Node.wm n2
    have e2 := congrArg (fun n : AbstractCore.Node => n.ledger.low) n2
    simp only [CoreView.mergeNode_wm, CoreView.mergeNode_ledger] at e1 e2
    refine ⟨fun n hn' => by simp at hn', fun p hp => by simp at hp, ?_⟩
    rw [e1, e2]; rfl

theorem state_condition_at {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (hq : ProofBuilder.Params.HonestQuorum aparams) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      (interpretExtra wf) (interpretNode wf) (Invar wf pcall0)
      (ProofBuilder.InitAt
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
        (vx.Init pcall0
            (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ
            aparams)))
      (ProofBuilder.PublicInit (S := LedgerLogService.sig
        (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (Message M) → LedgerLogService.PrivateCall
          (Private P1 P2 P4))
        (Private P1 P2 P4) (Message M)) aparams
          (avx.Init (interpretPrivateCall wf pcall0) aparams)) vx.Tickp
          avx.Tickp st := by
  intro vx avx
  refine ⟨fun hi => ?_, fun _ => trivial⟩
  have hinit := hi.2.2
  have hpat : ProofBuilder.honestNodes st.nodes =
      ProofBuilder.honestNodes aparams :=
    hi.1.trans (ProofBuilder.honestNodes_mapParams _ _)
  refine ⟨inv_init_invar wf pcall0 crypto codec aparams st hpat hq hinit,
    paramsMatch_init (Nonce := Nonce) wf pcall0 crypto codec aparams st hpat hinit,
      ?_⟩
  show LedgerLogService.Init (aState wf codec st)
  obtain ⟨halen, hasome, haget⟩ := a_nodes wf codec st
  have hn := inv_initNodes wf pcall0 crypto codec aparams st hpat hinit
  obtain ⟨hl, -, -, -⟩ := init_parts_aux wf pcall0 aparams st hinit
  obtain ⟨-, -, hlog, hpfs, -, -, -, hprops⟩ := hl
  refine ⟨(LedgerLogService.initNodes_iff _).2 ?_, hlog,
    (inv_init_cks wf pcall0 crypto codec aparams st hpat hinit).2, ?_, ?_⟩
  · intro i hi
    have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
      rw [halen] at hi; exact ⟨hi.1, by rw [← hasome i hi.1]; exact hi.2⟩
    have hg := haget i hi'
    merge_norm at hg
    rw [(hn i hi').2.1] at hg
    rw [Option.get_eq_get!, hg]
    simp only [AbstractCore.initNode]
    simp [keys_empty_aux, Dafny.Map.empty]
  ·
    show vouchedOf st = ∅
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rcases hx with ⟨i, hi, his, k, hk, -⟩ | ⟨p, hp, -⟩
    · merge_norm at hk
      rw [(hn i ⟨hi, his⟩).2.1] at hk
      simp [AbstractCore.initNode, Dafny.Map.empty] at hk
    · have : p ∈ (∅ : Set _) := by rw [← hpfs]; exact hp
      exact Set.notMem_empty p this
  ·
    show vouchedValsOf st = ∅
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rcases hx with ⟨n, e, hp⟩ | ⟨n, hn'⟩
    · have : (n, e, some x) ∈ (∅ : Set _) := by rw [← hprops]; exact hp
      exact Set.notMem_empty _ this
    · have hlog' : st.extra.first.first.log = fun _ => none := hlog
      rw [hlog'] at hn'
      simp at hn'

theorem nextLog_is {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (hVV : AbstractReplicatedLogService.nextVouchedVals (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy } =
      vouchedValsOf (nextState wf pcall0 cparams crypto codec st tr qy)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ast := aState wf codec st
    let atr : AbstractReplicatedLogService.Transition
      (Private P1 P2 P4) Nonce :=
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }
    st'.extra.first.first.log = AbstractReplicatedLogService.nextLog ast atr ∧
    LogExtends st.extra.first.first.log st'.extra.first.first.log ∧
    interpretParams st' = interpretParams st := by
  intro st' ast atr
  obtain ⟨hv1, hv2⟩ := h2
  have hbyz : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False) →
      st'.extra.first.first.log = AbstractReplicatedLogService.nextLog ast atr ∧
      LogExtends st.extra.first.first.log st'.extra.first.first.log ∧
          interpretParams st' = interpretParams st := by
    intro hloc
    obtain ⟨-, hlog, hpar, -⟩ :=
        invar_byzantine wf pcall0 cparams crypto codec st tr qy hloc h1
    refine ⟨?_, by rw [hlog]; intro n hn; exact ⟨hn, rfl⟩, hpar⟩
    have hne : newEntry st st' tr = none := by
      unfold newEntry
      apply ite_eq_right
      rintro ⟨-, -, hn, hm⟩
      exact hn (by rw [← hlog]; exact hm)
    unfold AbstractReplicatedLogService.nextLog
    have he : atr.abs.entry = none := hne
    rw [he]
    dsimp only
    generalize atr.base = b
    cases b <;> exact hlog
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact hbyz id
  | local_ dest ctx l =>
  by_cases hloc : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  swap
  · exact hbyz hloc
  have hq := hv1.mp hloc
  cases qy with
  | none => exact absurd hq (by simp)
  | some q =>
  have h3 := hv2 q rfl
  obtain ⟨-, hext, -, hpar⟩ :=
    invar_local wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) hloc hq h3 h1
  have hll := log_local wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) hloc hq h3 h1
  dsimp only at hll
  obtain ⟨-, -, huniq, hnewd, -⟩ := hll
  refine ⟨?_, hext, hpar⟩
  have hoff : ∀ k, (∀ n, Dafny.IMap.Mem st'.extra.first.first.log n ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.log n → k ≠ n) →
      st'.extra.first.first.log k = st.extra.first.first.log k := by
    intro k hk
    by_cases hm : Dafny.IMap.Mem st.extra.first.first.log k
    · obtain ⟨hm', hv⟩ := hext k hm
      unfold Dafny.IMap.Mem at hm hm'
      rw [← Option.some_get! _ hm', ← Option.some_get! _ hm, hv]
    · have hm' : ¬ Dafny.IMap.Mem st'.extra.first.first.log k :=
          fun h => hk k ⟨h, hm⟩ rfl
      unfold Dafny.IMap.Mem at hm hm'
      simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hm hm'
      rw [hm, hm']
  unfold AbstractReplicatedLogService.nextLog
  have hent : atr.abs.entry = newEntry st st' ⟨.local_ dest ctx l, abs⟩ := rfl
  rw [hent]
  by_cases hnew : ∃ n, Dafny.IMap.Mem st'.extra.first.first.log n ∧
      ¬ Dafny.IMap.Mem st.extra.first.first.log n
  · obtain ⟨n, hn1, hn2⟩ := hnew
    obtain ⟨hds, hdn⟩ := hnewd n ⟨hn1, hn2⟩
    have hne : newEntry st st' ⟨.local_ dest ctx l, abs⟩ =
        some (n, (st'.extra.first.first.log n).get!) := by
      unfold newEntry
      rw [ite_eq_left
          ⟨trivial, hds, by rw [← hdn]; exact hn2, by rw [← hdn]; exact hn1⟩]
      rw [← hdn]
    rw [hne]
    dsimp only
    have hcond : ¬ Dafny.IMap.Mem ast.extra.log n ∧
        ∀ (h : Option.isSome (st'.extra.first.first.log n).get! = true),
          ∀ cv ∈ ClientValueCodec.decodeBatch (Option.get _ h),
            ∃ x ∈ AbstractReplicatedLogService.nextVouchedVals ast atr,
              cv ∈ ClientValueCodec.decodeBatch x := by
      refine ⟨hn2, fun h cv hcv => ⟨_, ?_, hcv⟩⟩
      rw [hVV]
      refine Or.inr ⟨n, ?_⟩
      unfold Dafny.IMap.Mem at hn1
      rw [Option.some_get]
      exact (Option.some_get! _ hn1).symm
    have hb : atr.base = EnumeratedNetwork.Transition.local_ dest ctx l := rfl
    rw [hb]
    dsimp only
    rw [ite_eq_left hcond]
    funext k
    by_cases hk : k = n
    · subst hk
      rw [Dafny.IMap.update_same]
      unfold Dafny.IMap.Mem at hn1
      exact (Option.some_get! _ hn1).symm
    · rw [Dafny.IMap.update_ne _ _ _ _ hk]
      exact hoff k
          (fun n' hn' => by rw [huniq n n' ⟨hn1, hn2, hn'⟩] at hk; exact hk)
  · have hne : newEntry st st' ⟨.local_ dest ctx l, abs⟩ = none := by
      unfold newEntry
      apply ite_eq_right
      rintro ⟨-, -, hn, hm⟩
      exact hnew ⟨_, hm, hn⟩
    rw [hne]
    funext k
    exact hoff k (fun n hn => absurd ⟨n, hn⟩ hnew)

theorem nextCheckpoints_is {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ast := aState wf codec st
    let atr : AbstractReplicatedLogService.Transition
      (Private P1 P2 P4) Nonce :=
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }
    checkpointsOf st' = LedgerLogService.nextCheckpoints wf
        (interpretPrivateCall wf pcall0 codec) crypto ast atr := by
  intro st' ast atr
  have hext : ast.extra = interpretExtraAt wf codec st := rfl
  by_cases hd : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  · obtain ⟨hqs, hq3⟩ :=
        live_query_at wf pcall0 cparams crypto codec st tr qy h2 hd
    have hCB : CastsBelow st := (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.1
    have hCN :=
        checkpoints_next wf pcall0 cparams crypto codec st tr qy hd hqs hCB
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact hd.elim
    | local_ d ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
    simp only at hCN hq3 hd
    obtain ⟨-, hCO, -⟩ := hCN
    show checkpointsOf st' = LedgerLogService.nextCheckpoints wf
      (interpretPrivateCall wf pcall0 codec) crypto ast atr
    rw [hCO]
    obtain ⟨halen, hasome, haget⟩ := a_nodes wf codec st
    have hv : d < ast.nodes.length ∧ ast.nodes[d]!.isSome = true :=
      ⟨by rw [halen]; exact hd.1, by rw [hasome d hd.1]; exact hd.2⟩
    have hDI :=
        decision_is_state wf pcall0 cparams crypto codec st d _ q ctx.checkRequest hq3 hd h1
    have hrec := hDI.1
    have hb : atr.base = .local_ d ctx l := rfl
    have hnode : ∀ h, ast.nodes[d]!.get h =
        ({ ledger := st.nodes[d]!.get!.first.second.first.ledger,
           held := st.nodes[d]!.get!.first.second.second.held.keys } :
             LedgerLogService.Node) := by
      intro h; rw [Option.get_eq_get!]; exact haget d hd
    have hper : ast.extra.params.period = period st := rfl
    have hcast : LedgerLogService.cast_ wf
        (interpretPrivateCall wf pcall0 codec) crypto ast atr =
          stepCast wf codec st d
          (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
          ctx.checkRequest (ctx.snapshot ()) := by
      have hl0 : ∀ run, (ExecutionLedger.step wf (issuers st) (period st)
          st.nodes[d]!.get!.first.second.first.ledger
          (LedgerLogService.recorded
            (interpretPrivateCall wf pcall0 codec) ast d
            (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
            ctx.checkRequest) run).1 =
          (ExecutionLedger.step wf (issuers st) (period st)
              st.nodes[d]!.get!.first.second.first.ledger
          (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
            ctx.checkRequest)
            run).1 := by
        intro run
        simp only [ExecutionLedger.step]
        rw [← hrec]
      unfold LedgerLogService.cast_
      rw [hb]
      dsimp only
      cases l with
      | timeout t => simp [stepCast, EnumeratedNetwork.transitionEvent]
      | interrupt =>
        simp only [ifHonest_of_honestNode (honestNode_of_guard hv), ↓reduceIte]
        rw [hnode]
        have halen' : ast.extra.params.issuers = issuers st := rfl
        simp only [EnumeratedNetwork.transitionEvent] at hl0
        simp only [LedgerLogService.stepped, hb, halen', hper,
          EnumeratedNetwork.transitionEvent, hl0]
        simp only [stepCast, stepLedger0, Bool.not_false, Bool.true_and,
            Bool.and_eq_true]
        exact if_congr (and_congr Iff.rfl (decide_eq_true_iff).symm) rfl rfl
      | message c s msg ps =>
        simp only [ifHonest_of_honestNode (honestNode_of_guard hv), ↓reduceIte]
        rw [hnode]
        have halen' : ast.extra.params.issuers = issuers st := rfl
        simp only [EnumeratedNetwork.transitionEvent] at hl0
        simp only [LedgerLogService.stepped, hb, halen', hper,
          EnumeratedNetwork.transitionEvent, hl0]
        simp only [stepCast, stepLedger0, Bool.not_false, Bool.true_and,
            Bool.and_eq_true]
        exact if_congr (and_congr Iff.rfl (decide_eq_true_iff).symm) rfl rfl
    unfold LedgerLogService.nextCheckpoints
    rw [hb]
    dsimp only
    rw [hcast]
    cases stepCast wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx.checkRequest
        (ctx.snapshot ())
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Set.union_empty]; rfl
    · simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]; rfl
  · have hCk : checkpointsOf st' = checkpointsOf st := by
      have hc : st'.extra.first.second = st.extra.first.second := by
        obtain ⟨base, ab⟩ := tr
        cases base with
        | global g =>
          exact (child_step_global wf pcall0 cparams crypto codec st
            ⟨.global g, ab⟩ qy trivial).2.2.2.1
        | local_ d ctx l =>
          exact (byzantine_local wf pcall0 cparams crypto codec st
            ⟨.local_ d ctx l, ab⟩ qy hd).2.1
      unfold checkpointsOf
      rw [hc]
    rw [hCk]
    obtain ⟨halen, hasome, -⟩ := a_nodes wf codec st
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => rfl
    | local_ d ctx l =>
    show checkpointsOf st = LedgerLogService.nextCheckpoints wf
      (interpretPrivateCall wf pcall0 codec) crypto ast atr
    have hcast : LedgerLogService.cast_ wf
        (interpretPrivateCall wf pcall0 codec) crypto ast atr = none := by
      unfold LedgerLogService.cast_
      have hb : atr.base = .local_ d ctx l := rfl
      rw [hb]
      dsimp only
      have hnv : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome = true) := by
        rintro ⟨ha, hb⟩
        rw [halen] at ha
        exact hd ⟨ha, by rw [← hasome d ha]; exact hb⟩
      simp only [ifHonest_of_not hnv, ite_self]
    unfold LedgerLogService.nextCheckpoints
    have hb : atr.base = .local_ d ctx l := rfl
    rw [hb]
    dsimp only
    rw [hcast]
    rfl

theorem inv_epochUnseal_val (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (x : ProtocolDefinitions.Value)
    (h : (epochUnseal cc u c m num e pf).isSome = true)
    (hx : (epochUnseal cc u c m num e pf).get!.1 = some x) :
    (∃ P, u P () = some (some x)) ∨
    (∃ e' k cert, (cc num e' k cert ()).isSome = true ∧
      (cc num e' k cert ()).get! = some x) := by
  unfold epochUnseal at h hx
  dsimp only at h hx
  split_ifs at h hx
  all_goals first
    | (simp at h; done)
    | (simp at hx; done)
    | (right; simp only [Option.get!_some] at hx
       exact ⟨_, _, _, by assumption, hx⟩)
    | (left; simp only [Option.get!_some] at hx
       exact ⟨_, by rw [← hx]; exact (Option.some_get! _ (by assumption)).symm⟩)

theorem vouchedVals_step_checked {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    ∀ x ∈ vouchedValsOf (nextState wf pcall0 cparams crypto codec st tr qy),
      x ∈ vouchedValsOf st ∨
      ∃ P, AbstractReplicatedLogService.batchCheck (stepCheck tr) P = some x := by
  have hLL := log_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨-, -, -, -, hprops⟩ :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  dsimp only at hcl h1 h3
  simp only at hLL
  obtain ⟨hltr, -⟩ := hcl
  obtain ⟨hext, hnewv, _, _, hvals, _⟩ := hLL
  have hQP := (query_parts wf pcall0 cparams crypto codec st dest _ q h3 h1).2
  have hCCS := hQP.2.2.2.2.1.2.2.2.1
  have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q h3 h1
  obtain ⟨hcu, hcc, hcm, -⟩ :=
      cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  have key : ∀ num e pf x,
      (let r := AbstractLog.unsealCtx (pcall0.first.first (logCodec codec))
          st.extra.first.first.priv (lTr wf pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q)) num e pf
       r.isSome = true ∧ r.get!.1 = some x) →
      x ∈ vouchedValsOf st ∨ ∃ P, AbstractReplicatedLogService.batchCheck
        ctx.checkRequest P = some x := by
    intro num e pf x hp'
    rw [hltr] at hp'
    simp only [AbstractLog.unsealCtx] at hp'
    rw [hcu, hcc, hcm] at hp'
    have hpin' :
        ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
        st.extra.first.first.priv
        u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
          hpin
    rw [hpin'] at hp'
    rcases inv_epochUnseal_val _ _ _ _ _ _ _ x hp'.1 hp'.2 with ⟨P, hP⟩ |
        ⟨e', k, cert, hs, hv⟩
    · right
      refine ⟨P, ?_⟩
      have hP' : edgeUnseal ctx.checkRequest P () = some (some x) := hP
      rw [edgeUnseal_is_stateU] at hP'
      unfold stateU at hP'
      obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 hP'
      simp only [Option.some.injEq] at hyx
      subst hyx
      exact hy
    · left
      have hv' := (hCCS num e' k cert hs).2.1
      simp only [hv, Option.isSome_some, Option.get!_some, forall_const] at hv'
      exact Or.inl hv'
  have hval : ∀ v, v ∈ (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)).extra.first.first.vals →
      v ∈ vouchedValsOf st ∨ ∃ P, AbstractReplicatedLogService.batchCheck
        ctx.checkRequest P = some v := by
    intro v hv
    rcases hvals hv with hv0 | ⟨num, e, pf, hu⟩
    · exact Or.inl (Or.inl hv0)
    · exact key num e pf v hu
  show ∀ x ∈ vouchedValsOf _, x ∈ vouchedValsOf st ∨
    ∃ P, AbstractReplicatedLogService.batchCheck ctx.checkRequest P = some x
  intro x hx
  rcases hx with ⟨num, e, hp⟩ | ⟨n, hn⟩
  · rcases hprops _ hp with hp0 | ⟨-, pf, hu⟩
    · exact Or.inl (Or.inl ⟨num, e, hp0⟩)
    · exact key num e pf x hu
  · by_cases hm : Dafny.IMap.Mem st.extra.first.first.log n
    · obtain ⟨-, he⟩ := hext n hm
      left
      refine Or.inr ⟨n, ?_⟩
      unfold Dafny.IMap.Mem at hm
      rw [← Option.some_get! _ hm, ← he, hn]
      rfl
    · have hm' : Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q)).extra.first.first.log n := by
        unfold Dafny.IMap.Mem; rw [hn]; rfl
      have := hnewv n ⟨hm', hm⟩ (by rw [hn]; rfl)
      rw [hn] at this
      exact hval x this

theorem inv_vouched_frame {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)) :
    vouchedOf (nextState wf pcall0 cparams crypto codec st tr qy) =
      vouchedOf st ∧
    vouchedValsOf (nextState wf pcall0 cparams crypto codec st tr qy) =
      vouchedValsOf st := by
  have hfr : (nextState wf pcall0 cparams crypto codec st tr qy).nodes =
      st.nodes ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first =
      st.extra.first.first := by
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g =>
      have := child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ab⟩ qy trivial
      exact ⟨this.1, this.2.2.2.2.2.1⟩
    | local_ d ctx l =>
      have := byzantine_local wf pcall0 cparams crypto codec st
        ⟨.local_ d ctx l, ab⟩ qy h1
      exact ⟨this.2.2.2, this.1⟩
  unfold vouchedOf vouchedValsOf
  rw [hfr.1, hfr.2]
  exact ⟨rfl, rfl⟩

theorem ctxOk_of_contextStep {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce)
    (ab : AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4))
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := ab }) :
    CtxOk st (stepCtx (M := M) tr) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  obtain ⟨halen, hasome, -⟩ := a_nodes wf codec st
  have hhon : ∃ node, HonestNode (aState wf codec st).nodes dest node :=
    honestNode_iff_guard.2 ⟨by rw [halen]; exact h1.1,
      by rw [hasome dest h1.1]; exact h1.2⟩
  exact (h hhon).1

theorem incoming_of_contextStep {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce)
    (ab : AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4))
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := ab }) :
    match tr.base with
    | .local_ _ ctx l =>
      (match l with
       | .message _ _ _ _ => ctx.incoming () = none
       | _ => True)
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  obtain ⟨halen, hasome, -⟩ := a_nodes wf codec st
  have hhon : ∃ node, HonestNode (aState wf codec st).nodes dest node :=
    honestNode_iff_guard.2 ⟨by rw [halen]; exact h1.1,
      by rw [hasome dest h1.1]; exact h1.2⟩
  exact (h hhon).2

theorem inv_vouched_next {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let atr : AbstractReplicatedLogService.Transition
      (Private P1 P2 P4) Nonce :=
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }
    AbstractReplicatedLogService.nextVouched (aState wf codec st) atr =
      vouchedOf st' ∧
    AbstractReplicatedLogService.nextVouchedVals (aState wf codec st) atr =
      vouchedValsOf st' := by
  intro st' atr
  have hA : atr.abs.vouched = vouchedOf st' := rfl
  have hB : atr.abs.vouchedVals = vouchedValsOf st' := rfl
  have hA0 : (aState wf codec st).extra.vouched = vouchedOf st := rfl
  have hB0 : (aState wf codec st).extra.vouchedVals = vouchedValsOf st := rfl
  suffices hs : vouchedOf st' ⊆ vouchedOf st ∪
        AbstractReplicatedLogService.checkedAt (aState wf codec st) atr ∧
      vouchedValsOf st' ⊆ vouchedValsOf st ∪
        AbstractReplicatedLogService.checkedValsAt (aState wf codec st) atr by
    unfold AbstractReplicatedLogService.nextVouched
      AbstractReplicatedLogService.nextVouchedVals
    rw [hA, hB, hA0, hB0, ite_eq_left hs.1, ite_eq_left hs.2]
    exact ⟨rfl, rfl⟩
  by_cases hd : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  · obtain ⟨halen, hasome, -⟩ := a_nodes wf codec st
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact hd.elim
    | local_ dest ctx l =>
    have hqs := h2.1.mp hd
    cases qy with
    | none => exact absurd hqs (by simp)
    | some q =>
    have hq3 := h2.2 q rfl
    have hctx := ctxOk_of_contextStep wf codec st ⟨.local_ dest ctx l, ab⟩ _ hd h3
    have HV := vouched_step_checked wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ (some q) hd hqs hq3 h1 hctx
    have HW := vouchedVals_step_checked wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ (some q) hd hqs hq3 h1
    have hhon : ∃ node, HonestNode (aState wf codec st).nodes dest node :=
      honestNode_iff_guard.2 ⟨by rw [halen]; exact hd.1,
        by rw [hasome dest hd.1]; exact hd.2⟩
    have hb : atr.base = .local_ dest ctx l := rfl
    unfold AbstractReplicatedLogService.checkedAt
      AbstractReplicatedLogService.checkedValsAt
    rw [hb]
    dsimp only
    rw [ite_eq_left hhon, ite_eq_left hhon]
    refine ⟨fun x hx => Or.inr (HV x hx), fun x hx => ?_⟩
    rcases HW x hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  · have hfr := inv_vouched_frame wf pcall0 cparams crypto codec st tr qy hd
    refine ⟨fun x hx => Or.inl ?_, fun x hx => Or.inl ?_⟩
    · rw [← hfr.1]; exact hx
    · rw [← hfr.2]; exact hx

theorem transition_condition_at {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall wf pcall0))
          (vx.node' crypto codec pcall0)
      vx.Tickp (vx.Qyp crypto codec pcall0)
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy := by
  intro cparams vx avx
  rintro ⟨hinv, hqv, hcs⟩
  have hst : ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          (ReplicatedLogServiceImplementation.contextJ wf)
          crypto codec vx.ctx0 qy tr.base, abs := tr.abs } =
      nextState wf pcall0 cparams crypto codec st tr qy := rfl
  dsimp only
  rw [hst]
  have hcs' : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy } := hcs
  obtain ⟨hVO, hVV⟩ :=
      inv_vouched_next wf pcall0 cparams crypto codec st tr qy hinv hqv hcs'
  obtain ⟨hlog, -, hpar⟩ :=
      nextLog_is wf pcall0 cparams crypto codec st tr qy hinv hqv hVV
  have hck :=
      nextCheckpoints_is wf pcall0 cparams crypto codec st tr qy hinv hqv
  refine ⟨?_, ?_⟩
  · obtain ⟨base, abs⟩ := tr
    cases base with
    | global g =>
      exact (invar_byzantine wf pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy id hinv).1
    | local_ dest ctx l =>
    by_cases hloc : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · have hq := hqv.1.mp hloc
      cases qy with
      | none => exact absurd hq (by simp)
      | some q =>
      exact
        (invar_local wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q) hloc hq (hqv.2 q rfl) hinv).1
        (ctxOk_of_contextStep wf codec st ⟨.local_ dest ctx l, abs⟩ _ hloc hcs')
    · exact (invar_byzantine wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy hloc hinv).1
  · show interpretExtra wf codec
      (nextState wf pcall0 cparams crypto codec st tr qy) =
      LedgerLogService.nextBase wf
        ((interpretPrivateCall wf pcall0) codec) crypto (aState wf codec st) _
    unfold interpretExtra interpretExtraAt LedgerLogService.nextBase
    rw [hpar, hlog, hck, hVO, hVV]
    rfl

theorem inv_stable_message {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : (stepStable codec evt qy chk).isSome = true) :
    match evt with | .message _ _ => True | _ => False := by
  have hq := (query_parts wf pcall0 cparams crypto codec st id evt qy h1 h2).2
  obtain ⟨hpin, -⟩ := hq
  have hns := ((query_leaf_parts wf pcall0 crypto codec st id evt qy h1
    h2).1.2.1.2.2.2.2.2.2.1).1
  have hent := hpin.2.2.2.2.1
  have hAd := adopting_checks wf pcall0 cparams crypto codec st id evt qy h1 h2
    h3.2.2.2.2.2.2.2.2.2.1
  cases evt with
  | message msg sigs => trivial
  | interrupt =>
    exfalso
    have hA0 : (stepAdopting codec .interrupt qy).isSome = false := by
      cases h : (stepAdopting codec .interrupt qy).isSome
      · rfl
      · exact (hAd h).2.elim
    have hN0 : (qy.first.second.first.nowStable () ()).isSome = false := by
      cases h : (qy.first.second.first.nowStable () ()).isSome
      · rfl
      · exact (hns h).1.elim
    simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hN0
    revert h4
    simp [stepStable, ReplicatedLogServiceImplementation.stableOf, stepEnt,
      hent, hA0, hN0, ReplicatedLogServiceImplementation.higherStable]
  | timeout t =>
    exfalso
    have hA0 : (stepAdopting codec (.timeout t) qy).isSome = false := by
      cases h : (stepAdopting codec (.timeout t) qy).isSome
      · rfl
      · exact (hAd h).2.elim
    revert h4
    simp [stepStable, ReplicatedLogServiceImplementation.stableOf,
      stepEnt, hent, hA0, ReplicatedLogServiceImplementation.higherStable]

theorem inv_node_step_refines {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ (.timeout _) => False
      | _ => True) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ast := aState wf codec st
    let atr :
        AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce :=
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall wf pcall0 codec
    match tr.base with
    | .local_ id _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      ast.nodes.length = st.nodes.length ∧ ast.nodes[id]!.isSome = true ∧
      (let anode := ast.nodes[id]!.get!
       let stepped :=
         LedgerLogService.stepped wf apcall crypto ast atr anode
       let mn' := st'.nodes[id]!.get!.first.second
       LedgerLogService.installed apcall crypto ast atr stepped =
         mn'.ledger)
    | .global _ => False := by
  intro st' ast atr apcall
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  simp only at h1 h3 h5 ⊢
  obtain ⟨halen, hasome, haget⟩ := a_nodes wf codec st
  have hM := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  simp only [StepViewsM] at hM
  obtain ⟨hlen, hsome, hmb, hnd, hmlen, hpar, -⟩ := hM
  have hs' : st'.nodes[d]!.isSome = true := by rw [hsome d h1.1]; exact h1.2
  have hav : ast.nodes[d]!.isSome = true := by rw [hasome d h1.1]; exact h1.2
  refine ⟨hlen, hs', halen, hav, ?_⟩
  have hanode : ast.nodes[d]!.get! =
      ({ ledger := st.nodes[d]!.get!.first.second.first.ledger,
         held := st.nodes[d]!.get!.first.second.second.held.keys } :
           LedgerLogService.Node) :=
    haget d h1
  have hDI := decision_is_state wf pcall0 cparams crypto codec st d _ q ctx.checkRequest h3 h1 h4
  have hb : atr.base = .local_ d ctx l := rfl
  have hstepped : LedgerLogService.stepped wf apcall crypto ast atr
      ast.nodes[d]!.get! = stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
        ctx.checkRequest := by
    rw [hanode]
    have halen' : ast.nodes.length = st.nodes.length := halen
    have hper : ast.extra.params.period = period st := rfl
    simp only [LedgerLogService.stepped, hb, hper, stepLedger0, ExecutionLedger.step]
    rw [← hDI.1]
    cases l with
    | timeout t => exact h5.elim
    | _ => rfl
  rw [hstepped]
  rcases hmtr : mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) with ⟨mb, mab⟩
  rw [hmtr] at hmb hnd
  cases mb with
  | global g => exact hmb.elim
  | local_ md mctx ml =>
  obtain ⟨hmd, htm, hctx⟩ := hmb
  subst md
  subst hctx
  have ht : ¬ (match (generalizing := false)
      ml with | .timeout _ => True | _ => False) := by
    cases ml <;> cases l <;> simp [EnumeratedNetwork.transitionEvent] at htm h5 ⊢
  have hcs := cCtx_shape wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, -, hcrec, hcrun, hcwf, -, hcst, -⟩ := hcs
  have hP := mc_post (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) ht
  obtain ⟨hpl, hx5, -⟩ := hP
  rw [hcwf, hcrec, hcrun, hpar] at hx5
  rw [hcst] at hpl
  generalize mcNode5 (mpc pcall0 codec) crypto (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) =
      node5 at hx5 hpl
  rw [hx5] at hpl
  have hst' :
      st' = nextState wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) := rfl
  merge_norm
  rw [hst', hnd]
  generalize AbstractCore.nextNodeLocal
    (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) = n' at hpl ⊢
  have hL0 : stepLedger0 wf codec st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
      ctx.checkRequest =
      (ExecutionLedger.step wf (issuers st)
        st.extra.first.second.second.params.period
        st.nodes[d]!.get!.first.second.first.ledger
        (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
          ctx.checkRequest)
        (match EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) with
          | .message _ _ => true | _ => false)).1 := rfl
  rw [hL0]
  have hlow0 := LeafStep.step_low wf (issuers st) st.extra.first.second.second.params.period
    st.nodes[d]!.get!.first.second.first.ledger
    (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
      ctx.checkRequest)
    (match EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) with
      | .message _ _ => true | _ => false)
  have hSt := stable_is_state wf pcall0 cparams crypto codec st d _ q
    ctx.checkRequest h3 h1
  have hpc : apcall.stable ast.extra.priv d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
      ctx.checkRequest = stateStable pcall0 codec (interpretPrivate st) d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
        ctx.checkRequest := rfl
  unfold LedgerLogService.installed
  rw [hb]
  dsimp only
  rw [hpc, hSt]
  have hsf := (stepStable_from wf pcall0 cparams crypto codec st d _ q
    ctx.checkRequest h3 h1).1
  by_cases hS : MCStabilizes (mpc pcall0 codec)
      (mSt st).extra.priv st.nodes[d]!.get!.first.second.first.ledger.low
      (stepStable codec (EnumeratedNetwork.transitionEvent crypto
        (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce).base) q
        (stepCheck (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce)))
  · obtain ⟨s, hs⟩ : ∃ s,
        (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
        q ctx.checkRequest) = some s := Option.isSome_iff_exists.mp hS.1
    have hS' : MCStabilizes (mpc pcall0 codec)
        (mSt st).extra.priv
        (ExecutionLedger.step wf (issuers st)
          st.extra.first.second.second.params.period
          st.nodes[d]!.get!.first.second.first.ledger
          (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
      ctx.checkRequest)
          (match EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) with
            | .message _ _ => true | _ => false)).1.low (stepStable codec
                (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
                ctx.checkRequest) :=
      ⟨hS.1, lt_of_le_of_lt (le_of_eq hlow0) hS.2.1, hS.2.2⟩
    have hpl' : n'.ledger = ExecutionLedger.install
          (ExecutionLedger.step wf (issuers st)
          st.extra.first.second.second.params.period
          st.nodes[d]!.get!.first.second.first.ledger
          (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
      ctx.checkRequest)
          (match EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) with
            | .message _ _ => true | _ => false)).1 (stepStable codec
                (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
                ctx.checkRequest).get!.1
        (CheckpointCodec.decodeState
            (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
            q ctx.checkRequest).get!.2.2).cnts :=
      hpl.trans (by unfold ledgerAfter; exact live_if_pos hS')
    have hgt :
        (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
        q ctx.checkRequest).get!.1 > st.nodes[d]!.get!.first.second.first.ledger.low := hS.2.1
    have hmsg :=
        inv_stable_message wf pcall0 cparams crypto codec st d _ q ctx.checkRequest h3 h1 h4
          hS.1
    rw [hs] at hpl' hgt
    rw [hs]
    simp only [Option.get!_some, Option.map_some] at hpl' hgt ⊢
    cases l with
    | timeout t => exact h5.elim
    | interrupt => exact hmsg.elim
    | message c sr msg ps =>
    rw [ite_eq_left ⟨trivial, lt_of_le_of_lt (le_of_eq hlow0) hgt⟩]
    exact hpl'.symm
  · have hnone : stepStable codec (EnumeratedNetwork.transitionEvent crypto
        (.local_ d ctx l)) q ctx.checkRequest = none := by
      cases hss : stepStable codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ d ctx l)) q ctx.checkRequest with
      | none => rfl
      | some x => exact absurd (hsf (by rw [hss]; rfl)) hS
    have hS' : ¬ MCStabilizes (mpc pcall0 codec)
        (mSt st).extra.priv
        (ExecutionLedger.step wf (issuers st)
          st.extra.first.second.second.params.period
          st.nodes[d]!.get!.first.second.first.ledger
          (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
      ctx.checkRequest)
          (match EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) with
            | .message _ _ => true | _ => false)).1.low
        (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
            q ctx.checkRequest) := by
      rw [hlow0]; exact hS
    have hpl' : n'.ledger = _ :=
        hpl.trans (by unfold ledgerAfter; exact live_if_neg hS')
    rw [hnone]
    exact hpl'.symm

theorem inv_nextNode_at_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (qy : Option Query) (id : NodeID)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[id]!.get! = (vx.node' crypto codec pcall0) st
        (rTr wf pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) id
        (st.nodes[id]!.get h.2) := by
  intro vx
  have hb : ∃ d c l',
      (rTr wf pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy).base =
      .local_ d c l' := by
    unfold rTr ProofBuilder.restrictTransition
    dsimp only
    split <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨d, c, l', hb⟩ := hb
  have hn : (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).nodes =
        ProofBuilder.nextNodes (vx.node' crypto codec pcall0) st
        (rTr wf pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) := by
    unfold nextState ProofBuilder.next
    dsimp only
    rw [hb]
    rfl
  rw [hn]
  unfold ProofBuilder.nextNodes
  rw [getElem!_pos _ id (by simpa using h.1)]
  simp only [Dafny.Seq.getElem_gen]
  obtain ⟨v, hv0⟩ := Option.isSome_iff_exists.mp h.2
  have hv := hv0
  rw [getElem!_pos _ id h.1] at hv
  split
  next n hn' =>
    simp only [Fin.getElem_fin] at hn'
    rw [hv] at hn'
    cases hn'
    simp only [Option.get!_some]
    congr
    exact Option.some_injective _
        (hv0.symm.trans (Option.eq_some_of_isSome h.2))
  next hn' =>
    simp only [Fin.getElem_fin] at hn'
    rw [hv] at hn'
    exact absurd hn' (by simp)

theorem inv_core_held_iff {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (d : NodeID) (cc : CoreAPI.Context)
    (ml : EnumeratedNetwork.LocalTransition Nonce)
    (ab : AbstractCore.ExtraTransition P2) (mn : AbstractCore.Node)
    (hml : ¬ (match ml with | .timeout _ => True | _ => False))
    (hA : AllocOk mn mst.extra.params.issuers mst.extra.params.allotment)
    (hge : ∀ k, k ∈ (AbstractCore.nextNodeLocal pcall crypto codec mst
        ⟨.local_ d cc ml, ab⟩ mn).held →
      k.2 ≥ ExecutionLedger.expected (AbstractCore.nextNodeLocal pcall crypto
        codec mst ⟨.local_ d cc ml, ab⟩ mn).ledger k.1)
    (k : CoreAPI.Key) :
    k ∈ (AbstractCore.nextNodeLocal pcall crypto codec mst
        ⟨.local_ d cc ml, ab⟩ mn).held ↔
      ((k ∈ mn.held ∧ k ∉ cc.executed) ∨
        (AbstractCore.AdmitOk mst.extra.params
            (mcNode2 mst ⟨.local_ d cc ml, ab⟩ mn) mst.extra.params.issuers
            cc.expected cc.wellformed
            (AbstractCore.offered pcall cc
              (EnumeratedNetwork.transitionEvent crypto (.local_ d cc ml))) ∧
          ∃ c, AbstractCore.offered pcall cc
              (EnumeratedNetwork.transitionEvent crypto (.local_ d cc ml)) =
                some c ∧ k = c.key)) ∧
      k.2 ≥ ExecutionLedger.expected (AbstractCore.nextNodeLocal pcall crypto
        codec mst ⟨.local_ d cc ml, ab⟩ mn).ledger k.1 := by
  have hnt : match (⟨.local_ d cc ml, ab⟩ : AbstractCore.Transition P2
      Nonce).base with
      | .local_ _ _ l => (match l with | .timeout _ => False | _ => True)
      | .global _ => False := by cases ml <;> simp_all
  have hAf := live_after_marks pcall crypto codec mst ⟨.local_ d cc ml, ab⟩ mn
    hnt
  have h3 := mc_live3 mst ⟨.local_ d cc ml, ab⟩ mn trivial hA
  simp only at h3
  obtain ⟨hA3, hk3, hk3', -⟩ := h3
  have h4 := mc_live4 pcall crypto mst ⟨.local_ d cc ml, ab⟩ mn trivial hA3
  simp only at h4
  obtain ⟨-, hk4, hk4', hc4, -⟩ := h4
  constructor
  · intro hk
    refine ⟨?_, hge k hk⟩
    obtain ⟨hk4m, -⟩ := hAf.1 k hk
    rcases hk4 k hk4m with ⟨h2m, -⟩ | h
    · obtain ⟨a, b, -⟩ := hk3 k h2m
      exact Or.inl ⟨a, b⟩
    · exact Or.inr h
  · rintro ⟨h | ⟨hok, c, hoc, rfl⟩, hge'⟩
    · exact (hAf.2.2 k (hk4' k (hk3' k h)) hge').1
    · exact (hAf.2.2 _ (hc4 c hoc hok).1 hge').1

theorem inv_step_executed_above (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (dd : ExecutionLedger.Decision) (k : CoreAPI.Key)
    (h : k ∈ (ExecutionLedger.step wf size period xn dd true).2.2) :
    ExecutionLedger.expected (ExecutionLedger.step wf size period xn dd true).1
      k.1 > k.2 :=
  executed_above wf size 0 (ExecutionLedger.record xn dd)
    (ExecutionLedger.record xn dd).log.size
    (ExecutionLedger.boundary (ExecutionLedger.record xn dd).exec period
      (ExecutionLedger.record xn dd).log.size) k h

theorem inv_held_exec_iff (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (dd : ExecutionLedger.Decision) (run : Bool) (q : Query)
    (hlq : AbstractLogManager.LedgerQueryValid size period q.first.second.first xn)
    (exe : List CoreAPI.Key)
    (hexe : exe = if run then (mqy q).executed wf dd else [])
    (k : CoreAPI.Key) (hk : k.2 ≥ ExecutionLedger.expected xn k.1) :
    k ∉ exe ↔ k.2 ≥ ExecutionLedger.expected
      (ExecutionLedger.step wf size period xn dd run).1 k.1 := by
  have hF := xc_step_facts wf size period 0 xn dd run q hlq
  constructor
  · intro hne
    by_contra hlt
    push Not at hlt
    exact hne (by rw [hexe]; exact hF.2.2 k.1 k.2 ⟨hk, hlt⟩)
  · intro hge hex
    rw [hexe] at hex
    cases run with
    | false => simp at hex
    | true =>
      simp only [↓reduceIte] at hex
      rw [mqy_executed, hlq.2.1 wf] at hex
      exact absurd hge (Nat.not_le.mpr
        (inv_step_executed_above wf size period xn dd k hex))

theorem inv_room_iff (params : AbstractCore.Parameters)
    (mn node2 : AbstractCore.Node) (size : Nat) (E : NodeID → Nat)
    (hA2 : AllocOk node2 size params.allotment)
    (h2 : ∀ k, k ∈ node2.held ↔ k ∈ mn.held ∧ k.2 ≥ E k.1)
    (k : CoreAPI.Key) (hk : k.2 ≥ E k.1) :
    (k ∉ node2.held ∧ node2.load < params.capacity ∧
        AbstractCore.allocation node2 k.1 < params.allotment) ↔
    (k ∉ mn.held.keys ∧
      (mn.held.keys.filter (fun k => k.2 ≥ E k.1)).card < params.capacity ∧
      ReplicatedLogServiceAPI.heldOf
        (mn.held.keys.filter (fun k => k.2 ≥ E k.1)) k.1 < params.allotment) := by
  have hkeys : node2.held.keys = mn.held.keys.filter (fun k => k.2 ≥ E k.1) := by
    ext x
    simp only [Dafny.Map.mem_keys, Finset.mem_filter]
    exact h2 x
  obtain ⟨-, hal, -, hload⟩ := hA2
  rw [← hkeys, ← hload, hal k.1]
  unfold heldOf ReplicatedLogServiceAPI.heldOf
  have hn : k ∉ node2.held ↔ k ∉ mn.held.keys := by
    rw [Dafny.Map.mem_keys, h2 k]
    exact ⟨fun h hm => h ⟨hm, hk⟩, fun h hm => h hm.1⟩
  rw [hn]

theorem inv_held_step {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ (.timeout _) => False
      | _ => True)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ast := aState wf codec st
    let atr :
        AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce :=
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall wf pcall0 codec
    match tr.base with
    | .local_ id ctx l =>
      let anode := ast.nodes[id]!.get!
      let xl := LedgerLogService.stepped wf apcall crypto ast atr anode
      let r := LedgerLogService.installed apcall crypto ast atr xl
      let handoff : Finset CoreAPI.Key :=
        match l, ctx.incoming () with
        | .interrupt, some c =>
          if LedgerLogService.AdmitOk wf ast anode xl c then {c.key}
          else ∅
        | _, _ => ∅
      let relay : Finset CoreAPI.Key :=
        match l, atr.abs.relayed with
        | .message _ _ _ _, some k =>
          if LedgerLogService.RelayOk ast ctx anode xl k then {k}
          else ∅
        | _, _ => ∅
      st'.nodes[id]!.get!.first.second.second.held.keys =
        (anode.held ∪ handoff ∪ relay).filter
          (fun k => k.2 ≥ ExecutionLedger.expected r k.1)
    | .global _ => True := by
  intro st' ast atr apcall
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  simp only at h1 h3 h5
  have hnt : ¬ (match l with | .timeout _ => True | _ => False) := by
    cases l <;> simp_all
  obtain ⟨halen, -, haget⟩ := a_nodes wf codec st
  have hanode := haget d h1
  have hNS := inv_node_step_refines wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, abs⟩ (some q) h1 h2 h3 h4 h5
  have hR1 : LedgerLogService.installed apcall crypto ast atr
      (LedgerLogService.stepped wf apcall crypto ast atr
        ast.nodes[d]!.get!) =
      st'.nodes[d]!.get!.first.second.first.ledger := hNS.2.2.2.2
  have hDI := decision_is_state wf pcall0 cparams crypto codec st d _ q
    ctx.checkRequest h3 h1 h4
  have hstepped : LedgerLogService.stepped wf apcall crypto ast atr
      ast.nodes[d]!.get! = stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
        ctx.checkRequest := by
    rw [hanode]
    have halen' : ast.nodes.length = st.nodes.length := halen
    have hper : ast.extra.params.period = period st := rfl
    have hb : atr.base = .local_ d ctx l := rfl
    simp only [LedgerLogService.stepped, hb, hper, stepLedger0, ExecutionLedger.step]
    rw [← hDI.1]
    cases l with
    | timeout t => exact h5.elim
    | _ => rfl
  have hM := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, abs⟩ (some q) h1 h2
  simp only [StepViewsM] at hM
  obtain ⟨hlen, hsome, -, hnd, hmlen, hpar, -⟩ := hM
  have hCL := child_labels wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, abs⟩ (some q) trivial h1 rfl
  obtain ⟨-, hmtr, -⟩ := hCL
  rw [hmtr] at hnd
  have hFe := cCtx_shape_fe wf crypto codec
    (⟨.local_ d ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨hinc, hrr, hexp⟩ := hFe
  have hS3 := cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, hexe, -, -, -, -, -, hwf, -⟩ := hS3
  have hexp' : ∀ s, (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.second.expected s =
      ExecutionLedger.expected (stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
        ctx.checkRequest) s := by
    intro s
    rw [hexp]
    exact stepExpected_at wf pcall0 cparams crypto codec st d _ q
      ctx.checkRequest h3 h1 s
  have hLI : LiveInvar pcall0 codec st := h4.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hAl, hge0, -⟩ := liveInvar_at pcall0 codec st d hLI h1
  have hLI' := liveInvar_local wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, abs⟩ (some q) h1 h2 h3 h4
  have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome = true :=
    ⟨by rw [hlen]; exact h1.1, by rw [hsome d h1.1]; exact h1.2⟩
  obtain ⟨-, hge1, -⟩ := liveInvar_at pcall0 codec _ d hLI' hd'
  have hXL := xc_local (hcore := by core_step_ok) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
    (some q) h1 h2
  simp only at hXL
  have hX' := (hXL.2 d h1).2
  rw [ite_eq_left ⟨rfl, by
    cases l with
    | timeout t => exact (hnt trivial).elim
    | _ => simp [EnumeratedNetwork.transitionEvent]⟩] at hX'
  have hGE := stepLedger_ge wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, abs⟩ (some q) h1 h2 h3 h4
    (by cases l with | timeout t => exact h5.elim | _ => simp)
  simp only at hGE
  have hlq := (query_parts wf pcall0 cparams crypto codec st d _ q h3
      h1).2.2.2.2.2.2.2.1
  have hK1 : ∀ k, k ∈ st.nodes[d]!.get!.first.second.second.held →
      (k ∉ (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.second.executed
        ↔ k.2 ≥ ExecutionLedger.expected (stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
        ctx.checkRequest) k.1) := fun k hk =>
    inv_held_exec_iff wf (issuers st) (period st)
      st.nodes[d]!.get!.first.second.first.ledger _ _ q hlq _ hexe k
      (hge0 k hk)
  dsimp only
  merge_norm
  rw [hR1, hstepped, hnd]
  merge_norm at hge1 hX'
  rw [hnd] at hge1 hX'
  have hml : ¬ (match coreLabel codec l with | .timeout _ => True | _ => False) :=
    fun h => (show ¬ (match (generalizing := false) l with | .timeout _ => True | _ => False) by
      cases l with | timeout t => exact h5.elim | _ => simp) ((coreLabel_timeout_iff codec l).1 h)
  have hA : AllocOk (CoreView.mergeNode st.nodes[d]!.get!.first.second) (mSt st).extra.params.issuers
      (mSt st).extra.params.allotment := by
    rw [hpar]; exact hAl
  have hIff := inv_core_held_iff (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) d
    (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.second
    (coreLabel codec l) (mergeT abs.first.second)
    (CoreView.mergeNode st.nodes[d]!.get!.first.second) hml hA hge1
  have h3' := mc_live3 (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.second
      (coreLabel codec l),
      (mergeT abs.first.second)⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial hA
  simp only at h3'
  obtain ⟨hA2, hk2a, hk2b, -⟩ := h3'
  have hanode' : ast.nodes[d]!.get! =
      ({ ledger := st.nodes[d]!.get!.first.second.first.ledger,
         held := st.nodes[d]!.get!.first.second.second.held.keys } :
           LedgerLogService.Node) := hanode
  have hAheld : ast.nodes[d]!.get!.held = st.nodes[d]!.get!.first.second.second.held.keys :=
    by rw [hanode']
  have hl : ast.nodes.length = (mSt st).nodes.length := halen.trans hmlen.symm
  have hcap : ast.extra.params.capacity = (mSt st).extra.params.capacity := by
    rw [hpar]; rfl
  have hall : ast.extra.params.allotment = (mSt st).extra.params.allotment := by
    rw [hpar]; rfl
  have hrel : atr.abs.relayed = relayedOf st st' ⟨.local_ d ctx l, abs⟩ := rfl
  rw [hrel]
  have hctx' : CtxOk st ctx := hctx
  generalize hcc : (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.second
    = cc at hinc hrr hexp' hexe hwf hK1 hge1 hX' hIff hA2 hk2a hk2b hnd ⊢
  generalize hml_def : coreLabel codec l = ml
    at hml hge1 hX' hIff hA2 hk2a hk2b hnd ⊢
  generalize hXL : stepLedger0 wf codec st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q
      ctx.checkRequest = XL at hexp' hK1 hGE ⊢
  generalize hmn : st.nodes[d]!.get!.first.second = mn
    at hAl hge0 hK1 hIff hA2 hk2a hk2b hAheld hA hX' hnd ⊢
  have hkeys2 : ∀ k, k ∈ (mcNode2 (mSt st) ⟨.local_ d cc ml, (mergeT abs.first.second)⟩
      (CoreView.mergeNode mn)).held ↔ k ∈ mn.held ∧ k.2 ≥ ExecutionLedger.expected XL k.1 := by
    intro k
    constructor
    · intro hk
      obtain ⟨a, b, -⟩ := hk2a k hk
      exact ⟨a, (hK1 k a).1 b⟩
    · rintro ⟨a, b⟩
      exact hk2b k ⟨a, (hK1 k a).2 b⟩
  have hAdm : ∀ c : CoreAPI.Candidate,
      AbstractCore.AdmitOk (mSt st).extra.params
        (mcNode2 (mSt st) ⟨.local_ d cc ml, (mergeT abs.first.second)⟩ (CoreView.mergeNode mn))
        (mSt st).extra.params.issuers cc.expected cc.wellformed (some c) ↔
      LedgerLogService.AdmitOk wf ast ast.nodes[d]!.get! XL c := by
    intro c
    simp only [AbstractCore.AdmitOk, LedgerLogService.AdmitOk,
      LedgerLogService.RoomFor, hexp', hwf, hAheld, hcap, hall]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
      have := (inv_room_iff (mSt st).extra.params (CoreView.mergeNode mn) _ (mSt st).extra.params.issuers
        (fun s => ExecutionLedger.expected XL s) hA2 hkeys2 c.key a3).1
        ⟨a2, a5, a6⟩
      exact ⟨⟨a1, this.1, a3, this.2.1, this.2.2⟩, a4, a7⟩
    · rintro ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩
      have := (inv_room_iff (mSt st).extra.params (CoreView.mergeNode mn) _ (mSt st).extra.params.issuers
        (fun s => ExecutionLedger.expected XL s) hA2 hkeys2 c.key a3).2
        ⟨a2, a4, a5⟩
      exact ⟨a1, this.1, a3, a6, this.2.1, this.2.2, a7⟩
  have hNew : ∀ c : CoreAPI.Candidate,
      AbstractCore.AdmitOk (mSt st).extra.params
        (mcNode2 (mSt st) ⟨.local_ d cc ml, (mergeT abs.first.second)⟩ (CoreView.mergeNode mn))
        (mSt st).extra.params.issuers cc.expected cc.wellformed (some c) →
      c.key ∉ mn.held := by
    intro c hok hm
    obtain ⟨-, a2, a3, -⟩ := hok
    rw [hexp'] at a3
    exact a2 ((hkeys2 c.key).2 ⟨hm, a3⟩)
  ext k
  rw [Dafny.Map.mem_keys, hIff k, Finset.mem_filter]
  rw [show st'.nodes[d]!.get!.first.second.first.ledger =
    (CoreView.mergeNode st'.nodes[d]!.get!.first.second).ledger from rfl, hnd]
  refine and_congr_left (fun hge => ?_)
  have hNE : k ∈ mn.held → k ∉ cc.executed := fun hk =>
    (hK1 k hk).2 (le_trans (hGE k.1 (hAl.1 k hk)) (by rw [hX'] at hge; exact hge))
  rw [hAheld]
  simp only [Finset.mem_union, Dafny.Map.mem_keys]
  cases l with
  | timeout t => exact h5.elim
  | interrupt =>
    have hmi : ml = .interrupt := by rw [← hml_def, coreLabel_interrupt]
    subst hmi
    have hoc : AbstractCore.offered (mpc pcall0 codec) cc
        (EnumeratedNetwork.transitionEvent crypto (.local_ d cc .interrupt)) =
        ctx.incoming () := by
      show cc.incoming () = ctx.incoming ()
      rw [hinc]; rfl
    rw [hoc]
    cases hci : ctx.incoming () with
    | none =>
      dsimp only
      constructor
      · rintro (⟨hk, -⟩ | ⟨-, c', hc', -⟩)
        · exact Or.inl (Or.inl hk)
        · cases hc'
      · rintro ((hk | hk) | hk)
        · exact Or.inl ⟨hk, hNE hk⟩
        · exact absurd hk (Finset.notMem_empty _)
        · exact absurd hk (Finset.notMem_empty _)
    | some c =>
      dsimp only
      constructor
      · rintro (⟨hk, -⟩ | ⟨hok, c', hc', rfl⟩)
        · exact Or.inl (Or.inl hk)
        · cases hc'
          refine Or.inl (Or.inr ?_)
          rw [ite_eq_left ((hAdm c).1 hok)]
          exact Finset.mem_singleton_self _
      · rintro ((hk | hk) | hk)
        · exact Or.inl ⟨hk, hNE hk⟩
        · by_cases hs : LedgerLogService.AdmitOk wf ast
              ast.nodes[d]!.get! XL c
          · rw [ite_eq_left hs, Finset.mem_singleton] at hk
            exact Or.inr ⟨(hAdm c).2 hs, c, rfl, hk⟩
          · rw [ite_eq_right hs] at hk; exact absurd hk (Finset.notMem_empty _)
        · exact absurd hk (Finset.notMem_empty _)
  | message a b m p =>
    generalize hor : relayedOf st st'
      ⟨.local_ d ctx (.message a b m p), abs⟩ = orl
    have hro := hor
    unfold relayedOf at hro
    dsimp only at hro
    split at hro
    next hex =>
      subst hro
      obtain ⟨hk0a, hk0b⟩ := Classical.choose_spec hex
      generalize Classical.choose hex = k0 at hk0a hk0b ⊢
      rw [show st'.nodes[d]!.get!.first.second.second.held = _ from
        congrArg (fun n => n.held) hnd] at hk0a
      rw [hmn] at hk0b
      rcases ((hIff _).1 hk0a).1 with ⟨hk0m, -⟩ | ⟨hok0, c0, hoc0, hk0e⟩
      · exact absurd hk0m hk0b
      have hok0' := hok0
      rw [hoc0] at hok0'
      have hRel : LedgerLogService.RelayOk ast ctx ast.nodes[d]!.get!
          XL k0 := by
        refine ⟨hk0e ▸ ((hAdm c0).1 hok0').1, c0.proof, c0.val, ?_⟩
        have hu := offered_unseals_m st ctx hctx' (mpc pcall0 codec)
           cc hinc hrr _ c0 hoc0 hok0'.2.2.2.2.2.2
        exact ⟨hu.1, hu.2.trans hk0e.symm⟩
      dsimp only
      rw [ite_eq_left hRel]
      constructor
      · rintro (⟨hk, -⟩ | ⟨hok, c, hoc, rfl⟩)
        · exact Or.inl (Or.inl hk)
        · rw [hoc0] at hoc
          cases hoc
          exact Or.inr (Finset.mem_singleton.mpr hk0e.symm)
      · rintro ((hk | hk) | hk)
        · exact Or.inl ⟨hk, hNE hk⟩
        · exact absurd hk (Finset.notMem_empty _)
        · rw [Finset.mem_singleton] at hk
          subst hk
          exact Or.inr ⟨hok0, c0, hoc0, hk0e⟩
    next hex =>
      subst hro
      dsimp only
      constructor
      · rintro (⟨hk, -⟩ | ⟨hok, c, hoc, rfl⟩)
        · exact Or.inl (Or.inl hk)
        · exfalso
          have hok' := hok
          rw [hoc] at hok'
          refine hex ⟨c.key, ?_, ?_⟩
          · rw [show st'.nodes[d]!.get!.first.second.second.held = _ from
              congrArg (fun n => n.held) hnd]
            exact (hIff c.key).2 ⟨Or.inr ⟨hok, c, hoc, rfl⟩, hge⟩
          · rw [hmn]; exact hNew c hok'
      · rintro ((hk | hk) | hk)
        · exact Or.inl ⟨hk, hNE hk⟩
        · exact absurd hk (Finset.notMem_empty _)
        · exact absurd hk (Finset.notMem_empty _)

theorem inv_tnc_msg {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st tr.base qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      (match tr.base with | .local_ _ _ _ => True | .global _ => False))
    (h4 : match tr.base with
      | .local_ dest _ l => dest = id ∧
          (match l with | .timeout _ => False | _ => True)
      | .global _ => False) :
    let cparams :=
        ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall wf pcall0))
          (vx.node' crypto codec pcall0)
      (avx.node' crypto codec (interpretPrivateCall wf pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy id := by
  intro cparams vx avx
  rintro ⟨-, hqv, hid, hids, hcs⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.2.2.elim
  | local_ dest ctx l =>
  obtain ⟨rfl, hT⟩ := h4
  dsimp only
  have hnode :=
      inv_nextNode_at_aux wf pcall0 cparams crypto codec st dest ctx l abs qy
      dest ⟨hid, hids⟩
  dsimp only at hnode
  erw [← hnode]
  simp only [avx, aVx, LedgerLogService.spec]
  unfold LedgerLogService.nextNode
  have hq := hqv.1.mp ⟨hid, hids⟩
  cases qy with
  | none => simp at hq
  | some q =>
  have h3' := hqv.2 q rfl
  have hNS := inv_node_step_refines wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) ⟨hid, hids⟩ rfl h3' h1
      (by cases l with | timeout t => exact hT.elim | _ => trivial)
  have hMC := mc_local wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) ⟨hid, hids⟩ rfl
  simp only at hNS hMC
  obtain ⟨-, -, -, -, hi1⟩ := hNS
  obtain ⟨-, -, haget⟩ := a_nodes wf codec st
  have hin : interpretNodeAt wf codec st dest (st.nodes[dest]!.get hids) =
      (aState wf codec st).nodes[dest]!.get! := by
    rw [haget dest ⟨hid, hids⟩, Option.get_eq_get!]; rfl
  simp only [↓reduceIte, interpretNode]
  rw [hin]
  unfold interpretNodeAt LedgerLogService.nextNodeLocal
  dsimp only
  have hH := inv_held_step wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) ⟨hid, hids⟩ rfl h3' h1
      (by cases l with | timeout t => exact hT.elim | _ => trivial)
      (ctxOk_of_contextStep wf codec st ⟨.local_ dest ctx l, abs⟩ _
        ⟨hid, hids⟩ hcs)
  simp only at hH
  cases l with
  | timeout t => exact hT.elim
  | interrupt =>
    simp only [LedgerLogService.node_mk_injEq]
    exact ⟨hi1.symm, hH⟩
  | message c s m p =>
    simp only [LedgerLogService.node_mk_injEq]
    exact ⟨hi1.symm, hH⟩

theorem inv_tnc_timeout {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st tr.base qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      (match tr.base with | .local_ _ _ _ => True | .global _ => False))
    (h4 : match tr.base with
      | .local_ dest _ l => dest = id ∧
          (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let cparams :=
        ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall wf pcall0))
          (vx.node' crypto codec pcall0)
      (avx.node' crypto codec (interpretPrivateCall wf pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy id := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have _ := h1
  intro cparams vx avx
  rintro ⟨-, hqv, hid, hids, -⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.2.2.elim
  | local_ dest ctx l =>
  obtain ⟨rfl, hT⟩ := h4
  dsimp only
  have hnode :=
      inv_nextNode_at_aux wf pcall0 cparams crypto codec st dest ctx l abs qy
      dest ⟨hid, hids⟩
  dsimp only at hnode
  erw [← hnode]
  simp only [avx, aVx, LedgerLogService.spec]
  unfold LedgerLogService.nextNode
  have hq := hqv.1.mp ⟨hid, hids⟩
  have hM :=
    stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
    ⟨hid, hids⟩ hq
  cases qy with
  | none => simp at hq
  | some q =>
  simp only [StepViewsM] at hM
  obtain ⟨-, -, hmb, hnd, -⟩ := hM
  rcases hmtr : mTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) with
    ⟨mb, mab⟩
  rw [hmtr] at hmb hnd
  cases mb with
  | global g => exact hmb.elim
  | local_ md mctx ml =>
  obtain ⟨-, htm, -⟩ := hmb
  have hmt :
      match (⟨.local_ md mctx ml, mab⟩ : AbstractCore.Transition P2
      Nonce).base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False := by
    cases l with
    | timeout t =>
      cases ml with
      | timeout t' => trivial
      | _ => simp [EnumeratedNetwork.transitionEvent] at htm
    | _ => exact hT.elim
  obtain ⟨-, -, -, hl, -⟩ :=
    mc_timeout_keeps (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) ⟨.local_ md mctx ml, mab⟩
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second) hmt
  have hheld : (AbstractCore.nextNodeLocal (mpc pcall0 codec)
      crypto (coreCodec codec) (mSt st) ⟨.local_ md mctx ml, mab⟩
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)).held =
      st.nodes[dest]!.get!.first.second.second.held := by
    cases ml with
    | timeout t' =>
      exact (mcTimeoutAux (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st) ⟨.local_ md mctx (.timeout t'), mab⟩
        (CoreView.mergeNode st.nodes[dest]!.get!.first.second) md mctx t' rfl).1
    | _ => exact hmt.elim
  cases l with
  | timeout t =>
    simp only [↓reduceIte, LedgerLogService.nextNodeLocal,
      interpretNode, interpretNodeAt, Option.get_eq_get!]
    merge_norm
    simp only [hnd, hl, hheld]; rfl
  | _ => exact hT.elim

theorem inv_tnc_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st tr.base qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      (match tr.base with | .local_ _ _ _ => True | .global _ => False))
    (h4 : match tr.base with
      | .local_ dest _ _ => dest ≠ id
      | .global _ => False) :
    let cparams :=
        ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall wf pcall0))
          (vx.node' crypto codec pcall0)
      (avx.node' crypto codec (interpretPrivateCall wf pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy id := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro cparams vx avx
  rintro ⟨hinv, hqv, hid, hids, -⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.2.2.elim
  | local_ dest ctx l =>
  simp only at h4
  dsimp only
  have hnode :=
      inv_nextNode_at_aux wf pcall0 cparams crypto codec st dest ctx l abs
      qy id ⟨hid, hids⟩
  dsimp only at hnode
  erw [← hnode]
  simp only [avx, aVx, LedgerLogService.spec]
  unfold LedgerLogService.nextNode
  have hc :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[id]!.get!.first.second = st.nodes[id]!.get!.first.second := by
    by_cases hloc : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · have hq := hqv.1.mp hloc
      have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy hloc hq
      cases qy with
      | none => simp at hq
      | some q =>
      simp only [StepViewsM] at hM
      exact hM.2.2.2.2.2.2 id ⟨hid, Ne.symm h4, hids⟩
    · rw [(byzantine_local wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy hloc).2.2.2]
  simp only [interpretNode, interpretNodeAt, h4, ↓reduceIte, hc,
      Option.get_eq_get!]

theorem transition_node_condition_at {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (id : NodeID) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall wf pcall0))
          (vx.node' crypto codec pcall0)
      (avx.node' crypto codec (interpretPrivateCall wf pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy id := by
  intro cparams vx avx
  rintro ⟨hinv, hqv, hid, hids, hcs⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    by_cases hd : dest = id
    · by_cases ht : (match (generalizing := false)
          l with | .timeout _ => True | _ => False)
      · exact inv_tnc_timeout wf pcall0 crypto codec aparams st
          ⟨.local_ dest ctx l, abs⟩ qy id hinv hqv
          ⟨hid, hids, trivial⟩ ⟨hd, ht⟩ ⟨hinv, hqv, hid, hids, hcs⟩
      · exact inv_tnc_msg wf pcall0 crypto codec aparams st
          ⟨.local_ dest ctx l, abs⟩ qy id hinv hqv ⟨hid, hids, trivial⟩
            ⟨hd, by cases l with | timeout t => exact ht trivial | _ => trivial⟩
          ⟨hinv, hqv, hid, hids, hcs⟩
    · exact inv_tnc_other wf pcall0 crypto codec aparams st
        ⟨.local_ dest ctx l, abs⟩ qy id hinv hqv
        ⟨hid, hids, trivial⟩ hd ⟨hinv, hqv, hid, hids, hcs⟩

theorem stepLedger_no_msg {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : match evt with | .message _ _ => False | _ => True) :
    (stepStable codec evt qy chk).isNone = true ∧
    stepLedger wf pcall0 codec st id evt qy chk =
      stepLedger0 wf codec st id evt qy chk := by
  have hn : (stepStable codec evt qy chk).isNone = true := by
    cases h : stepStable codec evt qy chk with
    | none => rfl
    | some s =>
      exfalso
      have :=
          inv_stable_message wf pcall0 cparams crypto codec st id evt qy chk h1
          h2 h3 (by rw [h]; rfl)
      revert this h4
      cases evt <;> simp
  refine ⟨hn, ?_⟩
  simp only [stepLedger]
  apply live_if_neg
  intro hS
  rw [Option.isNone_iff_eq_none] at hn
  rw [hn] at hS
  exact absurd hS.1 (by simp)

theorem node_step_refines {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ (.timeout _) => False
      | _ => True) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ast := aState wf codec st
    let atr :
        AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce :=
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }
    let apcall := interpretPrivateCall wf pcall0 codec
    match tr.base with
    | .local_ id _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      ast.nodes.length = st.nodes.length ∧ ast.nodes[id]!.isSome = true ∧
      (let anode := ast.nodes[id]!.get!
       let stepped :=
         LedgerLogService.stepped wf apcall crypto ast atr anode
       let mn' := st'.nodes[id]!.get!.first.second
       LedgerLogService.installed apcall crypto ast atr stepped =
         mn'.ledger)
    | .global _ => False :=
  inv_node_step_refines wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5

theorem invar_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy }) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    InvarHelper wf pcall0 codec st' ∧
    LogExtends st.extra.first.first.log st'.extra.first.first.log := by
  by_cases hd : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  · obtain ⟨hqs, hq3⟩ :=
        live_query_at wf pcall0 cparams crypto codec st tr qy h2 hd
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact hd.elim
    | local_ d ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
    have hI :=
      invar_local wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) hd hqs hq3 h1
    exact ⟨hI.1 (ctxOk_of_contextStep wf codec st ⟨.local_ d ctx l, ab⟩ _ hd h3),
      hI.2.1⟩
  · have hI := invar_byzantine wf pcall0 cparams crypto codec st tr qy hd h1
    refine ⟨hI.1, ?_⟩
    have e : (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.first.log = st.extra.first.first.log := hI.2.1
    rw [e]
    intro n hn
    exact ⟨hn, rfl⟩

theorem slot_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (x : NodeID) (t t' : Nat)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (hx : x < st.nodes.length ∧ st.nodes[x]!.isSome = true)
    (hcan : CanFetch st x)
    (hrec : RecordedSomewhere st st.nodes[x]!.get!.first.second.first.ledger.exec)
    (hlt : st.nodes[x]!.get!.first.second.first.ledger.exec < t) (htt : t' ≤ t)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := st.nodes[x]!.get!.first.second.first.ledger.exec
    let e' := st'.nodes[x]!.get!.first.second.first.ledger.exec
    t' - e' < t - e ∨
      (t' - e' = t - e ∧ e' = e ∧
        ¬ FairU wf pcall0 cparams crypto codec (.extraF (.slotF x e)) st tr qy) := by
  intro st' e e'
  obtain ⟨-, -, hxg⟩ := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h2
  obtain ⟨-, -, hxe, -⟩ := hxg x hx
  rcases Nat.lt_or_ge e e' with hmove | hstay
  · left; unfold SeqNum at *; omega
  have hex : e' = e := le_antisymm hstay hxe
  rcases Nat.lt_or_eq_of_le htt with htl | hte
  · left; unfold SeqNum at *; omega
  subst hte
  refine Or.inr ⟨by rw [hex], hex, fun hF => ?_⟩
  have hgt : e < e' := hF ⟨hx.1, hx.2, hcan, h3, rfl, hrec⟩
  exact absurd hex (Nat.ne_of_gt hgt)

theorem p1_core {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : ClocksFresh st) (h3 : FetchReady wf st src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.stable = true ∧ ClocksFresh st' ∧
    st'.nodes.length = st.nodes.length ∧ st'.nodes[at_]!.isSome = true ∧
    ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
    P1Dec wf pcall0 cparams crypto codec st tr qy src cnt at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  have hsrc : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true :=
      ⟨h1.2.2.2.1, h1.2.2.2.2.1⟩
  have hSF := step_frame_aux wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hstab, -, hlen, hsome, -⟩ := hSF
  have hCF := clocksFresh_kept_aux wf pcall0 cparams crypto codec st tr qy
    h1.2.2.1 (Or.inl h2) (Or.inl h2)
  have hIS := invar_step wf pcall0 cparams crypto codec st tr qy h1.1 h1.2.1
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hXL := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1.2.1
  have hSR := src_results_kept wf pcall0 cparams crypto codec st tr qy src at_
    hsrc h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hsome', hexp⟩ := hSR
  have hNO : NodesOk wf st := h1.1.2.2.2.1
  have hNS := nStar_spec wf st src at_ h3
  have hEB := exec_below_ready wf st src at_ (nStar wf st src at_) hNO hsrc
    hNS.1
  refine ⟨hstab h1.2.2.1, hCF, hlen, hsome', hexp, ?_⟩
  · have hsrc' : at_ < st'.nodes.length ∧ st'.nodes[at_]!.isSome = true :=
      ⟨by rw [hlen]; exact hsrc.1, hsome'⟩
    have hslot : ∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
        ∀ m, HasSlot st.nodes[h]!.get!.first.second.first.ledger m →
          HasSlot st'.nodes[h]!.get!.first.second.first.ledger m :=
      fun h hh => (hXL.2.2 h hh).2.1
    have hRK := ready_kept_pure wf st st' src at_ (nStar wf st src at_) hNO hsrc
      ⟨hlen, hsome⟩ hslot hIS.2 hexp hNS.1
      (issuers_step wf pcall0 cparams crypto codec st tr qy)
    have hfr' : FetchReady wf st' src at_ := ⟨hsrc'.1, hsrc'.2, _, hRK⟩
    have hNS' := nStar_spec wf st' src at_ hfr'
    have hnle : nStar wf st' src at_ ≤ nStar wf st src at_ := by
      by_contra hc
      exact hNS'.2 _ (Nat.lt_of_not_le hc) hRK
    have hcan : CanFetch st at_ := held_pos_bs st at_ _ (h1.2.2.2.2.2.2.1 at_ hsrc).2
    have hrec := (nStar_spec wf st src at_ h3).1.1 _ hEB
    rcases slot_step wf pcall0 cparams crypto codec st tr qy at_
        (nStar wf st src at_ + 1) (nStar wf st' src at_ + 1) h1.2.1 h1.2.2.1 hsrc hcan
        hrec (by unfold SeqNum at *; omega) (Nat.succ_le_succ hnle) hcore with
      hd | ⟨hd, hex, hnf⟩
    · exact ⟨hsrc'.1, hsrc'.2, hfr', Or.inl hd⟩
    · exact ⟨hsrc'.1, hsrc'.2, hfr', Or.inr ⟨hd, hex, hnf⟩⟩

theorem task_phase1 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h2 : P1Ctx wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
      crypto codec st tr qy src cnt at_) (h3 : ClocksFresh st)
    (h4 : FetchReady wf st src at_) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureDeliver wf st src at_)
        (fun _ => LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec)
          crypto src cnt at_)
        (fun _ _ => True) () st tr qy := by
  apply task_at_intro_bs
  intro _ cparams vx st' m m'
  right
  have hP := p1_core wf pcall0 cparams crypto codec st tr qy src at_ cnt h2 h3 h4
  have hst'e : st' = nextState wf pcall0 cparams crypto codec st tr qy := rfl
  dsimp only at hP
  rw [← hst'e] at hP
  obtain ⟨hst', hcf', hlen', hsome', hexp, hdec⟩ := hP
  have hsrc : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true :=
    ⟨h2.2.2.2.1, h2.2.2.2.2.1⟩
  have hm : m = ((.catchingUp,
      nStar wf st src at_ + 1 - st.nodes[at_]!.get!.first.second.first.ledger.exec),
      .extraF (.slotF at_ st.nodes[at_]!.get!.first.second.first.ledger.exec)) := by
    simp only [m, measureDeliver]
    rw [live_if_neg (not_not.mpr h2.2.2.1), live_if_neg (not_not.mpr h3),
      live_if_pos (Or.inr h4)]
  rw [hm]
  · obtain ⟨-, -, hfr', hdec⟩ := hdec
    dsimp only at hdec hfr'
    rw [← hst'e] at hdec hfr'
    have hm' : m' = ((.catchingUp,
          nStar wf st' src at_ + 1 - st'.nodes[at_]!.get!.first.second.first.ledger.exec),
          .extraF (.slotF at_ st'.nodes[at_]!.get!.first.second.first.ledger.exec)) := by
      simp only [m', measureDeliver]
      rw [live_if_neg (not_not.mpr hst'), live_if_neg (not_not.mpr hcf'),
          live_if_pos (Or.inr hfr')]
    rw [hm']
    rcases hdec with hz | ⟨hz, hex, hf⟩
    · left
      exact uLess_pair _ _ _ hz
    · right
      refine ⟨hf, ?_, ?_⟩
      · simp only [hz]
      · simp only [hex]

theorem p2_pre {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    st'.stable = true ∧ ClocksFresh st' ∧ st'.delay = st.delay ∧
    InvarHelper wf pcall0 codec st' ∧
    LogExtends st.extra.first.first.log st'.extra.first.first.log ∧
    st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
    ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
    maxEpoch st' ≥ maxEpoch st ∧
    (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      (∀ m, m ∈ st.nodes[h]!.get!.first.second.first.ledger.log ∧
        m ≥ st'.nodes[h]!.get!.first.second.first.ledger.low →
        m ∈ st'.nodes[h]!.get!.first.second.first.ledger.log) ∧
      (∀ m, HasSlot st.nodes[h]!.get!.first.second.first.ledger m →
          HasSlot st'.nodes[h]!.get!.first.second.first.ledger m) ∧
      st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low ∧
      st'.nodes[h]!.get!.first.second.first.ledger.exec ≥
        st.nodes[h]!.get!.first.second.first.ledger.exec ∧
      st'.nodes[h]!.get!.first.second.second.epoch ≥
        st.nodes[h]!.get!.first.second.second.epoch ∧
      st'.nodes[h]!.get!.first.second.second.suspected ≥
        st.nodes[h]!.get!.first.second.second.suspected ∧
      st.nodes[h]!.get!.second.voted ⊆ st'.nodes[h]!.get!.second.voted ∧
      (∀ s : NodeID, s < issuers st →
        ExecutionLedger.expected st'.nodes[h]!.get!.first.second.first.ledger s ≥
          ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger
            s)) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain
      ⟨⟨hinv, hqv, hstab, hs1, hs2, -, -, -, -, -, -, -, -, hnm, hcs⟩, hcf, -⟩ :=
      h1
  obtain ⟨hstab', hdel, hlen, hsome, -⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have hcf' :=
    clocksFresh_kept wf pcall0 cparams crypto codec st tr qy hstab (Or.inl hcf)
    (Or.inl hcf)
  obtain ⟨hinv', hext⟩ :=
      invar_step wf pcall0 cparams crypto codec st tr qy hinv hqv hcs
  obtain ⟨-, -, hsrc⟩ :=
      src_results_kept wf pcall0 cparams crypto codec st tr qy
      src at_ ⟨hs1, hs2⟩ hnm
  have hmax := maxEpoch_grows wf pcall0 cparams crypto codec st tr qy at_
      hinv hqv ⟨hs1, hs2⟩
  obtain ⟨-, -, hx⟩ := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hqv
  obtain ⟨-, -, hn⟩ :=
      nodes_grow wf pcall0 cparams crypto codec st tr qy hinv hqv
  refine ⟨hlen, hsome, hstab' hstab, hcf', hdel, hinv', hext,
    params_kept_aux_bs wf pcall0 cparams crypto codec st tr qy, hsrc, hmax, ?_⟩
  intro h hh
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx h hh
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn h hh
  exact ⟨fun m hm => (hx1 m hm).1, hx2, hx4, hx3, hn1, hn2, hn3, hn4⟩

theorem p2Same_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st)
    (h3 : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h4 : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy)
        src at_) : P2Same wf pcall0 cparams crypto codec st tr qy src cnt at_ := by
  obtain ⟨hlen, hsome, hstab, hcf, -, hinv, hext, -, hsrc, -, hh⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  refine ⟨hlen, hsome, hstab, hcf, hinv, hext, hsrc, h3, h4, h2, ?_⟩
  intro h hh'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hh h hh'
  have hh'' :
      h < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[h]!.isSome =
        true :=
    ⟨by rw [hlen]; exact hh'.1, by rw [hsome h hh'.1]; exact hh'.2⟩
  have hok := (hinv.2.2.2.1 h hh'').1.2.2.2.1
  exact ⟨a1, a2, a3, hok, a4, a5, a6, a7, a8⟩

theorem measure_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : ClocksFresh st)
    (h5 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h6 : ¬ (match tr.base with
      | .local_ dest _ (.message _ _ _ _) => dest = at_
      | _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.stable = true ∧
    ClocksFresh st' ∧
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[at_]!.isSome = true ∧
    st'.nodes[at_]!.get!.first.second.first.ledger =
        st.nodes[at_]!.get!.first.second.first.ledger := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hstab, -, hlen, hsome, -⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have hcf := clocksFresh_kept wf pcall0 cparams crypto codec st tr qy h3
      (Or.inl h4) (Or.inl h4)
  refine ⟨hstab h3, hcf, hlen, by rw [hsome at_ h5.1]; exact h5.2, ?_⟩
  obtain ⟨base, ab⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · have := (child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ab⟩ qy trivial).1
    show (nextState wf pcall0 cparams crypto codec st _
        qy).nodes[at_]!.get!.first.second.first.ledger = _
    rw [this]
  by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · obtain ⟨q, rfl, hqv⟩ := bad_query_at wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ qy dest ctx l h2 rfl hd
    obtain ⟨-, hx⟩ := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ (some q) hd rfl
    have hl := (hx at_ h5).2
    show (nextState wf pcall0 cparams crypto codec st _
        _).nodes[at_]!.get!.first.second.first.ledger = _
    rw [hl]
    split_ifs with hc
    · obtain ⟨rfl, hnt⟩ := hc
      cases l with
      | message a b m p => exact absurd rfl h6
      | timeout t => exact absurd trivial hnt
      | interrupt =>
        have hdf := decision_facts wf pcall0 cparams crypto codec st
          ⟨.local_ at_ ctx .interrupt, ab⟩ (some q) hd rfl hqv h1
        have hdn := hdf.2.2.2.2.2.1 (by simp [EnumeratedNetwork.transitionEvent])
        obtain ⟨-, he⟩ :=
          stepLedger_no_msg wf pcall0 cparams crypto codec st at_ _ q
          ctx.checkRequest hqv hd h1 (by simp [EnumeratedNetwork.transitionEvent])
        rw [he]
        simp only [EnumeratedNetwork.transitionEvent] at hdn ⊢
        unfold stepLedger0 ExecutionLedger.step ExecutionLedger.record
        rw [Option.isNone_iff_eq_none.1 hdn]
        simp
    · rfl
  · have := (byzantine_local wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ qy hd).2.2.2
    show (nextState wf pcall0 cparams crypto codec st _
        qy).nodes[at_]!.get!.first.second.first.ledger = _
    rw [this]

theorem catch_ledger_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (p : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h5 : p < st.nodes.length ∧ st.nodes[p]!.isSome = true)
    (h6 : ¬ (match tr.base with
      | .local_ dest _ (.message _ _ _ _) => dest = p
      | _ => False)) :
    (nextState wf pcall0 cparams crypto codec st tr qy).nodes[p]!.get!.first.second.first.ledger =
        st.nodes[p]!.get!.first.second.first.ledger := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨base, ab⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · have := (child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ab⟩ qy trivial).1
    show (nextState wf pcall0 cparams crypto codec st _
        qy).nodes[p]!.get!.first.second.first.ledger = _
    rw [this]
  by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · obtain ⟨q, rfl, hqv⟩ := bad_query_at wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ qy dest ctx l h2 rfl hd
    obtain ⟨-, hx⟩ := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ (some q) hd rfl
    have hl := (hx p h5).2
    show (nextState wf pcall0 cparams crypto codec st _
        _).nodes[p]!.get!.first.second.first.ledger = _
    rw [hl]
    split_ifs with hc
    · obtain ⟨rfl, hnt⟩ := hc
      cases l with
      | message a b m pp => exact absurd rfl h6
      | timeout t => exact absurd trivial hnt
      | interrupt =>
        have hdf := decision_facts wf pcall0 cparams crypto codec st
          ⟨.local_ p ctx .interrupt, ab⟩ (some q) hd rfl hqv h1
        have hdn := hdf.2.2.2.2.2.1 (by simp [EnumeratedNetwork.transitionEvent])
        obtain ⟨-, he⟩ :=
          stepLedger_no_msg wf pcall0 cparams crypto codec st p _ q
          ctx.checkRequest hqv hd h1 (by simp [EnumeratedNetwork.transitionEvent])
        rw [he]
        simp only [EnumeratedNetwork.transitionEvent] at hdn ⊢
        unfold stepLedger0 ExecutionLedger.step ExecutionLedger.record
        rw [Option.isNone_iff_eq_none.1 hdn]
        simp
    · rfl
  · have := (byzantine_local wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ qy hd).2.2.2
    show (nextState wf pcall0 cparams crypto codec st _
        qy).nodes[p]!.get!.first.second.first.ledger = _
    rw [this]

theorem deliver_moves_fair {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : AbstractReplicatedLogService.Counter)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st tr.base qy)
    (h5 : LedgerLogService.DeliverEnabled (aState wf codec st) src cnt at_)
    (h6 : SrcMoves wf pcall0 cparams crypto codec st tr qy src at_) :
    LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec) crypto src cnt at_
        (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNode wf) st)
        { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto codec st tr qy } := by
  obtain ⟨ha1, ha2, ha3⟩ := a_nodes wf codec st
  obtain ⟨⟨node, hnode⟩, hall, -⟩ := h5
  obtain ⟨hexp, hheld⟩ := hall at_ node hnode
  obtain ⟨hs1, hs2, hnd⟩ := honestNode_iff_get!.1 hnode
  have hp1' : at_ < st.nodes.length := ha1 ▸ hs1
  have hp2' : st.nodes[at_]!.isSome = true := (ha2 at_ hp1').symm.trans hs2
  rw [← hnd, ha3 at_ ⟨hp1', hp2'⟩] at hheld hexp
  have hk : (src, cnt) ∈ st.nodes[at_]!.get!.first.second.second.held :=
    (Dafny.Map.mem_keys _ _).mp hheld
  have hs : src < issuers st :=
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 at_ ⟨hp1', hp2'⟩ _ hk).1
  obtain ⟨-, -, -, -, hpe⟩ := h6
  obtain ⟨-, -, hn⟩ := nodes_grow wf pcall0 cparams crypto codec st tr qy h1 h2
  have hge := (hn at_ ⟨hp1', hp2'⟩).2.2.2 src hs
  intro node0 hn0 _
  obtain ⟨-, -, hnd0⟩ := honestNode_iff_get!.1 hn0
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st ⟨.global g, abs⟩
      qy at_ h1 h2 ⟨hp1', hp2'⟩ (fun h => h)]) hpe
  cases l with
  | interrupt =>
    exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx .interrupt, abs⟩ qy at_ h1 h2 ⟨hp1', hp2'⟩ (fun h => h)]) hpe
  | timeout t =>
    exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx (.timeout t), abs⟩ qy at_ h1 h2 ⟨hp1', hp2'⟩ (fun h => h)]) hpe
  | message c sr mg ps =>
  by_cases hd : dest = at_
  swap
  · exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx (.message c sr mg ps), abs⟩ qy at_ h1 h2 ⟨hp1', hp2'⟩
      (fun h => hd h)]) hpe
  subst hd
  obtain ⟨q, hq0, hqv'⟩ :=
    bad_query_at wf pcall0 cparams crypto codec st _ qy dest ctx _ h2 rfl
      ⟨hp1', hp2'⟩
  subst hq0
  have hN := node_step_refines wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx (.message c sr mg ps), abs⟩ (some q) ⟨hp1', hp2'⟩
      rfl hqv' h1 trivial
  obtain ⟨-, -, -, -, hinst⟩ := hN
  refine ⟨rfl, ?_⟩
  rw [← hnd0]
  simp only [LedgerLogService.nextNodeLocal]
  dsimp only at hinst ⊢
  rw [show ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf)
      (interpretNode wf) st = aState wf codec st from rfl]
  rw [hinst, ← hexp]
  exact lt_of_le_of_ne hge (Ne.symm hpe)

theorem task_phase_a {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : AbstractReplicatedLogService.Counter)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st tr.base qy)
    (h5 : LedgerLogService.DeliverEnabled (aState wf codec st) src cnt
        at_)
    (h6 : SrcMoves wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
        crypto codec st tr qy src at_) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureDeliver wf st src at_)
        (fun _ => LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec)
          crypto src cnt at_)
        (fun _ _ => True) () st tr qy := by
  apply task_at_intro_bs
  intro _ cparams vx st' m m'
  left
  exact deliver_moves_fair wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h5 h6

theorem task_phase_e {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : AbstractReplicatedLogService.Counter)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : ClocksFresh st)
    (h5 : Runs wf st src at_)
    (h6 : LedgerLogService.DeliverEnabled (aState wf codec st) src cnt
        at_)
    (hcs : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
          crypto codec st tr qy }) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureDeliver wf st src at_)
        (fun _ => LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec)
          crypto src cnt at_)
        (fun _ _ => True) () st tr qy := by
  apply task_at_intro_bs
  intro _ cparams vx st' m m'
  obtain ⟨ha1, ha2, ha3⟩ := a_nodes wf codec st
  obtain ⟨⟨node, hnode⟩, hall, -⟩ := id h6
  obtain ⟨hle, hheld⟩ := hall at_ node hnode
  obtain ⟨hs1, hs2, hnd⟩ := honestNode_iff_get!.1 hnode
  have hs1' : at_ < st.nodes.length := ha1 ▸ hs1
  have hs2' : st.nodes[at_]!.isSome = true := (ha2 at_ hs1').symm.trans hs2
  rw [← hnd, ha3 at_ ⟨hs1', hs2'⟩] at hle hheld
  have hk : (src, cnt) ∈ st.nodes[at_]!.get!.first.second.second.held :=
    (Dafny.Map.mem_keys _ _).mp hheld
  have hsrc : src < issuers st :=
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 at_ ⟨hs1', hs2'⟩ _ hk).1
  by_cases hm : (match tr.base with
      | .local_ dest _ (.message _ _ _ _) => dest = at_
      | _ => False)
  ·
    left
    exact deliver_moves_fair wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h6
      (runs_executes wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
        h2 h3 h4 h5 hsrc (le_of_eq hle) hm)
  ·
    right
    have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
    obtain ⟨hst', hcf', hlen', hsome', hled⟩ :=
      measure_kept wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
        h4 ⟨hs1', hs2'⟩ hm
    replace hst' : st'.stable = true := hst'
    replace hcf' : ClocksFresh st' := hcf'
    replace hlen' : st'.nodes.length = st.nodes.length := hlen'
    replace hsome' : st'.nodes[at_]!.isSome = true := hsome'
    replace hled : st'.nodes[at_]!.get!.first.second.first.ledger =
        st.nodes[at_]!.get!.first.second.first.ledger := hled
    have hNO : NodesOk wf st := h1.2.2.2.1
    obtain ⟨hfr, hEB⟩ := runs_ready wf st src at_ hNO hsrc h5
    have hNS := nStar_spec wf st src at_ hfr
    obtain ⟨-, -, -, hsomeA, -⟩ := step_frame_aux wf pcall0 cparams crypto codec st tr qy
    have hIS := invar_step wf pcall0 cparams crypto codec st tr qy h1 h2 hcs
    have hXL := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h2
    have hslot : ∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
        ∀ m, HasSlot st.nodes[h]!.get!.first.second.first.ledger m →
          HasSlot st'.nodes[h]!.get!.first.second.first.ledger m :=
      fun h hh => (hXL.2.2 h hh).2.1
    have hRK := ready_kept_pure wf st st' src at_ (nStar wf st src at_) hNO ⟨hs1', hs2'⟩
      ⟨hlen', hsomeA⟩ hslot hIS.2 (by rw [hled]) hNS.1
      (issuers_step wf pcall0 cparams crypto codec st tr qy)
    have hfr' : FetchReady wf st' src at_ := ⟨by rw [hlen']; exact hs1', hsome', _, hRK⟩
    have hnle : nStar wf st' src at_ ≤ nStar wf st src at_ := by
      by_contra hc
      exact (nStar_spec wf st' src at_ hfr').2 _ (Nat.lt_of_not_le hc) hRK
    have hm1 : m = ((.catchingUp,
        nStar wf st src at_ + 1 - st.nodes[at_]!.get!.first.second.first.ledger.exec),
        .extraF (.slotF at_ st.nodes[at_]!.get!.first.second.first.ledger.exec)) := by
      simp only [m, measureDeliver]
      rw [live_if_neg (not_not.mpr h3), live_if_neg (not_not.mpr h4),
        live_if_pos (Or.inl h5)]
    have hm2 : m' = ((.catchingUp,
        nStar wf st' src at_ + 1 - st.nodes[at_]!.get!.first.second.first.ledger.exec),
        .extraF (.slotF at_ st.nodes[at_]!.get!.first.second.first.ledger.exec)) := by
      simp only [m', measureDeliver]
      rw [live_if_neg (not_not.mpr hst'), live_if_neg (not_not.mpr hcf'),
        live_if_pos (Or.inr hfr'), hled]
    rw [hm1, hm2]
    rcases Nat.lt_or_eq_of_le hnle with hlt | heq
    · left
      exact uLess_pair _ _ _ (by unfold SeqNum at *; omega)
    · right
      refine ⟨fun hF => ?_, by rw [heq], rfl⟩
      have hgt : st.nodes[at_]!.get!.first.second.first.ledger.exec <
          st'.nodes[at_]!.get!.first.second.first.ledger.exec :=
        hF ⟨hs1', hs2', held_pos_bs st at_ _ hk, h3, rfl, hNS.1.1 _ hEB⟩
      rw [hled] at hgt
      exact lt_irrefl _ hgt

end ReplicatedLogServiceRestriction
