import Lib4H.HotStuffLogService.Init
import Framework.Linkaux.ProofBuilderAux2
import Framework.HonestNodeProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

open HotStuffLogServiceImplementation (higher below certOf blockOn)

theorem higher_some {a b : Option (ValueCertificate × ViewValue)}
    {x : ValueCertificate × ViewValue} (h : higher a b = some x) :
    a = some x ∨ b = some x := by
  rcases a with _ | ⟨y, yv⟩ <;> rcases b with _ | ⟨z, zv⟩ <;>
    simp only [higher] at h
  · cases h
  · exact Or.inr h
  · exact Or.inl h
  · split at h
    · exact Or.inr h
    · exact Or.inl h

theorem below_some {w : View} {a : Option (ValueCertificate × ViewValue)}
    {x : ValueCertificate × ViewValue} (h : below w a = some x) :
    a = some x ∧ x.1.view < w := by
  rcases a with _ | ⟨y, yv⟩
  · cases h
  · simp only [below, Option.filter] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨rfl, by simpa using hc⟩
    · cases h

theorem highest_ok (P : ValueCertificate → ViewValue → Prop) (w : View)
    (a1 a2 a3 a4 a5 : Option (ValueCertificate × ViewValue))
    (h1 : ∀ c v, a1 = some (c, v) → P c v)
    (h2 : ∀ c v, a2 = some (c, v) → P c v)
    (h3 : ∀ c v, a3 = some (c, v) → P c v)
    (h4 : ∀ c v, a4 = some (c, v) → P c v)
    (h5 : ∀ c v, a5 = some (c, v) → P c v)
    (c : ValueCertificate) (v : ViewValue)
    (h : higher (higher (higher (higher (below w a1) (below w a2))
      (below w a3)) (below w a4)) (below w a5) = some (c, v)) :
    c.view < w ∧ P c v := by
  have hb : ∀ a : Option (ValueCertificate × ViewValue),
      (∀ c v, a = some (c, v) → P c v) →
      below w a = some (c, v) → c.view < w ∧ P c v := by
    intro a ha hx
    obtain ⟨e, hv⟩ := below_some hx
    exact ⟨hv, ha c v e⟩
  rcases higher_some h with h | h
  · rcases higher_some h with h | h
    · rcases higher_some h with h | h
      · rcases higher_some h with h | h
        · exact hb a1 h1 h
        · exact hb a2 h2 h
      · exact hb a3 h3 h
    · exact hb a4 h4 h
  · exact hb a5 h5 h

theorem certOf_some {c : Option (View × ValueCertificate × ViewValue)}
    {x : ValueCertificate} {v : ViewValue} (h : certOf c = some (x, v)) :
    ∃ w, c = some (w, x, v) := by
  rcases c with _ | ⟨w, y, yv⟩
  · cases h
  · simp only [certOf, Option.map_some, Option.some.injEq, Prod.mk.injEq]
      at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w, rfl⟩

theorem blockOn_ok {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (priv : P1) (w : View) (highQC : Option (ValueCertificate × ViewValue))
    (proof : ViewProof) (b : HotStuffBlock.Block)
    (hb : blockOn highQC proof = some b)
    (hq : ∀ c v, highQC = some (c, v) →
      c.view < w ∧ pcall.checkAny priv c = some v) :
    AbstractChain.extendsHighQC w b (highQC.map Prod.fst) = true ∧
    AbstractChain.parentOkAt pcall priv b (highQC.map Prod.fst) = true ∧
    b.request = some proof := by
  rcases highQC with _ | ⟨c, v⟩
  · simp only [blockOn, Option.some.injEq] at hb
    subst hb
    simp [AbstractChain.extendsHighQC, AbstractChain.parentOkAt]
  · obtain ⟨hlt, hck⟩ := hq c v rfl
    simp only [blockOn, Option.map_eq_some_iff] at hb
    obtain ⟨parent, hp, rfl⟩ := hb
    simp [AbstractChain.extendsHighQC, AbstractChain.parentOkAt, hlt, hck,
      AbstractChain.blockOf, hp]

theorem firstProposable_held (n : AbstractRClients.Node) (view : View)
    (e : RClientsAPI.ExpectedQ) (i : Nat) (a : ProtocolDefinitions.Value)
    (p : ViewProof) (k : RClientsAPI.Key)
    (h : AbstractRClients.firstProposable n view e i = some (a, p, k)) :
    ∃ hk : k ∈ n.held, n.held.get k hk = (a, p) := by
  unfold AbstractRClients.firstProposable at h
  split at h
  · cases h
  · dsimp only at h
    split at h <;> split at h
    all_goals first
      | exact firstProposable_held n view e (i + 1) a p k h
      | rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨ha, hp, hk⟩ := h
        subst hk
        simp only [Bool.and_eq_true] at hc
        have hm : n.arrivals[i] ∈ n.held :=
          (Dafny.Map.mem_iff_contains _ _).2 hc.1.1.1
        refine ⟨hm, ?_⟩
        have := Dafny.Map.get_eq_get? _ _ hm
        simp only [Dafny.Map.get!, this, Option.get!_some] at ha hp
        rw [← ha, ← hp]
termination_by n.arrivals.length - i
decreasing_by all_goals (simp_wf; omega)

theorem unpackRequest_pack (p : ViewProof) (v : ProtocolDefinitions.Value) :
    RClientsImplementation.unpackRequest
      (RClientsImplementation.packRequest p v) = some (p, v) := by
  simp only [RClientsImplementation.unpackRequest,
    RClientsImplementation.packRequest, RuntimeLibrary.unpackPair,
    RuntimeLibrary.packPair, ByteArray.append_assoc,
    StreamCodec.decodeNat_encodeNat_append, ByteArray.size_append]
  simp

theorem held_get! {n : AbstractRClients.Node} {k : RClientsAPI.Key}
    (hk : k ∈ n.held) : n.held.get! k = n.held.get k hk := by
  have := Dafny.Map.get_eq_get? _ _ hk
  simp only [Dafny.Map.get!, this, Option.get!_some]

theorem entered_ok (P : View → ViewProof → Prop)
    (cm : Option (View × ValueCertificate × ViewValue))
    (vc : Option (View × ViewProof × Option (ValueCertificate × ViewValue)))
    (en : Option (View × ViewProof)) (above : View × ViewProof → Bool)
    (h1 : ∀ w c v, cm = some (w, c, v) → P (w + 1) (HotStuffBlock.entryCommit c))
    (h2 : ∀ w p pl, vc = some (w, p, pl) →
      P (w + 1) (HotStuffBlock.entryViewChange p))
    (h3 : ∀ w p, en = some (w, p) → P w p) (v : View) (p : ViewProof)
    (h : (((cm.map fun (v, c, _) => (v + 1, HotStuffBlock.entryCommit c))
        |>.filter above) <|>
      ((vc.map fun (v, p, _) => (v + 1, HotStuffBlock.entryViewChange p))
        |>.filter above) <|> en.filter above) = some (v, p)) :
    P v p := by
  have hf : ∀ {o : Option (View × ViewProof)} {x}, o.filter above = some x →
      o = some x := by
    intro o x hx
    rcases o with _ | y
    · cases hx
    · simp only [Option.filter] at hx
      split at hx
      · exact hx
      · cases hx
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · have e := hf h
    rcases cm with _ | ⟨w, c, cv⟩
    · cases e
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h1 _ _ _ rfl
  · have e := hf h
    rcases vc with _ | ⟨w, q, pl⟩
    · cases e
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h2 _ _ _ rfl
  · exact h3 _ _ (hf h)

theorem enteredPayload_some (chq : ChainAPI.Query)
    (fc fv fe : Option (View × ViewProof))
    (nowVC : Option (View × ViewProof × Option (ValueCertificate × ViewValue)))
    (c : ValueCertificate) (v : ViewValue)
    (h : HotStuffLogServiceImplementation.enteredPayload chq fc fv fe nowVC =
      some (c, v)) :
    (∃ w p, nowVC = some (w, p, some (c, v))) ∨
    (∃ w vc, chq.highQCOf w vc () = some (some (c, v))) ∨
    chq.checkCertificate c () = some v := by
  unfold HotStuffLogServiceImplementation.enteredPayload at h
  split at h
  · cases h
  · rcases nowVC with _ | ⟨w, p, pl⟩
    · cases h
    · simp only [Option.bind_some] at h
      subst h
      exact Or.inl ⟨w, p, rfl⟩
  · split at h
    · split at h
      · cases h
      · rename_i w _ _ vc _ _
        right; left
        refine ⟨w - 1, vc, ?_⟩
        cases hq : chq.highQCOf (w - 1) vc () with
        | none => rw [hq] at h; cases h
        | some o =>
          rw [hq] at h
          simp only [Option.bind_some, id] at h
          rw [h]
    · right; right
      rw [Option.map_eq_some_iff] at h
      obtain ⟨val, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact h1
    · cases h
  · cases h

theorem proposal_some_height (pentry : Option ViewProof) (cond : Bool)
    (held : Option (ProtocolDefinitions.Value × ViewProof × RClientsAPI.Key))
    (highQC : Option (ValueCertificate × ViewValue)) (pview : View)
    (v : View) (b : HotStuffBlock.Block) (qc : Option ValueCertificate)
    (e : ViewProof) (k : RClientsAPI.Key) {fr : ProtocolDefinitions.SeqNum}
    (h : (match pentry with
      | none => none
      | some entry =>
        if cond then
          match held with
          | some (val, proof, key) =>
            (blockOn highQC (RClientsImplementation.packRequest proof val)).bind
              fun b =>
              if b.height ≥ fr then
                some (pview, b, highQC.map Prod.fst, entry, key)
              else none
          | none => none
        else none) = some (v, b, qc, e, k)) :
    pentry = some e ∧ v = pview ∧ qc = highQC.map Prod.fst ∧
    ∃ val proof, held = some (val, proof, k) ∧
      blockOn highQC (RClientsImplementation.packRequest proof val) = some b ∧
      fr ≤ b.height := by
  rcases pentry with _ | entry
  · cases h
  · simp only at h
    split at h
    · rcases held with _ | ⟨val, proof, key⟩
      · cases h
      · simp only at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨b', hb', h⟩ := h
        split at h
        · rename_i hge
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl, val, proof, rfl, hb', hge⟩
        · cases h
    · cases h

theorem proposal_some (pentry : Option ViewProof) (cond : Bool)
    (held : Option (ProtocolDefinitions.Value × ViewProof × RClientsAPI.Key))
    (highQC : Option (ValueCertificate × ViewValue)) (pview : View)
    (v : View) (b : HotStuffBlock.Block) (qc : Option ValueCertificate)
    (e : ViewProof) (k : RClientsAPI.Key) {fr : ProtocolDefinitions.SeqNum}
    (h : (match pentry with
      | none => none
      | some entry =>
        if cond then
          match held with
          | some (val, proof, key) =>
            (blockOn highQC (RClientsImplementation.packRequest proof val)).bind
              fun b =>
              if b.height ≥ fr then
                some (pview, b, highQC.map Prod.fst, entry, key)
              else none
          | none => none
        else none) = some (v, b, qc, e, k)) :
    pentry = some e ∧ v = pview ∧ qc = highQC.map Prod.fst ∧
    ∃ val proof, held = some (val, proof, k) ∧
      blockOn highQC (RClientsImplementation.packRequest proof val) = some b :=
  let ⟨h1, h2, h3, val, proof, h4, h5, _⟩ := proposal_some_height pentry cond held highQC
    pview v b qc e k h
  ⟨h1, h2, h3, val, proof, h4, h5⟩

section Clauses

variable {M CS P1 P2 : Type} (wf : Runtime.Message → Bool)
  (codec : Codec.Bytes (Message M CS CL))
  (pcall0 : PrePrivateCall M CS CL P1 P2) (st : State P1 P2)
  (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) (N : Node)

theorem s1_lockCovers
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second N.first.second)
    (hlc : LockCoversInv N) :
    AbstractChain.LockCovers N.first.first
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads := by
  intro w qc hl
  obtain ⟨l, hl', hw⟩ := hlc w qc hl
  refine ⟨l.1, ?_, hw⟩
  show q.first.second.lockedQC () = some l.1
  rw [hcs.2.2.2.1, hl']
  rfl

theorem s2_acceptCovered
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second N.first.second)
    (hac : AcceptCoveredInv N) :
    AbstractChain.AcceptCovered N.first.first
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads := by
  intro w hw
  show w ≤ q.first.second.curView ()
  rw [hcs.1]
  exact hac w hw

theorem s3_requestsChecked {h' : NodeID} (N' : Node)
    (hN' : HonestNode st.nodes h' N')
    (hrv : RequestsVerify wf st.extra.first.first N')
    (hvch : ∀ p v, (p, v) ∈ vouchedOf st → chk p () = some v) :
    AbstractChain.RequestsChecked (chainSt st).extra N'.first.first
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads
      := by
  intro w b rq hb hr
  obtain ⟨p, v, hun, hwf, -, -⟩ := hrv w b rq hb hr
  have hmem : (p, v) ∈ vouchedOf st := by
    rcases hb with hb | hb
    · exact Or.inr (Or.inl ⟨h', N', w, b, rq, hN', hb, hr, hun⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, b, rq, hb, hr, hun⟩))
  show (HotStuffLogServiceImplementation.wrapCheck wf chk rq ()).isSome = true
  simp [HotStuffLogServiceImplementation.wrapCheck, hun, hvch p v hmem, hwf]

theorem s4_prepareQCChecks
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second N.first.second)
    (hinv : AbstractChainState.Inv (CertP (chainPC pcall0 codec)
      st.extra.first.first) (CertPL st.extra.first.first)
      (CertPC st.extra.first.first) N.first.second) :
    AbstractChain.PrepareQCChecks (chainPC pcall0 codec) st.extra.first.first.priv
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads := by
  intro qc hq
  change q.first.second.prepareQC () = some qc at hq
  rw [hcs.2.2.1] at hq
  exact (hinv.2.prepareQC qc hq).1

theorem readings_pentry :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry =
      match (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).entered
      with
      | some (_, p) => some p
      | none => q.first.second.entryProof
          (HotStuffLogServiceImplementation.readings wf codec evt q
            chk).pview :=
  rfl

theorem readings_pview :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview =
      match (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).entered
      with
      | some (v, _) => v
      | none => q.first.second.curView () :=
  rfl

theorem s5_interruptOk {d : NodeID}
    (hhon : HonestNode (chainSt st).nodes d N.first.first)
    (hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt
      q.first.first)
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second N.first.second)
    (hN : HonestNode st.nodes d N)
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second N.second)
    (hinv : AbstractChainState.Inv (CertP (chainPC pcall0 codec)
      st.extra.first.first) (CertPL st.extra.first.first)
      (CertPC st.extra.first.first) N.first.second)
    (hev : EntryVerifies (chainPC pcall0 codec) st.extra.first.first N)
    (hho : HeldOk wf N)
    (hvch : ∀ p v, (p, v) ∈ vouchedOf st → chk p () = some v)
    (hE0 : N.first.second.curView = 0 →
      N.first.second.entry = HotStuffBlock.entryGenesis) :
    AbstractChain.InterruptOk (chainPC pcall0 codec) st.extra.first.first.priv
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads
      (HotStuffLogServiceImplementation.chainInterrupt
        (HotStuffLogServiceImplementation.readings wf codec evt q chk)) := by
  obtain ⟨hnode, hchk, -, ⟨hhq, -⟩, hcas, hces⟩ := hch
  obtain ⟨hcm, hpp, hpc, hen, hvc, -⟩ := hnode N.first.first hhon
  let chpc := chainPC pcall0 codec
  let priv := st.extra.first.first.priv
  let r := HotStuffLogServiceImplementation.readings wf codec evt q chk
  let R := r.chainReads
  have hentered : ∀ v p, r.entered = some (v, p) →
      chpc.checkEntry priv v p = true := by
    intro v p h
    refine entered_ok (fun v p => chpc.checkEntry priv v p = true)
      (q.first.first.nowCommit R) (q.first.first.nowViewChangeCertificate R)
      (q.first.first.nowEnterView R)
      (fun e => decide (e.1 > q.first.second.curView ())) ?_ ?_ ?_ v p h
    · intro w c val hw
      obtain ⟨-, hcv, hck, -⟩ := (hcm R).2 w c val hw
      have := hces.2.2.1 c (by
        have hck' : chpc.checkCommit priv c = some val := hck
        show (chpc.checkCommit priv c).isSome = true
        rw [hck']; rfl)
      rw [hcv] at this
      exact this
    · intro w p pl hw
      exact ((hvc R).2 w p pl hw).2.1
    · intro w p hw
      exact ((hen R).2 w p hw).2.1
  have hpe : ∀ e, r.pentry = some e → chpc.checkEntry priv r.pview e = true := by
    intro e he
    rw [readings_pentry] at he
    rw [readings_pview]
    cases hE : r.entered with
    | some x =>
      obtain ⟨v, p⟩ := x
      rw [hE] at he
      simp only [Option.some.injEq] at he
      subst he
      exact hentered v p hE
    | none =>
      rw [hE] at he
      rw [readings_pview, hE] at he
      simp only at he ⊢
      rw [hcs.2.1, hcs.1] at he
      simp only [AbstractChainState.entryProof, ↓reduceIte,
        Option.some.injEq] at he
      subst he
      rw [hcs.1]
      by_cases h0 : N.first.second.curView = 0
      · rw [hE0 h0, h0]
        exact hces.2.1
      · exact hev _ _ h0 (by simp [AbstractChainState.entryProof])
  have hhigh : ∀ c v, r.highQC = some (c, v) →
      c.view < r.pview ∧ chpc.checkAny priv c = some v := by
    intro c v h
    refine highest_ok (fun c v => chpc.checkAny priv c = some v) r.pview
      (q.first.second.prepareQC ()) (certOf r.prepared)
      (certOf r.precommitted) (certOf r.committed) r.enteredQC ?_ ?_ ?_ ?_ ?_
      c v h
    · intro c v hq
      rw [hcs.2.2.1] at hq
      exact (hinv.2.prepareQC _ hq).1
    · intro c v hq
      obtain ⟨w, hw⟩ := certOf_some hq
      exact hcas.2.1 c v ((hpp R).2 w c v hw).2.2.1
    · intro c v hq
      obtain ⟨w, hw⟩ := certOf_some hq
      exact (hcas.2.2.1 c v ((hpc R).2 w c v hw).2.2.1).1
    · intro c v hq
      obtain ⟨w, hw⟩ := certOf_some hq
      exact (hcas.2.2.2 c v ((hcm R).2 w c v hw).2.2.1).1
    · intro c v hq
      rcases enteredPayload_some q.first.first _ _ _ _ c v hq with
        ⟨w, p, hw⟩ | ⟨w, vc, hw⟩ | hw
      · have h1 := ((hvc R).2 w p _ hw).2.2
        have h2 := (hhq w p).1
        rw [← h2] at h1
        exact (hhq w p).2 (by rw [h1]; rfl) |>.2.2 c v h1
      · exact (hhq w vc).2 (by rw [hw]; rfl) |>.2.2 c v hw
      · rw [hchk c] at hw
        exact hw
  unfold HotStuffLogServiceImplementation.chainInterrupt
  cases hp : r.proposal with
  | some x =>
    obtain ⟨v, b, qc, e, k⟩ := x
    obtain ⟨hpe', rfl, rfl, val, proof, hheld, hb⟩ :=
      proposal_some r.pentry _ (q.second.heldRequest r.pview r.expected)
        r.highQC r.pview v b qc e k hp
    obtain ⟨hext, hpar, hreq⟩ := blockOn_ok chpc priv r.pview r.highQC
      (RClientsImplementation.packRequest proof val) b hb hhigh
    refine ⟨hpe e hpe', hext, hpar, _, hreq, ?_⟩
    rw [hcl.1] at hheld
    obtain ⟨hk, hget⟩ := firstProposable_held _ _ _ _ _ _ _ hheld
    have hg! : N.second.held.get! k = (val, proof) := by
      rw [held_get! hk, hget]
    have hmem : (proof, val) ∈ vouchedOf st :=
      Or.inl ⟨d, N, hN, k, hk, by rw [hg!]⟩
    have hwf := (hho k hk).2.2.2
    rw [hg!] at hwf
    show (HotStuffLogServiceImplementation.wrapCheck wf chk
      (RClientsImplementation.packRequest proof val) ()).isSome = true
    simp [HotStuffLogServiceImplementation.wrapCheck, unpackRequest_pack,
      hvch proof val hmem, hwf]
  | none =>
    simp only
    cases hq : r.pentry with
    | none => trivial
    | some e =>
      exact hpe e hq

theorem s6_proposeCovered {d : NodeID} (evt' : Event)
    (hhon : HonestNode (chainSt st).nodes d N.first.first)
    (hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt
      q.first.first)
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second N.first.second)
    (hlink : ∀ w, AbstractChain.msgViewOf (chainPC pcall0 codec) evt = some w →
      evt' = evt) :
    AbstractChain.ProposeCovered (chainPC pcall0 codec) st.extra.first.first
      N.first.first d evt'
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads
      (HotStuffLogServiceImplementation.chainInterrupt
        (HotStuffLogServiceImplementation.readings wf codec evt q chk)) := by
  obtain ⟨hnode, -⟩ := hch
  obtain ⟨hcm, -, -, hen, hvc, -⟩ := hnode N.first.first hhon
  let chpc := chainPC pcall0 codec
  let r := HotStuffLogServiceImplementation.readings wf codec evt q chk
  let R := r.chainReads
  have hpv : ∀ w b qc e, HotStuffLogServiceImplementation.chainInterrupt r =
      .propose w b qc e → w = r.pview := by
    intro w b qc e hi
    unfold HotStuffLogServiceImplementation.chainInterrupt at hi
    split at hi
    · rename_i v b' qc' e' k hp
      cases hi
      exact (proposal_some r.pentry _ (q.second.heldRequest r.pview r.expected)
        r.highQC r.pview _ _ _ _ _ hp).2.1
    · split at hi
      · cases hi
      · cases hi
  cases hi : HotStuffLogServiceImplementation.chainInterrupt r with
  | noop => trivial
  | wake w e => trivial
  | propose w b qc e =>
    have hw := hpv w b qc e hi
    show w ≤ R.curView () ∨ AbstractChain.EntersOnStep chpc st.extra.first.first
      R N.first.first d evt' w
    rw [hw, readings_pview]
    cases hE : r.entered with
    | none => exact Or.inl (Nat.le_refl _)
    | some x =>
      obtain ⟨v, p⟩ := x
      right
      refine entered_ok (fun v _ => AbstractChain.EntersOnStep chpc
          st.extra.first.first R N.first.first d evt' v)
        (q.first.first.nowCommit R) (q.first.first.nowViewChangeCertificate R)
        (q.first.first.nowEnterView R)
        (fun e => decide (e.1 > q.first.second.curView ())) ?_ ?_ ?_ v p hE
      · intro w c val hx
        have hmv := ((hcm R).2 w c val hx).1
        rw [hlink w hmv]
        obtain ⟨w', hw', hstep⟩ := (hcm R).1.1 (by rw [hx]; rfl)
        rw [hmv] at hw'
        cases hw'
        exact Or.inr ⟨w, rfl, hmv, Or.inl hstep⟩
      · intro w p pl hx
        have hmv := ((hvc R).2 w p pl hx).1
        rw [hlink w hmv]
        obtain ⟨w', hw', hstep⟩ := (hvc R).1.1 (by rw [hx]; rfl)
        rw [hmv] at hw'
        cases hw'
        exact Or.inr ⟨w, rfl, hmv, Or.inr hstep⟩
      · intro w p hx
        have hmv := ((hen R).2 w p hx).1
        rw [hlink w hmv]
        exact Or.inl hmv

end Clauses

theorem honest_of_nodes1 {N1 N2 : Type}
    {nodes : List (Option (JoinProgram2Sum.X2 N1 N2))} {d : NodeID}
    {m : N1} (h : HonestNode (AbstractProtocol2Sum.nodes1 nodes) d m) :
    ∃ n, HonestNode nodes d n ∧ n.first = m := by
  unfold HonestNode at h ⊢
  rw [ProofBuilderAux2.nodes1_get] at h
  rcases hn : nodes[d]? with _ | o
  · rw [hn] at h; cases h
  · rw [hn] at h
    rcases o with _ | n
    · cases h
    · simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨n, rfl, h⟩

theorem honest_semiInterpret_of {Message E1 N1 N2 : Type}
    {refn : Codec.Bytes Message → ProofBuilder.AbstractState E1 N1 → NodeID →
      N1 → N2}
    {codec : Codec.Bytes Message} {st : ProofBuilder.AbstractState E1 N1}
    {id : NodeID} {n : N1} (h : HonestNode st.nodes id n) :
    HonestNode (ProofBuilder.semiInterpretNodes refn codec st) id
      (refn codec st id n) := by
  have hl : id < st.nodes.length := HonestNode.lt h
  have hn : st.nodes[id] = some n := by
    unfold HonestNode at h
    rw [List.getElem?_eq_getElem hl] at h
    exact Option.some.inj h
  unfold HonestNode
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.gen,
    List.getElem?_ofFn]
  rw [dif_pos hl]
  simp [hn]

theorem ifHonest_elim {T : Type} {nodes : List (Option T)} {d : NodeID}
    {n : T} {f : T → Prop} (h : ifHonest nodes d f True)
    (hn : HonestNode nodes d n) : f n := by
  unfold ifHonest at h
  rw [hn] at h
  exact h

theorem wrap_local {Nonce C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N) (d : NodeID) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    AbstractProtocol2Sum.wrapTransition ctx0 st (.local_ d ctx l) =
      .local_ d (if d < st.nodes.length ∧ st.nodes[d]!.isSome = true then ctx
        else ctx0) l := by
  unfold AbstractProtocol2Sum.wrapTransition
  simp only
  split_ifs <;> rfl

def lstep1 {Nonce M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    EnumeratedNetwork.LocalTransition Nonce :=
  match l with
  | .interrupt => .interrupt
  | .timeout time => .timeout time
  | .message created src msg presigs =>
    match codec.dec msg with
    | some (.first _) => .message created src msg presigs
    | _ => .interrupt

theorem lockstep1_eq {Nonce M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : NodeID)
    (ctx : JoinProgram2Sum.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    AbstractProtocol2Sum.lockstep1 codec (.local_ d ctx l) =
      .local_ d ctx.first (lstep1 codec l) := by
  unfold AbstractProtocol2Sum.lockstep1 lstep1
  cases l with
  | interrupt => rfl
  | timeout t => rfl
  | message created src msg presigs =>
    simp only
    split <;> rename_i h <;> simp only [h]

def MsgViewDecodes {P1 M : Type} (pcall : AbstractChain.PrivateCall P1)
    (ccodec : Codec.Bytes M) : Prop :=
  ∀ msg w, pcall.msgView msg = some w → ∃ m, ccodec.dec msg = some m

theorem decode_first {M CS : Type} (codec : Codec.Bytes (Message M CS CL)) {msg : Runtime.Message} {m}
    (hm : (chainCodec codec).dec msg = some m) :
    (AbstractProtocol2Sum.codec1 codec).dec msg = some (.first m) ∧
      ∃ m', codec.dec msg = some (.first m') := by
  have h1 : (AbstractProtocol2Sum.codec1 codec).dec msg = some (.first m) := by
    change SumCodec2.decode1 (SumCodec2.decode1 codec.dec) msg = some m at hm
    show SumCodec2.decode1 codec.dec msg = _
    unfold SumCodec2.decode1 at hm ⊢
    simp only at hm ⊢
    split at hm
    · rename_i v hv
      cases hm
      rw [hv]
    · cases hm
  refine ⟨h1, ?_⟩
  have := h1
  change SumCodec2.decode1 codec.dec msg = _ at this
  unfold SumCodec2.decode1 at this
  simp only at this
  split at this
  · exact ⟨_, ‹_›⟩
  · cases this

theorem inner_event {M CS P1 P2 Nonce C C' : Type}
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (hMV : MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec))
    (d : NodeID) (c : C) (X : C') (l : EnumeratedNetwork.LocalTransition Nonce)
    (w : View)
    (hw : AbstractChain.msgViewOf (chainPC pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) = some w) :
    EnumeratedNetwork.transitionEvent crypto
        (.local_ d X (lstep1 (AbstractProtocol2Sum.codec1 codec)
          (lstep1 codec l))) =
      EnumeratedNetwork.transitionEvent crypto (.local_ d c l) := by
  cases l with
  | interrupt => simp [EnumeratedNetwork.transitionEvent,
      AbstractChain.msgViewOf] at hw
  | timeout t => simp [EnumeratedNetwork.transitionEvent,
      AbstractChain.msgViewOf] at hw
  | message cr src msg ps =>
    have hmv : (chainPC pcall0 codec).msgView msg = some w := hw
    obtain ⟨m, hm⟩ := hMV msg w hmv
    have h1 : (AbstractProtocol2Sum.codec1 codec).dec msg = some (.first m) := by
      change SumCodec2.decode1 (SumCodec2.decode1 codec.dec) msg = some m at hm
      show SumCodec2.decode1 codec.dec msg = _
      unfold SumCodec2.decode1 at hm ⊢
      simp only at hm ⊢
      split at hm
      · rename_i v hv
        cases hm
        rw [hv]
      · cases hm
    have h0 : ∃ m', codec.dec msg = some (.first m') := by
      have := h1
      change SumCodec2.decode1 codec.dec msg = _ at this
      unfold SumCodec2.decode1 at this
      simp only at this
      split at this
      · exact ⟨_, ‹_›⟩
      · cases this
    obtain ⟨m', h0⟩ := h0
    have e0 : lstep1 codec (.message cr src msg ps) =
        (.message cr src msg ps : EnumeratedNetwork.LocalTransition Nonce) := by
      unfold lstep1; simp only; rw [h0]
    have e1 : lstep1 (AbstractProtocol2Sum.codec1 codec)
        (.message cr src msg ps) =
        (.message cr src msg ps : EnumeratedNetwork.LocalTransition Nonce) := by
      unfold lstep1; simp only; rw [h1]
    rw [e0, e1]
    rfl

def CtxPrepareCovers {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (I : Cryptosystem Nonce → Codec.Bytes (Message M CS CL) → State P1 P2 → Prop) :
    Prop :=
  ∀ st : State P1 P2, I crypto codec st → ∀ (d : NodeID) (N : Node) (evt : Event)
    (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ),
    HonestNode st.nodes d N →
    AbstractChainState.QueryValidHelper evt q.first.second N.first.second →
    AbstractChain.PrepareCovers N.first.first
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads

def CtxEntryReached {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (I : Cryptosystem Nonce → Codec.Bytes (Message M CS CL) → State P1 P2 → Prop) :
    Prop :=
  ∀ st : State P1 P2, I crypto codec st → ∀ (d : NodeID) (N : Node) (evt : Event)
    (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ),
    HonestNode st.nodes d N →
    AbstractChainState.QueryValidHelper evt q.first.second N.first.second →
    AbstractChain.EntryReached N.first.first
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads

theorem contextDischarge_gen {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (I : Cryptosystem Nonce → Codec.Bytes (Message M CS CL) →
      State P1 P2 → Prop)
    (hI : ∀ st : State P1 P2, I crypto codec st →
      Invar wf pcall0 crypto codec st ∧
      ∀ id node, HonestNode st.nodes id node →
        node.first.second.curView = 0 →
        node.first.second.entry = HotStuffBlock.entryGenesis)
    (hMV' : ∀ st : State P1 P2, I crypto codec st →
      MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec))
    (hPCv : CtxPrepareCovers wf crypto codec I)
    (hER : CtxEntryReached wf crypto codec I) :
    let ee := refinement wf pcall0 params crypto
    let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsContext crypto codec cvx.ctx0
      (HotStuffLogServiceImplementation.context wf) I ee.refst ee.refn
      ee.reftr (cvx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt childContextStep crypto codec pcall0)
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr) := by
  intro ee cvx st tr qy
  dsimp only [ProofBuilder.TransparentSemiReducedConditionsContextAt]
  rintro ⟨hI', hqv, hctx⟩
  have hMV := hMV' st hI'
  obtain ⟨hinv, hE0⟩ := hI st hI'
  dsimp only [childContextStep, AbstractProtocol2Sum.contextStep,
    AbstractChain.contextStep, ProofBuilder.ContextStepAt,
    AbstractProtocol2Sum.ContextStepAt]
  refine ⟨⟨?_, trivial⟩, trivial⟩
  obtain ⟨-, -, -, hnodes⟩ := hinv
  unfold AbstractChain.ContextStep
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · exact trivial
  rw [hb] at hqv
  rcases qy with _ | q
  · simp only [ProofBuilder.restrictTransition, AbstractProtocol2Sum.transition1,
      wrap_local, lockstep1_eq]
    intro node hnode
    obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hnode
    obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
    have := hqv.1.1 hN.guard
    cases this
  simp only [ProofBuilder.restrictTransition, AbstractProtocol2Sum.transition1,
    wrap_local, lockstep1_eq]
  intro node hnode
  obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hnode
  obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
  have g0 := hN.guard
  have g1 : d < (AbstractProtocol2Sum.state1 st).nodes.length ∧
      (AbstractProtocol2Sum.state1 st).nodes[d]!.isSome = true :=
    hN1.guard
  rw [if_pos g1, if_pos g0]
  obtain ⟨⟨hqch, hqcs⟩, hqcl⟩ := hqv.2 q rfl
  generalize hevt : EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ (Context := ReplicatedLogServiceAPI.Context)
      d c l) = evt at hqch hqcs hqcl ⊢
  have hcs : AbstractChainState.QueryValidHelper evt q.first.second
      N.first.second :=
    ifHonest_elim (f := AbstractChainState.QueryValidHelper evt q.first.second)
      hqcs (honest_nodes2 (honest_nodes1 hN))
  have hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second
      N.second :=
    (ifHonest_elim (f := fun n => AbstractRClients.QueryValidHelper (clSt st) d
      q.second n ∧ ∀ msg, (clPC pcall0 codec).relay msg =
        AbstractRClients.relayOf (clCodec codec) msg) hqcl
      (honest_nodes2 hN)).1
  have hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt
      q.first.first := hqch
  have hvch : ∀ p v, (p, v) ∈ vouchedOf st → c.checkRequest p () = some v := by
    have h := hctx
    simp only [AbstractReplicatedLogService.ContextStep, hb] at h
    exact (h ⟨_, honest_semiInterpret_of hN⟩).1.1
  obtain ⟨hci, hlc, hac, hrv, hev, -, hho⟩ := hnodes d N hN
  exact ⟨s1_lockCovers wf codec evt q c.checkRequest N hcs hlc,
    s2_acceptCovered wf codec evt q c.checkRequest N hcs hac,
    (fun id' node' hn' => by
      obtain ⟨N1', hN1', rfl⟩ := honest_of_nodes1 hn'
      obtain ⟨N', hN', rfl⟩ := honest_of_nodes1 hN1'
      exact s3_requestsChecked wf codec st evt q c.checkRequest N' hN'
        (hnodes id' N' hN').2.2.2.1 hvch),
    s4_prepareQCChecks wf codec pcall0 st evt q c.checkRequest N hcs hci,
    s5_interruptOk wf codec pcall0 st evt q c.checkRequest N hnode hch hcs hN
      hcl hci hev hho hvch (hE0 d N hN),
    s6_proposeCovered wf codec pcall0 st evt q c.checkRequest N _ hnode hch hcs
      (fun w hw => by
        subst hevt
        exact inner_event pcall0 crypto codec hMV d c _ l w hw),
    hPCv st hI' d N evt q c.checkRequest hN hcs,
    hER st hI' d N evt q c.checkRequest hN hcs⟩

end HotStuffLogServiceRestriction
