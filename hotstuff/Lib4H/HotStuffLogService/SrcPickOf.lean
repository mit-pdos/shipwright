import Lib4H.HotStuffLogService.SrcPick
import Lib4H.HotStuffLogService.QcLedger2
import Lib4H.HotStuffLogService.LiveCtxInv
import Lib4H.HotStuffLogService.ProposalFresh

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SrcPickOf

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseRunsFetch PhaseViewsX
open LearnTargets LagTargets SrcPick
open HotStuffLogServiceImplementation (higher below certOf blockOn)

variable {M CS P1 P2 Nonce : Type}

theorem readings_eq_of_ctx (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) {t1 t2 : ReplicatedLogServiceAPI.Context}
    (h : (HotStuffLogServiceImplementation.context wf codec evt q t1).first.first =
      (HotStuffLogServiceImplementation.context wf codec evt q t2).first.first) :
    HotStuffLogServiceImplementation.readings wf codec evt q t1.checkRequest =
      HotStuffLogServiceImplementation.readings wf codec evt q t2.checkRequest := by
  have hw : HotStuffLogServiceImplementation.wrapCheck wf t1.checkRequest =
      HotStuffLogServiceImplementation.wrapCheck wf t2.checkRequest :=
    congrArg (fun c : ChainAPI.Context => c.checkRequest) h
  unfold HotStuffLogServiceImplementation.readings
  rw [hw]

theorem counterRead_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (q : Query) {p : NodeID} {trctx : ReplicatedLogServiceAPI.Context}
    {l0 : EnumeratedNetwork.LocalTransition Nonce} (htb : tr.base = .local_ p trctx l0)
    {N : Node} (hN : HonestNode st.nodes p N)
    (hqv : LogFacts.QV pcall0 crypto codec st tr (some q))
    (hcl : AbstractRClients.QueryValidHelper (clSt st) p q.second N.second) (src : NodeID)
    (hkey : nextKey (nextState wf pcall0 crypto codec st tr (some q)) p src = nextKey st p src) :
    (nextKey st p src).2 = (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).expected
      (nextKey st p src).1 := by
  obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr (some q) hN
  rw [← SendOriginStep.leader_expected wf pcall0 crypto codec st tr q hqv htb hN hn' hcl]
  show expectedAt st p src = ExecutionLedger.expected n'.second.ledger src
  rw [← expectedAt_honest hn']
  have := congrArg Prod.snd hkey
  exact this.symm

theorem readingsExpected_of {value : ViewProof → ProtocolDefinitions.Value}
    {wfL : Runtime.Message → Bool} {size : NodeID} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (q : Query) {d : NodeID} {trctx : ReplicatedLogServiceAPI.Context}
    {l0 : EnumeratedNetwork.LocalTransition Nonce} (htb : tr.base = .local_ d trctx l0)
    {N : Node} (hN : HonestNode st.nodes d N)
    (hqv : LogFacts.QV pcall0 crypto codec st tr (some q))
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second N.second)
    {k0 : RClientsAPI.Key}
    (h0 : lag value wfL size (nextState wf pcall0 crypto codec st tr (some q)) k0 = 0)
    (hc : ExecKey.ExpectedCanon value wfL size (nextState wf pcall0 crypto codec st tr (some q)))
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wfL size
      (Ex (nextState wf pcall0 crypto codec st tr (some q))) (predKey k0))
    (hnot : ¬ ExecKey.ExecKey value wfL size
      (Ex (nextState wf pcall0 crypto codec st tr (some q))) k0) :
    (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).expected k0.1 =
      k0.2 := by
  obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr (some q) hN
  rw [← SendOriginStep.leader_expected wf pcall0 crypto codec st tr q hqv htb hN hn' hcl]
  exact lag_zero_expected h0 hc hpred hnot d n' hn'

theorem filter3_some' {α : Type} (p : α → Bool) (a b c : Option α) (e : α)
    (h : (a.filter p <|> b.filter p <|> c.filter p) = some e) : p e = true := by
  have hf : ∀ (o : Option α) x, o.filter p = some x → p x = true := fun o x h => by
    rw [Option.filter_eq_some_iff] at h; exact h.2
  rcases ha : a.filter p with _ | x
  · rcases hb : b.filter p with _ | y
    · rw [ha, hb] at h; exact hf c e h
    · rw [ha, hb] at h; obtain rfl : y = e := Option.some.inj h; exact hf b _ hb
  · rw [ha] at h; obtain rfl : x = e := Option.some.inj h; exact hf a _ ha

theorem cur_le_pview' (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    q.first.second.curView () ≤
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview := by
  show _ ≤ (match (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered with
      | some (v, _) => v | none => q.first.second.curView ())
  split
  · rename_i v pr h
    have := filter3_some' _ _ _ _ _ h
    exact Nat.le_of_lt (of_decide_eq_true this)
  · exact le_refl _

theorem k0Proposable_of_lag {size : NodeID} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) {k0 : RClientsAPI.Key}
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hall : AllHold st k0) (hHS : HeldSub st)
    (hIS : ClientsMarks.InflightSent st)
    (hlag : lag reqValue wf size st k0 = 0)
    (hkey : DecRecKey reqValue st) (hda : ClientsMarks.DecidedAboveExec st)
    (hdke : DecidedKeyExec reqValue wf size st)
    (hsz : k0.1 < size)
    (hpred : 0 < k0.2 → ExecKey.ExecKey reqValue wf size (Ex st) (predKey k0))
    (hnot : ¬ ExecKey.ExecKey reqValue wf size (Ex st) k0)
    (hexp : ∀ d n q trctx l0 c l, HonestNode st.nodes d n → qy = some q →
      tr.base = .local_ d trctx l0 →
      (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l →
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).expected k0.1 =
        k0.2) :
    K0Proposable wf pcall0 crypto codec st tr qy k0 := by
  intro u val pf h0 _ d n q trctx l0 c l hn hq htb hl hu hun
  have hheld := hall d n hn
  rcases hun with a1 | a2 | a3 | a4 | a5
  · exact a1 (hHS d n hn k0 hheld)
  · have : n.second.held.contains k0 = true := (Dafny.Map.mem_iff_contains _ _).1 hheld
    rw [this] at a2; cases a2
  · obtain ⟨q', -, -, hq', -, -, -, hcs, -⟩ :=
      JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv.1 hl hn
    have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
    subst hqq
    have hcv : n.first.second.curView ≤ u := by
      rw [hu, ← hcs.1]; exact cur_le_pview' wf codec _ q' _
    exact ClientsMarks.not_inflight_ge_of hIS hn h0 hcv k0 a3
  · rw [notDecided_lag hlag hkey hda hdke hpred hnot hsz hn] at a4; cases a4
  · exact a5 (hexp d n q trctx l0 c l hn hq htb hl).symm

theorem higher_ge_left {a b : Option (ValueCertificate × ViewValue)} {x : ValueCertificate × ViewValue}
    (ha : a = some x) : ∃ h, higher a b = some h ∧ x.1.view ≤ h.1.view := by
  subst ha
  rcases b with _ | ⟨y, yv⟩
  · exact ⟨x, rfl, Nat.le_refl _⟩
  · obtain ⟨x1, x2⟩ := x
    simp only [higher]
    split
    · rename_i hgt; exact ⟨(y, yv), rfl, Nat.le_of_lt hgt⟩
    · exact ⟨(x1, x2), rfl, Nat.le_refl _⟩

theorem higher_mono_left {a b : Option (ValueCertificate × ViewValue)} {v : View}
    (ha : ∃ h, a = some h ∧ v ≤ h.1.view) : ∃ h, higher a b = some h ∧ v ≤ h.1.view := by
  obtain ⟨x, hx, hv⟩ := ha
  obtain ⟨h, hh, hle⟩ := higher_ge_left (b := b) hx
  exact ⟨h, hh, Nat.le_trans hv hle⟩

theorem highQC_ge (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (cs : AbstractChainState.Node)
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second cs) :
    ∀ p, cs.prepareQC = some p →
      p.1.view < (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview →
      ∃ h, (HotStuffLogServiceImplementation.readings wf codec evt q chk).highQC = some h ∧
        p.1.view ≤ h.1.view := by
  intro p hp hlt
  have hb : below (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview
      (q.first.second.prepareQC ()) = some p := by
    rw [hcs.2.2.1, hp]
    simp [below, Option.filter, hlt]
  exact higher_mono_left (higher_mono_left (higher_mono_left (higher_mono_left
    ⟨p, hb, Nat.le_refl _⟩)))

theorem highQC_cert (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (pcall0 : PrePrivateCall M CS CL P1 P2) (st : State P1 P2)
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) (N : Node) {d : NodeID}
    (hhon : HonestNode (chainSt st).nodes d N.first.first)
    (hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt q.first.first)
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second N.first.second)
    (hinv : AbstractChainState.Inv (CertP (chainPC pcall0 codec)
      st.extra.first.first) (CertPL st.extra.first.first)
      (CertPC st.extra.first.first) N.first.second) :
    ∀ h, (HotStuffLogServiceImplementation.readings wf codec evt q chk).highQC = some h →
      CertP (chainPC pcall0 codec) (chainSt st).extra h := by
  obtain ⟨hnode, hchk, -, ⟨hhq, -⟩, hcas, -⟩ := hch
  obtain ⟨hcm, hpp, hpc, -, hvc, -⟩ := hnode N.first.first hhon
  let chpc := chainPC pcall0 codec
  let priv := st.extra.first.first.priv
  let r := HotStuffLogServiceImplementation.readings wf codec evt q chk
  let R := r.chainReads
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
  intro h hh
  obtain ⟨c, v⟩ := h
  have hck := (hhigh c v hh).2
  obtain ⟨hb, hc⟩ := hcas.1 c v hck
  exact ⟨hck, hb, hc⟩

theorem srcPickExp_of (p src : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hE : QcLedgerStep.ExecLeInv st) (hF : QcLedger2.FrontierLeDecided pcall0 codec st)
    (hPG : QcLedger.PrepGeCommit st)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (hsent : ∀ u node, HonestNode (chainSt st).nodes p node →
      p = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      ((chainSt st).extra.certified u).isSome = true → (chainSt st).extra.send u ≠ none)
    (hkey : nextKey (nextState wf pcall0 crypto codec st tr qy) p src = nextKey st p src) :
    SrcPickExp (M := M) (CS := CS) p src wf crypto codec st tr qy := by
  unfold SrcPickExp
  cases hb : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global g => trivial
  | local_ dest ctx l =>
    intro hd node hnode u hlead hs htop q trctx hq hctx r hpv N hN _
    subst hd
    obtain ⟨q', trctx', l0, hq', htb, hc', hch, hcs, hcl⟩ :=
      JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv.1 hb hN
    subst hq'
    have hqq : q' = q := Option.some.inj hq
    subst hqq
    have hr : r = HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q' trctx'.checkRequest :=
      readings_eq_of_ctx wf codec _ q' (hctx.symm.trans hc')
    have hinvN := (hinv.2.2.2 dest N hN).1
    refine ⟨hr ▸ counterRead_of wf pcall0 crypto codec st tr q' htb hN hqv.1 hcl src hkey, ?_⟩
    rw [hr] at hpv ⊢
    subst hpv
    exact QcLedger2.pickGood_of_top (st := st) (chpc := chainPC pcall0 codec) hinv.1 wf q'.second
      _ N.first.second (QcLedger2.decidedLeCommit_of hinv dest N hN) (hPG dest N hN)
      (fun d hd => ⟨(hinvN.2.decided.2.1 d hd).1, (hinvN.2.decided.2.1 d hd).2.2⟩)
      hinvN.2.prepareQC hC hV htop (hsent _ node hnode hlead) hs
      (highQC_cert wf codec pcall0 st _ q' _ N (honest_nodes1 (honest_nodes1 hN)) hch hcs hinvN)
      (highQC_ge wf codec _ q' _ N.first.second hcs)
      (QcLedger2.postRunFrontierLeD_of wf pcall0 crypto codec st tr q' htb hN hinv hqv.1 hE hF
        hcl)

end SrcPickOf

end HotStuffLogServiceRestriction
