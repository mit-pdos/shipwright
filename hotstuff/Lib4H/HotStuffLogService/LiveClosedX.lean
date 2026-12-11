import Lib4H.HotStuffLogService.LivePreX
import Lib4H.HotStuffLogService.LiveCtxInv
import Lib4H.HotStuffLogService.PhaseViewsX
import Lib4H.HotStuffLogService.LiveCurEntered
import Lib4H.HotStuffLogService.RunExec
import Lib4H.HotStuffLogService.SendOrigin
import Lib4H.HotStuffLogService.PhaseGhost
import Lib4H.HotStuffLogService.CoverFacts2
import Lib4H.HotStuffLogService.CoverFacts3
import Lib4H.HotStuffLogService.LearnArms2
import Lib4H.HotStuffLogService.CoverFacts4
import Lib4H.HotStuffLogService.PendingKept
import Lib4H.HotStuffLogService.PendingAcc
import Lib4H.HotStuffLogService.EntryLearned2
import Lib4H.HotStuffLogService.EntryArms2
import Lib4H.HotStuffLogService.EntryArms3
import Lib4H.HotStuffLogService.FetchDecideFacts
import Lib4H.HotStuffLogService.FetchDecideFacts2
import Lib4H.HotStuffLogService.FirstEntry2
import Lib4H.HotStuffLogService.VotedStored
import Lib4H.HotStuffLogService.VoteStores
import Lib4H.HotStuffLogService.DecidedSome

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 MeasureV4 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseViewsX
open LiveGap (ChainNoGapFrom)

variable {M CS P1 P2 Nonce : Type}

noncomputable def h0X (wf : Runtime.Message → Bool) (value : ViewProof → ProtocolDefinitions.Value)
    (st : State P1 P2) (h src : NodeID) : Nat :=
  if hx : ∃ m, ExecKey.ExecAt wf (lenC st) (ExecKey.decLog value (Ex st)) m (nextKey st h src)
  then Nat.find hx else 0

theorem h0X_kept (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h src : NodeID)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hx : ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    (he : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.expectedAt st h src) :
    h0X wf reqValue (nextState wf pcall0 crypto codec st tr qy) h src =
      h0X wf reqValue st h src := by
  have hk : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src := by
    unfold nextKey; rw [he]
  have hlen := lenC_next wf pcall0 crypto codec st tr qy
  have hdc : DecidedDownClosed (Ex st) := decidedDownClosed_of hinv
  have hstab := decided_stab wf pcall0 crypto codec st tr qy
  have hu := LogFacts.decided_unique hinv.1.1.1
  have hu' := (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv.1.1).2
  have hag : ∀ m b, DecidedBlock (Ex st) m b → ∀ k, k ≤ m →
      ExecKey.decLog reqValue (Ex st) k =
        ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)) k :=
    fun m b hb k hk => by
      obtain ⟨b', hb'⟩ := hdc m b k hb hk
      exact ExecKey.decLog_stable _ hstab hu hu' hb'
  have hex : ∃ m, ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st)) m
      (nextKey st h src) := hx
  have hex' : ∃ m, ExecKey.ExecAt wf (lenC (nextState wf pcall0 crypto codec st tr qy))
      (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)))
      m (nextKey (nextState wf pcall0 crypto codec st tr qy) h src) := by
    obtain ⟨m, hm⟩ := hex
    obtain ⟨w, hw, -⟩ := ExecKey.execAt_some wf _ hm
    obtain ⟨b, hb, -⟩ := ExecKey.decLog_decided _ hw
    exact ⟨m, by rw [hlen, hk]; exact ExecKey.execAt_congr wf _ (hag m b hb) hm⟩
  have fw : ∀ m, ExecKey.ExecAt wf (lenC st)
      (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)))
      m (nextKey st h src) → ExecKey.ExecAt wf (lenC (nextState wf pcall0 crypto codec st tr qy))
      (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)))
      m (nextKey (nextState wf pcall0 crypto codec st tr qy) h src) :=
    fun m hm => by rw [hlen, hk]; exact hm
  have bw : ∀ m, ExecKey.ExecAt wf (lenC (nextState wf pcall0 crypto codec st tr qy))
      (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)))
      m (nextKey (nextState wf pcall0 crypto codec st tr qy) h src) → ExecKey.ExecAt wf (lenC st)
      (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)))
      m (nextKey st h src) :=
    fun m hm => by rw [hlen, hk] at hm; exact hm
  unfold h0X
  rw [dif_pos hex', dif_pos hex]
  obtain ⟨w, hw, -⟩ := ExecKey.execAt_some wf _ (Nat.find_spec hex)
  obtain ⟨b, hb, -⟩ := ExecKey.decLog_decided _ hw
  have hle : Nat.find hex' ≤ Nat.find hex := by
    exact Nat.find_min' hex' (fw _ (ExecKey.execAt_congr wf _ (hag _ b hb) (Nat.find_spec hex)))
  refine Nat.le_antisymm hle (Nat.find_min' hex ?_)
  have h2 := bw _ (Nat.find_spec hex')
  exact ExecKey.execAt_congr wf _ (fun k hk' => (hag _ b hb k (Nat.le_trans hk' hle)).symm) h2

def ExtraX (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (st : State P1 P2) : Prop :=
  ExecKey.ExpectedCanon value wf (lenC st) st ∧ ExecKey.DecidedNonBatch value (Ex st) ∧
    LedgerCover.LedgerCovers st ∧ SendOrigin.SendOriginInv value wf (lenC st) st ∧
    ChainNoGapFrom st 0 ∧
    FirstEntry2.IssuedEntered st ∧
    VotedStored.CertVotedLS st ∧ VotedStored.VotedOk st ∧
    LiveCtxInv.CtxInvX st

theorem decidedNonBatch_initX {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (value : ViewProof → ProtocolDefinitions.Value) (hi : ChildInit pcall0 st) :
    ExecKey.DecidedNonBatch value (Ex st) := by
  obtain ⟨⟨_, _, _, _, _, hcom, _⟩, _, _⟩ := hi
  have hcom' : ∀ w, (Ex st).committed w = false := hcom
  intro m b w hb
  obtain ⟨w', _, _, hc, _⟩ := hb
  rw [hcom' w'] at hc
  exact absurd hc Bool.false_ne_true

def GPreX (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) : Prop :=
  InvarLive wf pcall0 crypto codec st ∧ StepQueryValid pcall0 crypto codec st tr qy ∧
    ExtraX reqValue wf st ∧
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src ∧
    ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src) ∧
    ¬ ∃ n, PhaseCover.CoverHolds st (h0X wf reqValue st h src) n

def DriverGuard (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) (u : View) : Prop :=
  r.pview = u ∧ ∃ e val proof key b, r.pentry = some e ∧
    (cl.leads r.pview && cl.proposedIn () != some r.pview) = true ∧
    cl.heldRequest r.pview r.expected = some (val, proof, key) ∧
    HotStuffLogServiceImplementation.blockOn r.highQC
      (RClientsImplementation.packRequest proof val) = some b ∧
    b.height ≥ HotStuffLogServiceImplementation.frontier wf cl r.run r.decision

def WakeCoveredStep (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode (chainSt st).nodes dest node →
      AbstractChain.WakeCovered (chainPC pcall0 codec) (chainSt st).extra node dest
        (EnumeratedNetwork.transitionEvent crypto
          (JoinStep.chainTr wf crypto codec st tr qy).base) ctx.toReads (ctx.interrupt ())
  | .global _ => True

theorem wakeCovered_ls (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (pcall0 : PrePrivateCall M CS CL P1 P2) (st : State P1 P2)
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) (N : Node) {d : NodeID} (evt' : Event)
    (hhon : HonestNode (chainSt st).nodes d N.first.first)
    (hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt
      q.first.first)
    (hlink : ∀ w, AbstractChain.msgViewOf (chainPC pcall0 codec) evt = some w →
      evt' = evt) :
    AbstractChain.WakeCovered (chainPC pcall0 codec) st.extra.first.first
      N.first.first d evt'
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads
      (HotStuffLogServiceImplementation.chainInterrupt
        (HotStuffLogServiceImplementation.readings wf codec evt q chk)) := by
  obtain ⟨hnode, -⟩ := hch
  obtain ⟨hcm, -, -, hen, hvc, -⟩ := hnode N.first.first hhon
  let chpc := chainPC pcall0 codec
  let r := HotStuffLogServiceImplementation.readings wf codec evt q chk
  let R := r.chainReads
  have hpv : ∀ w e, HotStuffLogServiceImplementation.chainInterrupt
      r = .wake w e → w = r.pview := by
    intro w e hi
    unfold HotStuffLogServiceImplementation.chainInterrupt at hi
    split at hi
    · cases hi
    · split at hi
      · cases hi; rfl
      · cases hi
  cases hi : HotStuffLogServiceImplementation.chainInterrupt r with
  | noop => trivial
  | propose w b qc e => trivial
  | wake w e =>
    have hw := hpv w e hi
    show R.curView () = w ∨ AbstractChain.EntersOnStep chpc st.extra.first.first
      R N.first.first d evt' w
    rw [hw, readings_pview]
    cases hE : r.entered with
    | none => exact Or.inl rfl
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

theorem wakeCovered_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy) :
    WakeCoveredStep wf pcall0 crypto codec st tr qy := by
  unfold WakeCoveredStep
  cases hbase : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => trivial
  | local_ d c l =>
    intro node hnode
    obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hnode
    obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
    obtain ⟨q, trctx, l0, rfl, htb, hc, hch, -, -⟩ :=
      JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hq.1 hbase hN
    subst hc
    refine wakeCovered_ls wf codec pcall0 st _ q trctx.checkRequest N _ hnode hch (fun w hw => ?_)
    rw [htb] at hw ⊢
    cases l0 with
    | interrupt => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
    | timeout _ => simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
    | message cr src msg ps =>
      simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hw
      rw [EntryArms2.chain_l_eq wf pcall0 crypto codec st tr q hI.1.msgView hN hbase htb hw]
      simp [EnumeratedNetwork.transitionEvent]

theorem proposal_of_guard (pentry : Option ViewProof) (cond : Bool)
    (held : Option (ProtocolDefinitions.Value × ViewProof × RClientsAPI.Key))
    (highQC : Option (ValueCertificate × ViewValue)) (pview : View)
    {fr : ProtocolDefinitions.SeqNum} (e : ViewProof) (val : ProtocolDefinitions.Value)
    (proof : ViewProof) (key : RClientsAPI.Key) (b : HotStuffBlock.Block) :
    pentry = some e → cond = true → held = some (val, proof, key) →
    HotStuffLogServiceImplementation.blockOn highQC
      (RClientsImplementation.packRequest proof val) = some b →
    b.height ≥ fr →
    (match pentry with
      | none => none
      | some entry =>
        if cond then
          match held with
          | some (val, proof, key) =>
            (HotStuffLogServiceImplementation.blockOn highQC
              (RClientsImplementation.packRequest proof val)).bind fun b =>
              if b.height ≥ fr then
                some (pview, b, highQC.map Prod.fst, entry, key)
              else none
          | none => none
        else none) = some (pview, b, highQC.map Prod.fst, e, key) := by
  intro hpe hc hh hb hge
  subst hpe hh
  simp [hc, hb, hge]

theorem absFair_or_entered (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hcnt : Task.frontierOf st h src ≤ cnt)
    (he : FirstEntry2.IssuedEntered st) (hall : AllHold st (nextKey st h src)) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨ ∃ w, EnteredJ st w := by
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt st tr qy
      hcnt hA)
  obtain ⟨n, hn⟩ := honest_of_aComp_pos (Nat.pos_of_ne_zero hA)
  exact Or.inr (FirstEntry.enteredJ_of_allHold he hall ⟨h, n, hn⟩)

noncomputable def lsPX (wf : Runtime.Message → Bool)
    (learn : State P1 P2 → Nat) (learnTask : State P1 P2 → ProofBuilder.AbstractTask Task)
    (xs : State P1 P2 → Prop)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL)) :
    LsParams P1 P2 where
  learn := learn
  learnTask := learnTask
  coverM st := PhaseCover.coverM (CoverFacts4.PCa (chainPC pcall0 codec) st)
    (h0X wf reqValue) st
  coverTask st := PhaseCover.coverTask (CoverFacts4.PCa (chainPC pcall0 codec) st)
    (h0X wf reqValue) st
  h0 := h0X wf
  decided value st h src := PhaseDecide.InDecide (h0X wf value) st h src
  fkey value st h src cnt := PhaseFetchT.keyFetchT (h0X wf value) holderRankC st h src cnt
  fkey_pA _ _ _ _ _ := FetchDecideFacts.pA_keyFetchT
  fkey_phase _ _ _ _ _ hp := FetchDecideFacts.pPhase_keyFetchT hp
  ftask st h _ := PhaseFetchT.ctaskFetchT holderC .tickF st h
  dkey value st h src cnt := PhaseDecide.keyDecide (h0X wf value) st h src cnt
  dkey_pA _ _ _ _ _ := FetchDecideFacts.pA_keyDecide
  dkey_phase _ _ _ _ _ := FetchDecideFacts.pPhase_keyDecide
  dtask st h _ := PhaseDecide.ctaskDecide st h
  done value st k := ExecKey.ExecKey value wf (lenC st) (Ex st) k
  vkey value st h src cnt := keyViewsX value wf (lenC st) learn st h src cnt
  vkey_pA _ _ _ _ _ := rfl
  vkey_phase _ _ _ _ _ := rfl
  vtask st _ _ := ctaskViews learn learnTask st
  holder value st h src := ∃ n, PhaseCover.CoverHolds st (h0X wf value st h src) n
  gkey value st h src cnt := PhaseGhost.keyGhost (h0X wf value) st h src cnt
  gkey_pA _ _ _ _ _ := rfl
  gkey_phase _ _ _ _ _ := rfl
  gtask st _ _ := PhaseGhost.ctaskGhost st
  extra value st := ExtraX value wf st ∧ CoverFacts.CommitBound st ∧
    CoverFacts.HonestCommitLearned st ∧ CoverFacts4.AccInv (chainPC pcall0 codec) st ∧
    PendingAcc.PendingAccInv pcall0 codec st ∧ FetchDecideFacts.RetargetInv st ∧
    DecidedSome.ExecGeFrontier st ∧ DecidedSome.DCInv st ∧ xs st

section Map

variable {learn : State P1 P2 → Nat} {learnTask : State P1 P2 → ProofBuilder.AbstractTask Task}
    {xs : State P1 P2 → Prop}
    {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {params : List (Option ImplParameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)}

noncomputable def lsPXWith (V : LsParams P1 P2) (wf : Runtime.Message → Bool)
    (learn : State P1 P2 → Nat) (learnTask : State P1 P2 → ProofBuilder.AbstractTask Task)
    (xs : State P1 P2 → Prop)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL)) :
    LsParams P1 P2 :=
  { lsPX wf learn learnTask xs pcall0 codec with
    vkey := V.vkey, vkey_pA := V.vkey_pA, vkey_phase := V.vkey_phase, vtask := V.vtask,
    gkey := V.gkey, gkey_pA := V.gkey_pA, gkey_phase := V.gkey_phase, gtask := V.gtask }

def ViewsStepAt (P : LsParams P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    ¬ P.done reqValue st (nextKey st h src) →
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt <
      Task.aComp st h src cnt ∨
    (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        Task.aComp st h src cnt ∧
      nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
        nextKey st h src ∧
      P.done reqValue (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src)) ∨
    lsLess (P.vkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src
        cnt)
      (P.vkey reqValue st h src cnt) ∨
    (P.vkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        P.vkey reqValue st h src cnt ∧
      P.vtask (nextState wf pcall0 crypto codec st tr qy) h src =
        P.vtask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (P.vtask st h src))

def GhostStepAt (P : LsParams P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    0 < Task.aComp st h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    ¬ P.holder reqValue st h src →
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt <
      Task.aComp st h src cnt ∨
    P.holder reqValue (nextState wf pcall0 crypto codec st tr qy) h src ∨
    lsLess (P.gkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src
        cnt)
      (P.gkey reqValue st h src cnt) ∨
    (P.gkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        P.gkey reqValue st h src cnt ∧
      P.gtask (nextState wf pcall0 crypto codec st tr qy) h src =
        P.gtask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (P.gtask st h src))

theorem lsLiveOpen_with (V : LsParams P1 P2)
    (hv : ViewsStepAt (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 params crypto
      codec)
    (hg : GhostStepAt (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 params crypto
      codec) :
    LsLiveOpen (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 params crypto codec
    where
  viewsStep := hv
  ghostStep := hg
  doneKept st tr qy h src cnt hp _ hd := by
    dsimp only [lsPXWith, lsPX]
    rw [lenC_next wf pcall0 crypto codec st tr qy]
    exact ExecKey.execKey_next (value := reqValue) (wf := wf) (size := lenC st)
      wf pcall0 crypto codec st tr qy hp.1.1.1 (decidedDownClosed_of hp.1) hd
  holderKept st tr qy h src cnt hp hk hd hh := by
    obtain ⟨n, hn⟩ := hh
    refine ⟨n, ?_⟩
    show PhaseCover.CoverHolds (nextState wf pcall0 crypto codec st tr qy)
      (h0X wf reqValue (nextState wf pcall0 crypto codec st tr qy) h src) n
    rw [h0X_kept wf pcall0 crypto codec st tr qy h src hp.1 hd (congrArg Prod.snd hk)]
    exact CoverFacts.coverKept_next wf pcall0 crypto codec st tr qy hp.1
      ⟨hp.2.2.1, hp.2.2.2.1⟩ _ n hn
  cover st tr qy h src cnt hp hpos hk hd hh hc := by
    have hI := hp.1
    have hx := hp.2.1
    have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
    by_cases hs : st.stable = false
    · exact Or.inl (absFair_of_not_stable wf pcall0 params crypto codec _ st tr qy hs)
    have hs' : st.stable = true := by simpa using hs
    by_cases hc' : CoveredAt (h0X wf reqValue) (nextState wf pcall0 crypto codec st tr qy) h src
    · exact Or.inr (Or.inl hc')
    have hC : PhaseCover.CoverCtx (lsPXWith V wf learn learnTask xs pcall0 codec) wf pcall0 crypto
        codec st tr qy h src cnt := ⟨hI, hx, hq, hpos, hk, hd, hc, hs', hc'⟩
    have hh0 := h0X_kept wf pcall0 crypto codec st tr qy h src hI hd (congrArg Prod.snd hk)
    obtain ⟨hD, hTm⟩ := CoverFacts.delayKept_next wf pcall0 crypto codec st tr qy
    right; right
    exact CoverFacts3.cover_coreS (lsPXWith V wf learn learnTask xs pcall0 codec)
      (CoverFacts4.PCa (chainPC pcall0 codec) st)
      (CoverFacts4.PCa (chainPC pcall0 codec) (nextState wf pcall0 crypto codec st tr qy))
      (h0X wf reqValue) st (nextState wf pcall0 crypto codec st tr qy) h src cnt rfl rfl rfl rfl
      (fun _ h => CoverFacts4.pca_next wf pcall0 crypto codec st tr qy h)
      (ChildFair wf pcall0 crypto codec st tr qy)
      (PhaseCover.aComp_le wf pcall0 crypto codec st tr qy h src cnt hpos) hh0 hh
      (fun n hn => CoverFacts.coverKept_next wf pcall0 crypto codec st tr qy hI hq _ n hn) hD hTm
      (fun t ht => CoverFacts.deadlineBound_field (lsPXWith V wf learn learnTask xs pcall0 codec)
        (CoverFacts4.PCa (chainPC pcall0 codec) st) wf pcall0 crypto codec
        (fun _ _ _ _ _ _ hc => hc.2.1.2.1) st tr qy h src cnt t hC ht)
      (fun t ht => CoverFacts.deadlineBound_field (lsPXWith V wf learn learnTask xs pcall0 codec)
        (CoverFacts4.PCa (chainPC pcall0 codec) (nextState wf pcall0 crypto codec st tr qy))
        wf pcall0 crypto codec
        (fun _ _ _ _ _ _ hc => hc.2.1.2.1) st tr qy h src cnt t hC ht)
      (fun t ht => PendingKept.pendingKept_of wf pcall0 crypto codec st tr qy _ h src hI hq
        hpos hc' hh0 (hx.2.2.2.2.1 h) ht)
      (fun t ht hf => CoverFacts3.tickDrops_of wf pcall0 crypto codec st tr qy _ _ h src t hh0
        ht hf hs')
      (fun hf => LearnArms.learnArms_of wf pcall0 crypto codec st tr qy (h0X wf reqValue) h src
        cnt hpos hc hs' hh hh0 (LearnArms2.honestCommitMono_of hI)
        (CoverFacts4.honestCommitPCa_of hI hx.2.2.2.1)
        (LearnArms2.sendsHonest_of wf crypto codec st tr qy) hf)
  fetchStep st tr qy h src cnt hp _ hk hd _ hc hf := by
    have hI := hp.1
    have hx0 := hp.2.1
    have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
    have hI' := invarLive_next wf pcall0 crypto codec st tr qy hI hq
    obtain ⟨node, hn, hcov⟩ := hc
    obtain ⟨node', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn
    have hnd : ¬ PhaseFetchT.DecidedCovers node.first.second (h0X wf reqValue st h src) :=
      fun hdc => hf ⟨node, hn, hdc⟩
    rcases PhaseFetchT.step_fetchT wf pcall0 params crypto codec st tr qy (h0X wf reqValue)
      holderC .tickF holderRankC h src cnt (Nat.le_of_eq hp.2.2.2.2.2.symm) hI hI' hq hn hn'
      hcov hnd
      { h0Kept := fun he => h0X_kept wf pcall0 crypto codec st tr qy h src hI hd he
        viewUnique := IndepFacts.viewUnique_of hI
        fetchEnabled := fun v hv hs => fetchEnabled_of_stored wf pcall0 crypto codec st tr qy
          h hI hq hn v hv hs (StoredInv.stored_of_missing hI.1.1 hn v hv
            (VotedStored.certParentStored_of hx0.1.2.2.2.2.2.2.1
            hx0.1.2.2.2.2.2.2.2.1))
        retargetOk := hx0.2.2.2.2.2.1 h node hn
        missingMoved := fun v hv htc hne => FetchDecideFacts2.missingMoved_of wf pcall0 crypto
          codec st tr qy h hI.1.1 hI'.1.1 hn hn' (IndepFacts.viewUnique_of hI) hv htc hne
        holderStable := fun v _ _ => holderKept_C (fun m hs =>
          IndepFacts.storesView_next wf pcall0 crypto codec st tr qy hI hq m v hs) } with
      h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨node', hn', h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  decideStep st tr qy h src cnt hp _ hk hd _ hc hf := by
    have hI := hp.1
    have hx0 := hp.2.1
    have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
    obtain ⟨node, hn, hdc⟩ := hf
    obtain ⟨n2, hn2, -⟩ := hc
    have e1 : st.nodes[h]? = some (some node) := hn
    have e2 : st.nodes[h]? = some (some n2) := hn2
    have he : node = n2 := Option.some.inj (Option.some.inj (e1.symm.trans e2))
    rw [he] at hdc
    obtain ⟨node', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn2
    have hxp : ∃ m, ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st)) m
        (nextKey st h src) := hd
    have hxh0 := Nat.find_spec hxp
    have hh0 : h0X wf reqValue st h src = Nat.find hxp := by unfold h0X; rw [dif_pos hxp]
    rw [← hh0] at hxh0
    rcases PhaseDecide.step_decide wf pcall0 params crypto codec st tr qy (h0X wf reqValue) h src
      cnt (Nat.le_of_eq hp.2.2.2.2.2.symm) hn2 hn' hI hdc
      { h0Kept := fun he => h0X_kept wf pcall0 crypto codec st tr qy h src hI hd he
        pastKey := fun hm _ => by
          have hxpost : ExecKey.ExecKey reqValue wf
              (lenC (nextState wf pcall0 crypto codec st tr qy))
              (Ex (nextState wf pcall0 crypto codec st tr qy))
              (nextKey (nextState wf pcall0 crypto codec st tr qy) h src) := by
            rw [lenC_next wf pcall0 crypto codec st tr qy, hk]
            exact ExecKey.execKey_next (value := reqValue) (wf := wf) (size := lenC st)
              wf pcall0 crypto codec st tr qy hI.1.1 (decidedDownClosed_of hI) hd
          have hxp : ∃ m, ExecKey.ExecAt wf (lenC (nextState wf pcall0 crypto codec st tr qy))
              (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy))) m
              (nextKey (nextState wf pcall0 crypto codec st tr qy) h src) := hxpost
          have hx' := Nat.find_spec hxp
          have hh0 : h0X wf reqValue (nextState wf pcall0 crypto codec st tr qy) h src =
              Nat.find hxp := by unfold h0X; rw [dif_pos hxp]
          rw [← hh0, lenC_next wf pcall0 crypto codec st tr qy] at hx'
          exact PhaseDecide.pastKey_of wf pcall0 crypto codec st tr qy (h0X wf reqValue)
            reqValue (lenC st) hI.1.1 hq.1 hx0.1.2.2.1
            (ExecKey.expectedCanon_next wf (lenC st) pcall0 crypto codec st tr qy hI.1.1 hq.1 rfl
              hx0.1.1) hn2 hn' hx' hm
        msgRuns := FetchDecideFacts.msgRuns_of wf pcall0 crypto codec st tr qy hq hn2
        decidedSome := DecidedSome.decidedSome_holds wf pcall0 crypto codec st tr qy reqValue
          (lenC st) hI hq hx0.1.1 hn2 hxh0 hx0.2.2.2.2.2.2.1 hx0.2.2.2.2.2.2.2.1 hdc } with
      h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  decidedKept st tr qy h src cnt hp hk hd hc hf := by
    have hI := hp.1
    have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
    obtain ⟨node, hn, hdc⟩ := hf
    obtain ⟨n2, hn2, -⟩ := hc
    have e1 : st.nodes[h]? = some (some node) := hn
    have e2 : st.nodes[h]? = some (some n2) := hn2
    have he : node = n2 := Option.some.inj (Option.some.inj (e1.symm.trans e2))
    rw [he] at hdc
    obtain ⟨node', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn2
    have hh := h0X_kept wf pcall0 crypto codec st tr qy h src hI hd (congrArg Prod.snd hk)
    exact ⟨node', hn', by
      show PhaseFetchT.DecidedCovers node'.first.second
        (h0X wf reqValue (nextState wf pcall0 crypto codec st tr qy) h src)
      rw [hh]
      exact FetchDecideFacts2.decidedCovers_next wf pcall0 crypto codec st tr qy h hI
        (invarLive_next wf pcall0 crypto codec st tr qy hI hq) hn2 hn' hdc⟩
  coveredKept st tr qy h src cnt hp hk hdk hc := by
    have hI := hp.1
    have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
    have he : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
        Measure.expectedAt st h src := congrArg Prod.snd hk
    obtain ⟨node, hn, hcov⟩ := hc
    obtain ⟨node', hn', hcov'⟩ :=
      IndepFacts.commitKept_of wf pcall0 crypto codec st tr qy h hI hq node _ hn hcov
    refine ⟨node', hn', ?_⟩
    show Covered node'.first.second
      (h0X wf reqValue (nextState wf pcall0 crypto codec st tr qy) h src)
    rw [h0X_kept wf pcall0 crypto codec st tr qy h src hI hdk he]
    exact hcov'

end Map

end LiveClosedLS

end HotStuffLogServiceRestriction
