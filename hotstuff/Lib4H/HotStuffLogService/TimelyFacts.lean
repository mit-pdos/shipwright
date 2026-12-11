import Lib4H.HotStuffLogService.TimelyBase
import Lib4H.HotStuffLogService.LiveCtxLinks
import Lib4H.HotStuffLogService.LiveCommitHit
import Lib4H.HotStuffLogService.LiveCommitted
import Lib4H.HotStuffLogService.LiveCommitSend

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace TimelyFacts

open LiveClosedLS LiveCtxCore LiveCtxStep TimelyBase MeasureV3

variable {M CS P1 P2 Nonce : Type}

theorem chain_new_entry {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) (id : NodeID) (nd : AbstractChain.Node) (u : View)
    (h0 : (nd.views u).entry = none)
    (h1 : ((AbstractChain.nextNode pcall crypto S T id nd).views u).entry.isSome = true) :
    ∃ cctx lC, T.base = .local_ id cctx lC ∧ id < S.nodes.length ∧
      (AbstractChain.nextViewNode pcall crypto S nd.time T u (nd.views u)).entry.isSome = true := by
  rcases T with ⟨base, abs⟩
  cases base with
  | global g => simp [AbstractChain.nextNode, h0] at h1
  | local_ d c l =>
    by_cases hc : id = d ∧ id < S.nodes.length
    · obtain ⟨rfl, hlt⟩ := hc
      refine ⟨c, l, rfl, hlt, ?_⟩
      simpa [AbstractChain.nextNode, AbstractChain.nextNodeLocal, hlt] using h1
    · dsimp only [AbstractChain.nextNode] at h1
      rw [if_neg hc, h0] at h1
      simp at h1

theorem nvn_new_entry_arms {Private : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State Private) (time : Time)
    (dest : NodeID) (ctx : ChainAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (T : AbstractChain.Transition Private Nonce) (hb : T.base = .local_ dest ctx l) (w : View)
    (vn : AbstractChain.ViewNode) (hn : vn.entry = none) {p : ViewProof}
    (h : (AbstractChain.nextViewNode pcall crypto S time T w vn).entry = some p) :
    (AbstractChain.SeesInterrupt pcall ctx l w ∧
      AbstractChain.interruptEntry (ctx.interrupt ()) w = some p) ∨
    ((vn.accepted.isNone = true ∧
        (AbstractChain.acceptPay pcall S.extra.priv ctx.toReads dest
          (EnumeratedNetwork.transitionEvent crypto T.base) w).bind
          (fun q => (HotStuffBlock.decodeProposal q).map (·.entry)) = some p) ∨
      (¬ (vn.accepted.isNone = true ∧
        ((AbstractChain.acceptPay pcall S.extra.priv ctx.toReads dest
          (EnumeratedNetwork.transitionEvent crypto T.base) w).bind
          (fun q => (HotStuffBlock.decodeProposal q).map (·.entry))).isSome = true) ∧
        AbstractChain.voteEntry pcall S.extra.priv dest
          (EnumeratedNetwork.transitionEvent crypto T.base) w = some p)) := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  unfold AbstractChain.nextViewNode at h
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr (Or.inl ⟨h2.1, h⟩)
  · exact Or.inr (Or.inr ⟨h2, h⟩)

theorem voteEntry_message {Private : Type} (pcall : AbstractChain.PrivateCall Private)
    (priv : Private) (id : NodeID) (evt : Event) (w : View)
    (h : (AbstractChain.voteEntry pcall priv id evt w).isSome = true) :
    ∃ msg sigs, evt = .message msg sigs ∧ pcall.msgView msg = some w := by
  unfold AbstractChain.voteEntry at h
  split at h
  · rename_i msg sigs
    split_ifs at h with hv
    · exact ⟨msg, sigs, rfl, hv⟩
    · simp at h
  · simp at h

theorem bind_isSome {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : o.isSome = true := by
  cases o <;> simp_all

theorem lstep_not_timeout {lC lS l0 : EnumeratedNetwork.LocalTransition Nonce}
    (hC : ∀ t, lC ≠ .timeout t) (h1 : InvarChain.LStep lC l0) (h2 : InvarChain.LStep lS l0) :
    ∀ t, lS ≠ .timeout t := by
  intro t ht
  subst ht
  rcases h2 with h | ⟨h, _⟩
  · subst h
    rcases h1 with h | ⟨-, cr, s, m, ps, h⟩
    · exact hC t h
    · cases h
  · cases h

theorem interrupt_view (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) {u : View} {p : ViewProof}
    (h : AbstractChain.interruptEntry (HotStuffLogServiceImplementation.chainInterrupt
      (HotStuffLogServiceImplementation.readings wf codec evt q chk)) u = some p) :
    u = (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview := by
  have hprop := @InvarCover.proposal_pview M CS wf codec evt q chk
  generalize HotStuffLogServiceImplementation.readings wf codec evt q chk = r at *
  unfold HotStuffLogServiceImplementation.chainInterrupt at h
  cases hpr : r.proposal with
  | some x =>
    simp only [hpr] at h
    obtain ⟨v, b, qc, e, k⟩ := x
    simp only [AbstractChain.interruptEntry] at h
    split_ifs at h with hw
    rw [← hw]
    exact hprop hpr
  | none =>
    simp only [hpr] at h
    cases hpe : r.pentry with
    | none => simp [hpe, AbstractChain.interruptEntry] at h
    | some e =>
      simp only [hpe, AbstractChain.interruptEntry] at h
      split_ifs at h with hw
      exact hw.symm

theorem orElse3_some_of {α β : Type} (a b : Option (α × β)) (x : α × β) :
    ∃ y z, (a <|> b <|> some x) = some (y, z) := by
  cases a <;> cases b <;> exact ⟨_, _, rfl⟩

theorem entered_of_nowEnter (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) {u : View} {p : ViewProof}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q chk).nowEnter = some (u, p))
    (hu : q.first.second.curView () < u) :
    ∃ w' p', (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered = some (w', p') := by
  simp only [HotStuffLogServiceImplementation.readings] at h ⊢
  simp only [h, Option.filter, gt_iff_lt, hu, decide_true, ite_true]
  exact orElse3_some_of _ _ _

theorem entry_le_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node) {u : View}
    (h0 : (node.first.first.views u).entry = none)
    (h1 : ((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first).views u).entry.isSome
      = true) :
    u ≤ (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id node.first.second).curView := by
  obtain ⟨cctx, lC, hbC, -, hnew⟩ := chain_new_entry _ crypto _ _ id _ u h0 h1
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hLC, ⟨lS, hbS, hLS⟩, hchq, hcsq⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hq.1 hn hbC
  have hcv := InvarCover.cs_nextNode_curView (csPC pcall0 codec) crypto (csSt st)
    (InvarCover.csTr wf crypto codec st tr (some q)) id node.first.second
  have hcq : q.first.second.curView () = node.first.second.curView :=
    InvarCover.cs_curView_query (honest_nodes2 (honest_nodes1 hn)) hcsq
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hnew
  rcases nvn_new_entry_arms _ crypto _ _ id cctx lC _ hbC u _ h0 hp with ⟨hsee, hie⟩ | harm
  ·
    have hntC : ∀ t, lC ≠ .timeout t := by
      intro t ht
      subst ht
      simp [AbstractChain.SeesInterrupt] at hsee
    have hntS := lstep_not_timeout hntC hLC hLS
    rw [hcc] at hie
    have hu := interrupt_view wf codec _ q trctx.checkRequest hie
    rw [readings_pview] at hu
    cases he : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered with
    | none =>
      rw [he] at hu
      rw [hu, hcq]
      exact hcv.1
    | some vp =>
      obtain ⟨v, p'⟩ := vp
      rw [he] at hu
      rw [hu]
      exact hcv.2 _ lS hbS hntS v p' he
  ·
    have hmsg : ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (InvarCover.chainTr wf crypto codec st tr (some q)).base = .message msg sigs ∧
        (chainPC pcall0 codec).msgView msg = some u := by
      rcases harm with ⟨-, hpay⟩ | ⟨-, hve⟩
      · exact InvarCover.acceptPay_message _ _ _ _ _ _ (bind_isSome hpay)
      · exact voteEntry_message _ _ _ _ _ (by rw [hve]; rfl)
    obtain ⟨msg, sigs, hme, hmv⟩ := hmsg
    have hntC : ∀ t, lC ≠ .timeout t := by
      intro t ht
      rw [hbC, ht] at hme
      simp [EnumeratedNetwork.transitionEvent] at hme
    have hntS := lstep_not_timeout hntC hLC hLS
    have hE : EnumeratedNetwork.transitionEvent crypto
        (InvarCover.chainTr wf crypto codec st tr (some q)).base =
        EnumeratedNetwork.transitionEvent crypto tr.base := by
      rw [hbC, htb]
      rcases hLC with rfl | ⟨rfl, -⟩
      · cases lC <;> rfl
      · rw [hbC] at hme
        simp [EnumeratedNetwork.transitionEvent] at hme
    have hmvu : AbstractChain.msgViewOf (chainPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto tr.base) = some u := by
      rw [← hE, hme]
      exact hmv
    have hv := hchq.1 node.first.first (honest_nodes1 (honest_nodes1 hn))
    have harm' := harm
    rw [hE] at harm'
    have hx := hv.2.2.2.2.2.2.1 cctx.toReads u p h0 harm'
    have hnowE : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).nowEnter = some (u, p) := by
      rw [hcc] at hx
      exact hx
    by_cases hu : u ≤ node.first.second.curView
    · exact Nat.le_trans hu hcv.1
    obtain ⟨w', p', he⟩ := entered_of_nowEnter wf codec _ q trctx.checkRequest hnowE (by rw [hcq]; exact Nat.lt_of_not_le hu)
    have hle : u ≤ w' := by
      rcases LiveCtxLinks.entered_arms wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest he with
        ⟨v, c, val, hy, hw⟩ | ⟨v, vp, pl, hy, hw⟩ | hnow
      · have hm := ((hv.1 cctx.toReads).2 v c val (by rw [hcc]; exact hy)).1
        rw [hmvu] at hm
        cases hm
        rw [hw]
        exact Nat.le_succ _
      · have hm := ((hv.2.2.2.2.1 cctx.toReads).2 v vp pl (by rw [hcc]; exact hy)).1
        rw [hmvu] at hm
        cases hm
        rw [hw]
        exact Nat.le_succ _
      · rw [hnowE] at hnow
        cases hnow
        exact Nat.le_refl _
    exact Nat.le_trans hle (hcv.2 _ lS hbS hntS w' p' he)

theorem entryBelowCur_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : EntryBelowCur st := by
  intro id node u hn he
  rw [(node_init hi hn).1] at he
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at he

theorem entryBelowCur_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hE : EntryBelowCur st) : EntryBelowCur (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' u hn' he
  obtain ⟨n, hn, hor⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rcases hor with rfl | ⟨e1, e2⟩
  · exact hE id n' u hn he
  · rw [e2]
    have hcv := (InvarCover.cs_nextNode_curView (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id n.first.second).1
    cases h0 : (n.first.first.views u).entry with
    | some x => exact Nat.le_trans (hE id n u hn (by rw [h0]; rfl)) hcv
    | none =>
      rw [e1] at he
      exact entry_le_next wf pcall0 crypto codec st tr qy hq hn h0 he

theorem entered_stored_value (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hEB : EntryBelowCur st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l)
    {w : View} {p : ViewProof} (he : ctx.entered () = some (w, p))
    (hlt : n.first.second.curView < w) :
    ((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id n.first.first).views w).entry = some p ∧
    (chainPC pcall0 codec).checkEntry (chainSt st).extra.priv w p = true ∧
    AbstractChain.CheckEntrySecure (chainPC pcall0 codec) (chainSt st) := by
  have h0 : (n.first.first.views w).entry = none := by
    cases h : (n.first.first.views w).entry with
    | none => rfl
    | some x => exact absurd (hEB id n w hn (by rw [h]; rfl)) (Nat.not_le_of_lt hlt)
  have hs := LiveCtxLinks.enteredStored_holds wf pcall0 crypto codec st tr qy id n ctx l w p
    hI hq hn hb he hlt
  obtain ⟨cctx, lC, hbC, hlt', -⟩ := chain_new_entry _ crypto _ _ id _ w h0 hs
  obtain ⟨p2, hp2⟩ := Option.isSome_iff_exists.mp hs
  have hfacts := LiveCommitHit.chain_step_facts wf pcall0 crypto codec st tr qy hI.1 hq.1 hq.2 hbC
    (honest_nodes1 (honest_nodes1 hn))
  have hp3 := hp2
  rw [LiveCtxLinks.chain_views_local _ crypto _ _ id _ w hbC hlt'] at hp3
  have hchk := LiveCommitHit.nvn_entry_checks _ crypto _ _ _ w _ hbC hfacts.1 h0 hp3
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hLC, ⟨lS, hbS, hLS⟩, hchq, hcsq⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hq.1 hn hbC
  rw [hb] at hbS
  obtain ⟨-, hctx, -⟩ := EnumeratedNetwork.Transition.local_.inj hbS
  subst hctx
  have hre : (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered = some (w, p) := he
  suffices hpp : p2 = p by
    subst hpp
    exact ⟨hp2, hchk, hfacts.2⟩
  rcases nvn_new_entry_arms _ crypto _ _ id cctx lC _ hbC w _ h0 hp3 with ⟨-, hie⟩ | harm
  · rw [hcc] at hie
    obtain ⟨-, hpe⟩ := EntryArms3.interruptEntry_pentry wf codec _ q trctx.checkRequest hie
    rw [readings_pentry, hre] at hpe
    cases hpe
    rfl
  · have hmsg : ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (InvarCover.chainTr wf crypto codec st tr (some q)).base = .message msg sigs ∧
        (chainPC pcall0 codec).msgView msg = some w := by
      rcases harm with ⟨-, hpay⟩ | ⟨-, hve⟩
      · exact InvarCover.acceptPay_message _ _ _ _ _ _ (bind_isSome hpay)
      · exact voteEntry_message _ _ _ _ _ (by rw [hve]; rfl)
    obtain ⟨msg, sigs, hme, hmv⟩ := hmsg
    have hE : EnumeratedNetwork.transitionEvent crypto
        (InvarCover.chainTr wf crypto codec st tr (some q)).base =
        EnumeratedNetwork.transitionEvent crypto tr.base := by
      rw [hbC, htb]
      rcases hLC with rfl | ⟨rfl, -⟩
      · cases lC <;> rfl
      · rw [hbC] at hme
        simp [EnumeratedNetwork.transitionEvent] at hme
    have hmvu : AbstractChain.msgViewOf (chainPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto tr.base) = some w := by
      rw [← hE, hme]
      exact hmv
    have hv := hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
    have harm' := harm
    rw [hE] at harm'
    have hx := hv.2.2.2.2.2.2.1 cctx.toReads w p2 h0 harm'
    have hnowE : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).nowEnter = some (w, p2) := by
      rw [hcc] at hx
      exact hx
    rcases LiveCtxLinks.entered_arms wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
        q trctx.checkRequest hre with ⟨v, c, val, hy, hw⟩ | ⟨v, vp, pl, hy, hw⟩ | hnow
    · have hm := ((hv.1 cctx.toReads).2 v c val (by rw [hcc]; exact hy)).1
      rw [hmvu] at hm
      cases hm
      exact absurd hw (Nat.succ_ne_self _).symm
    · have hm := ((hv.2.2.2.2.1 cctx.toReads).2 v vp pl (by rw [hcc]; exact hy)).1
      rw [hmvu] at hm
      cases hm
      exact absurd hw (Nat.succ_ne_self _).symm
    · rw [hnowE] at hnow
      cases hnow
      rfl

def CommitEntryHitAt (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) : Prop :=
  ∀ (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) id (n : Node) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : View) (p : ViewProof)
    (c : ValueCertificate),
    LiveRef.StepQueryValid pcall0 crypto codec st tr qy → HonestNode st.nodes id n →
    (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l →
    ctx.entered () = some (w, p) → n.first.second.curView < w →
    HotStuffBlock.decodeEntry p = some (.commit c) →
    CommitHit (nextState wf pcall0 crypto codec st tr qy) (w - 1)

theorem commitEntryHitAt_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hEB : EntryBelowCur st) :
    CommitEntryHitAt wf pcall0 crypto codec st := by
  intro tr qy id n ctx l w p c hq hn hb he hlt hdec
  obtain ⟨hst, hchk, hsec⟩ :=
    entered_stored_value wf pcall0 crypto codec st tr qy hI hEB hq hn hb he hlt
  have hj := hsec.1 w p hchk
  unfold AbstractChain.EntryJustified at hj
  rw [hdec] at hj
  obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hn
  obtain ⟨n0, hn0, e1, -, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  obtain rfl := HonestNode.unique hn0 hn
  have hw : w - 1 + 1 = w := Nat.sub_add_cancel hj.1
  refine ⟨id, n', hn', Or.inr ⟨p, ?_, c, hdec, hj.2.1⟩⟩
  rw [hw, e1]
  exact hst

theorem commitEntriesHit_next' (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hqv : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hH : CommitEntryHitAt wf pcall0 crypto codec st) (hI : CommitEntriesHit st) :
    CommitEntriesHit (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  have hk := ViewsHyps.commitHitKept_next wf pcall0 crypto codec st tr qy
  have hmono : ∀ W, cnt (CommitHit st) W ≤
      cnt (CommitHit (nextState wf pcall0 crypto codec st tr qy)) W :=
    fun W => cnt_mono_pred W (fun u _ h => hk u h)
  obtain ⟨n, hn, hor⟩ := FailureBound.honest_step wf pcall0 crypto codec st tr qy hn'
  have hb := hI id n hn
  rcases hor with he | ⟨ctx, l, w, p, hbase, hE, hlt, he⟩
  · unfold FailureBound.cvce at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rw [e1, e2]
    exact Nat.le_trans hb (hmono _)
  · unfold FailureBound.cvce at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rw [e1, e2]
    by_cases hc : ∃ c, HotStuffBlock.decodeEntry p = some (.commit c)
    · obtain ⟨c, hc⟩ := hc
      have hs : FailureBound.ceStep n.first.second.commitEntries p =
          n.first.second.commitEntries + 1 := by
        unfold FailureBound.ceStep; rw [hc]
      rw [hs]
      have hhit := hH tr qy id n ctx l w p c hqv hn hbase hE hlt hc
      have hw : w - 1 + 1 = w := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
      have h1 := cnt_hit _ _ hhit
      rw [hw] at h1
      have h2 := cnt_mono (CommitHit (nextState wf pcall0 crypto codec st tr qy))
        (Nat.le_sub_one_of_lt hlt)
      have h3 := hmono n.first.second.curView
      omega
    · rw [FailureBound.ceStep_of_not _ _ (fun c h => hc ⟨c, h⟩)]
      exact Nat.le_trans hb (Nat.le_trans (hmono _) (cnt_mono _ (Nat.le_of_lt hlt)))

def SendNoneByzLS (st : State P1 P2) : Prop :=
  ∀ u v, (Ex st).send u = some (v, none) → ¬ HonestLed st u

theorem hitHonestSend_of {st : State P1 P2} (hC : LiveCommitHit.CommitHitInv st)
    (hcp : LiveCommitted.CommittedPre st) (hsafe : ChainSafe (Ex st))
    (hps : LiveCommitSend.PrecommittedSend st) (hN : SendNoneByzLS st) : HitHonestSend st := by
  intro u hit hl
  have hc : (Ex st).committed u = true := LiveCommitHit.commitHitCommitted_of hC u hit
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsafe.2.2 u (Or.inr hc))
  obtain ⟨val, pf?, hsend, -⟩ := hps u (hcp u hc) b hb
  cases pf? with
  | none => exact absurd hl (hN u val hsend)
  | some pf => exact ⟨val, pf, hsend⟩

def ParamsHonest (st : State P1 P2) : Prop :=
  ∃ i node, i < nN st ∧ HonestNode st.nodes i node

theorem honestWindow_of_params {st : State P1 P2} (h : ParamsHonest st) : HonestWindow st :=
  honestWindow_of h

theorem timelyAt_holds (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hB : CommitEntriesHit st) (hf : CommitsFinite st) (hC : LiveCommitHit.CommitHitInv st)
    (hcp : LiveCommitted.CommittedPre st) (hsafe : ChainSafe (Ex st))
    (hps : LiveCommitSend.PrecommittedSend st) (hN : SendNoneByzLS st) (hP : ParamsHonest st)
    (hE : EntryBelowCur st) {w : View} (hw : wJ st ≤ w) :
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  timelyAt_of wf pcall0 crypto codec st tr qy hq hB hf (hitHonestSend_of hC hcp hsafe hps hN)
    (honestWindow_of_params hP) hE hw

theorem timelyAt_live (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hB : CommitEntriesHit st) (hf : CommitsFinite st) (hN : SendNoneByzLS st)
    (hP : ParamsHonest st) (hE : EntryBelowCur st) {w : View} (hw : wJ st ≤ w) :
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  timelyAt_holds wf pcall0 crypto codec st tr qy hq hB hf hI.2.1.1 hI.2.1.2.1 hI.1.1.1
    hI.2.1.2.2 hN hP hE hw

end TimelyFacts

end HotStuffLogServiceRestriction
