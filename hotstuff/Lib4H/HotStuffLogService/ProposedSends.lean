import Lib4H.HotStuffLogService.SrcGuardFacts
import Lib4H.HotStuffLogService.SendOriginStep
import Lib4H.HotStuffLogService.LiveCtxLinks
import Lib4H.HotStuffLogService.TimelyFacts
import Lib4H.HotStuffLogService.EntryArms2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ProposedSends

open MeasureV2 MeasureV3

variable {M CS P1 P2 Nonce : Type}

def ChainMsgViewExact (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ msg v x, codec.dec msg = some (.first (.first (v, x))) →
    (chainPC pcall0 codec).msgView msg = some v

theorem filter_some' {α : Type} (f : α → Bool) (o : Option α) (x : α)
    (h : o.filter f = some x) : o = some x ∧ f x = true := by
  cases o with
  | none => simp [Option.filter] at h
  | some y =>
    simp only [Option.filter] at h
    split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h

theorem codec1_dec (codec : Codec.Bytes (Message M CS CL)) {msg : Runtime.Message} {m}
    (h : codec.dec msg = some (.first m)) :
    (AbstractProtocol2Sum.codec1 codec).dec msg = some m := by
  show SumCodec2.decode1 codec.dec msg = _
  unfold SumCodec2.decode1
  rw [h]

theorem chainMsgViewExact_holds {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} (h : LiveRef.MsgViewExactC pcall0 codec) :
    ChainMsgViewExact pcall0 codec := by
  intro msg v x hm
  apply h msg (v, x)
  show SumCodec2.decode1 (SumCodec2.decode1 codec.dec) msg = _
  unfold SumCodec2.decode1
  rw [hm]

theorem transition1_msg_dec {NN M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {c : C1}
    {C : JoinProgram2Sum.X2 C1 C2} {cr src msg ps}
    (h : (AbstractProtocol2Sum.transition1 codec ctx0 st tr).base =
      .local_ d c (.message cr src msg ps))
    (htb : tr.base = .local_ d C (.message cr src msg ps)) :
    ∃ m, codec.dec msg = some (.first m) := by
  rcases tr with ⟨base, abs⟩
  simp only at htb
  subst htb
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.wrapTransition] at h
  rcases hdec : codec.dec msg with _ | m
  · split_ifs at h <;> simp [AbstractProtocol2Sum.lockstep1, hdec] at h
  · cases m with
    | first m => exact ⟨m, rfl⟩
    | second m => split_ifs at h <;> simp [AbstractProtocol2Sum.lockstep1, hdec] at h

theorem proposal_leads (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    {x : View × HotStuffBlock.Block × Option ValueCertificate × ViewProof × RClientsAPI.Key}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q chk).proposal = some x) :
    q.second.leads (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview = true := by
  simp only [HotStuffLogServiceImplementation.readings] at h ⊢
  split at h
  · cases h
  · split_ifs at h <;> first
      | exact ((Bool.and_eq_true _ _).mp ‹_›).1
      | simp at h

theorem pview_cases (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) (mv : Option View)
    (hc : ∀ w c, q.first.first.nowCommit
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads = some (w, c) →
      mv = some w)
    (hv : ∀ w c, q.first.first.nowViewChangeCertificate
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads = some (w, c) →
      mv = some w)
    (he : ∀ w p, q.first.first.nowEnterView
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads = some (w, p) →
      mv = some w) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview =
        q.first.second.curView () ∨
      (q.first.second.curView () < (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview ∧
        ∃ m, mv = some m ∧
          ((HotStuffLogServiceImplementation.readings wf codec evt q chk).pview = m + 1 ∨
           (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview = m)) := by
  rw [readings_pview]
  cases hE : (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered with
  | none => exact Or.inl rfl
  | some e =>
    obtain ⟨w, p⟩ := e
    right
    dsimp only
    simp only [HotStuffLogServiceImplementation.readings] at hE hc hv he
    rcases EntryArms2.orElse3_some _ _ _ _ hE with h1 | h1 | h1
    · obtain ⟨h2, hab⟩ := filter_some' _ _ _ h1
      obtain ⟨⟨u, c, val⟩, hy, hg⟩ := EntryArms2.map_some _ _ _ h2
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, -⟩ := hg
      exact ⟨of_decide_eq_true hab, u, hc u (c, val) hy, Or.inl rfl⟩
    · obtain ⟨h2, hab⟩ := filter_some' _ _ _ h1
      obtain ⟨⟨u, c, val⟩, hy, hg⟩ := EntryArms2.map_some _ _ _ h2
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, -⟩ := hg
      exact ⟨of_decide_eq_true hab, u, hv u (c, val) hy, Or.inl rfl⟩
    · obtain ⟨h2, hab⟩ := filter_some' _ _ _ h1
      exact ⟨of_decide_eq_true hab, w, he w p h2, Or.inr rfl⟩

theorem proposedSendsStep_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hMV : MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec))
    (hlink : ClientsMarks.LeaderLinked st)
    (hmv : LiveRef.MsgViewExactC pcall0 codec) :
    ClientsMarks.ProposedSendsStep wf pcall0 crypto codec st tr qy := by
  intro d n c l v o hn hbL hprop
  obtain ⟨q, trctx, l0, rfl, htb, hc, -, -, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr _ hq.1 hbL hn
  obtain ⟨C, l0', hb0, -⟩ := JoinStep.transition2_local _ _ _ _ hbL hn
  obtain ⟨trctx0, htb0⟩ := LogFacts.rTr_local wf crypto codec tr (some q) hb0
  rw [htb] at htb0
  obtain ⟨-, -, hl00⟩ := EnumeratedNetwork.Transition.local_.inj htb0
  subst hl00
  obtain ⟨l1, hb1, hL1⟩ := InvarCover.transition1_fwd codec _ st _ hb0 hn
  obtain ⟨lC, hbC, hLC1⟩ := InvarCover.transition1_fwd (AbstractProtocol2Sum.codec1 codec) _
    (AbstractProtocol2Sum.state1 st) (InvarCover.innerTr wf crypto codec st tr (some q)) hb1
    (honest_nodes1 hn)
  have hbC' : (InvarCover.chainTr wf crypto codec st tr (some q)).base =
      .local_ d C.first.first lC := hbC
  obtain ⟨q', trctx', l0'', hq', htb', hcc, hLC, ⟨lS, hbS, hLS⟩, hchq, hcsq⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hq.1 hn hbC'
  cases hq'
  rw [htb] at htb'
  obtain ⟨-, htc, hll⟩ := EnumeratedNetwork.Transition.local_.inj htb'
  subst htc hll
  have hpv : (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pview =
      match (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered with
      | some (v, _) => v
      | none => q.first.second.curView () := readings_pview wf codec _ q _
  generalize hr : HotStuffLogServiceImplementation.readings wf codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest = r at *
  have hrep : HotStuffLogServiceImplementation.takesEffect codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) r.pview r.nowEnter.isSome = true ∧
      ∃ b qc e k, r.proposal = some (v, b, qc, e, k) := by
    rw [hc] at hprop
    dsimp only [HotStuffLogServiceImplementation.context] at hprop
    rw [hr] at hprop
    split at hprop
    · rename_i hte
      obtain ⟨⟨v', b, qc, e, k⟩, hp, hg⟩ := EntryArms2.map_some _ _ _ hprop
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, -⟩ := hg
      exact ⟨hte, b, qc, e, k, hp⟩
    · cases hprop
  obtain ⟨hTE, b, qc, e, k, hp⟩ := hrep
  have hvp : v = r.pview := by
    have := InvarCover.proposal_pview wf codec _ q _ (hr ▸ hp)
    rw [hr] at this
    exact this
  have hcq : q.first.second.curView () = n.first.second.curView :=
    InvarCover.cs_curView_query (honest_nodes2 (honest_nodes1 hn)) hcsq
  have hntl : ∀ t, l0 ≠ .timeout t := by
    intro t ht
    rw [htb, ht] at hTE
    simp [EnumeratedNetwork.transitionEvent, HotStuffLogServiceImplementation.takesEffect] at hTE
  obtain ⟨hcomN, -, -, henterN, hvcN, -, -, -, -, hquietN, -⟩ :=
    hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
  have hpc := pview_cases wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
    trctx.checkRequest
    (AbstractChain.msgViewOf (chainPC pcall0 codec) (EnumeratedNetwork.transitionEvent crypto tr.base))
    (fun w c h => ((hcomN _).2 w c.1 c.2 h).1) (fun w c h => ((hvcN _).2 w c.1 c.2 h).1)
    (fun w p h => ((henterN _).2 w p h).1)
  rw [hr] at hpc
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [hvp, ← hcq]
    rcases hpc with h | ⟨h, -⟩
    · exact h.ge
    · exact h.le
  ·
    by_cases h0 : (Ex st).send v = none
    swap
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h0
      have hk := MeasureV2.sendsKept_next wf pcall0 crypto codec st tr (some q) v x hx
      intro hnone
      have hk' : (Ex (nextState wf pcall0 crypto codec st tr (some q))).send v = some x := hk
      rw [hnone] at hk'
      cases hk'
    have h0' : (chainSt st).extra.send v = none := h0
    have hnodes : (chainSt st).nodes[d]? = some (some n.first.first) :=
      honest_nodes1 (honest_nodes1 hn)
    have hbCJ : (JoinStep.chainTr wf crypto codec st tr (some q)).base =
        .local_ d C.first.first lC := hbC'
    have hlead : d = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length v := by
      have hL := proposal_leads wf codec _ q _ (hr ▸ hp)
      rw [hr, ← hvp, hcl.2.2.2.2.2.2.1] at hL
      have hL' := of_decide_eq_true hL
      unfold AbstractRClients.leaderOf at hL'
      rw [hlink, ClientsMarks.cl_length] at hL'
      exact hL'.symm
    have hcur : r.pview = q.first.second.curView () → v = C.first.first.curView () := by
      intro h
      rw [hcc, hvp]
      exact h
    have hHP : AbstractChain.HonestProposal (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr (some q)) v := by
      unfold AbstractChain.HonestProposal
      rw [hbCJ]
      refine ⟨hlead, ⟨_, hnodes⟩, ?_, ?_⟩
      · intro node hnode
        obtain ⟨-, -, -, henter, -, -, -, -, -, hquiet, -⟩ := hchq.1 node hnode
        have hint : AbstractChain.msgViewOf (chainPC pcall0 codec)
            (EnumeratedNetwork.transitionEvent crypto tr.base) = none →
            AbstractChain.SeesInterrupt (chainPC pcall0 codec) C.first.first
              (.interrupt : EnumeratedNetwork.LocalTransition Nonce) v := by
          intro hnone
          show v = C.first.first.curView ()
          apply hcur
          rcases hpc with h | ⟨-, m, hm, -⟩
          · exact h
          · rw [hnone] at hm; cases hm
        rcases hLC with hl | ⟨hl, cr, src, msg, ps, hl0⟩
        · subst hl
          cases lC with
          | timeout t => exact absurd rfl (hntl t)
          | interrupt =>
            left
            apply hint
            rw [htb]
            rfl
          | message cr src msg ps =>
            have hl1 : l1 = .message cr src msg ps := by
              rcases hLC1 with h | ⟨h, -⟩
              · exact h.symm
              · cases h
            subst hl1
            obtain ⟨m1, hm1⟩ := transition1_msg_dec _ _ _ _ hbC hb1
            obtain ⟨m2, hm2⟩ := transition1_msg_dec _ _ _ _ hb1 hb0
            have h12 := codec1_dec codec hm2
            rw [hm1] at h12
            cases h12
            rcases m1 with ⟨v', x⟩
            have hmsg := chainMsgViewExact_holds hmv msg v' x hm2
            have hev : AbstractChain.msgViewOf (chainPC pcall0 codec)
                (EnumeratedNetwork.transitionEvent crypto tr.base) = some v' := by
              rw [htb]; exact hmsg
            rw [htb] at hTE
            simp only [EnumeratedNetwork.transitionEvent,
              HotStuffLogServiceImplementation.takesEffect, hm2] at hTE
            by_cases hvv : v' = v
            · have hsome : r.nowEnter.isSome = true := by
                rw [← hvp, hvv] at hTE; simpa using hTE
              obtain ⟨⟨w, p⟩, hw⟩ := Option.isSome_iff_exists.mp hsome
              rw [← hr] at hw
              obtain ⟨hmw, -, harm⟩ := (henter (HotStuffLogServiceImplementation.readings wf codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).chainReads).2 w p hw
              rw [hev, Option.some.injEq] at hmw
              subst hmw
              subst hvv
              rcases harm with ⟨-, hpay⟩ | ⟨hentry, hve⟩
              · exfalso
                have hq2 := fun u sigs => hquiet v' u msg sigs hlead h0'
                rw [htb] at hpay
                simp [EnumeratedNetwork.transitionEvent, AbstractChain.acceptPay, hq2] at hpay
              · right
                refine ⟨by rw [hentry]; rfl, ?_⟩
                unfold AbstractChain.EntryVoteStep
                rw [htb] at hve
                have e : EnumeratedNetwork.transitionEvent crypto
                    (.local_ d C.first.first (.message cr src msg ps)) =
                    EnumeratedNetwork.transitionEvent crypto
                    (.local_ d trctx (.message cr src msg ps)) := rfl
                rw [e, hve]
                rfl
            · left
              simp only [AbstractChain.SeesInterrupt, hmsg]
              refine ⟨fun h => hvv h.symm, ?_⟩
              rcases hpc with h | ⟨-, m, hm, h1 | h2⟩
              · exact Or.inr (hcur h)
              · rw [hev, Option.some.injEq] at hm
                subst hm
                exact Or.inl (hvp.trans h1)
              · rw [hev, Option.some.injEq] at hm
                subst hm
                exact absurd (hvp.trans h2).symm hvv
        · subst hl hl0
          left
          apply hint
          rw [htb]
          cases hmw : (chainPC pcall0 codec).msgView msg with
          | none => exact hmw
          | some w =>
            have := EntryArms2.chain_l_eq wf pcall0 crypto codec st tr q hMV hn hbC' htb hmw
            cases this
      · rw [hcc]
        simp only [HotStuffLogServiceImplementation.context,
          HotStuffLogServiceImplementation.chainInterrupt, hr, hp]
    show (nextState wf pcall0 crypto codec st tr (some q)).extra.first.first.send v ≠ none
    rw [JoinStep.chain_extra_eq]
    unfold AbstractChain.nextBase
    rw [hbCJ]
    simp only [ifHonest, hnodes]
    show AbstractChain.nextSend (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr (some q)) v ≠ none
    unfold AbstractChain.nextSend
    rw [h0', hbCJ]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [ite_cond_eq_true _ _ (eq_true hHP), hcc]
    simp [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.chainInterrupt, hr, hp, AbstractChain.proposeSend]
  ·
    have hcv := InvarCover.cs_nextNode_curView (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr (some q)) d n.first.second
    have hntS := InvarChain.LStep.not_timeout hLS hntl
    rw [hvp, hpv]
    cases he : r.entered with
    | none => rw [hcq]; exact hcv.1
    | some vp =>
      obtain ⟨w, p⟩ := vp
      exact hcv.2 _ lS hbS hntS w p (by rw [← hr] at he; exact he)

theorem proposedSendsStep_of_live (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hlink : ClientsMarks.LeaderLinked st) :
    ClientsMarks.ProposedSendsStep wf pcall0 crypto codec st tr qy :=
  proposedSendsStep_holds wf pcall0 crypto codec st tr qy hq hI.1.2.2 hlink hI.2.2.2.2.2.2.1

theorem inflightSent_next_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hlink : ClientsMarks.LeaderLinked st)
    (h : ClientsMarks.InflightSent st) :
    ClientsMarks.InflightSent (nextState wf pcall0 crypto codec st tr qy) :=
  ClientsMarks.inflightSent_next wf pcall0 crypto codec st tr qy
    (proposedSendsStep_of_live wf pcall0 crypto codec st tr qy hI hq hlink) h

end ProposedSends

end HotStuffLogServiceRestriction
