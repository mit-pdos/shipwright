import Lib4H.HotStuffLogService.FirstEntry
import Lib4H.HotStuffLogService.LiveCurEntered
import Lib4H.HotStuffLogService.NodeCond

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace FirstEntry2

open LiveRef Measure MeasureV2

variable {M CS P1 P2 Nonce : Type}

def IssuedEntered (st : State P1 P2) : Prop :=
  FirstEntry.SomeHeldEntered st

theorem issuedEntered_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : IssuedEntered st :=
  FirstEntry.someHeldEntered_init hi

theorem readings_none (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL)) (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hc : ∀ x, q.first.first.nowCommit
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads ≠ some x)
    (hv : ∀ x, q.first.first.nowViewChangeCertificate
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads ≠ some x)
    (he : ∀ x, q.first.first.nowEnterView
      (HotStuffLogServiceImplementation.readings wf codec evt q chk).chainReads ≠ some x) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview =
        q.first.second.curView () ∧
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry =
        q.first.second.entryProof (q.first.second.curView ()) := by
  simp only [HotStuffLogServiceImplementation.readings] at hc hv he ⊢
  generalize q.first.first.nowCommit _ = C at hc ⊢
  generalize q.first.first.nowViewChangeCertificate _ = V at hv ⊢
  generalize q.first.first.nowEnterView _ = E at he ⊢
  rcases C with _ | x
  · rcases V with _ | y
    · rcases E with _ | z
      · simp [Option.filter]
      · exact absurd rfl (he z)
    · exact absurd rfl (hv y)
  · exact absurd rfl (hc x)

theorem relayOf_second (codec : Codec.Bytes (Message M CS CL)) {msg : Runtime.Message}
    {p : ViewProof} (h : AbstractRClients.relayOf (clCodec codec) msg = some p) :
    ∃ m, codec.dec msg = some (.second m) := by
  revert h
  simp only [AbstractRClients.relayOf, clCodec, AbstractProtocol2Sum.codec2,
    AbstractProtocol2Sum.decode2, SumCodec2.decode2]
  cases hd : codec.dec msg with
  | none => simp
  | some u =>
    cases u with
    | first a => simp
    | second b => intro _; exact ⟨b, rfl⟩

theorem transition1_not_first {NN M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {C : JoinProgram2Sum.X2 C1 C2}
    {cr src msg ps}
    (htb : tr.base = .local_ d C (.message cr src msg ps))
    (hm : ∀ m, codec.dec msg ≠ some (.first m))
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    (AbstractProtocol2Sum.transition1 codec ctx0 st tr).base = .local_ d C.first .interrupt := by
  rcases tr with ⟨base, abs⟩
  simp only at htb
  subst htb
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.wrapTransition]
  rw [if_pos ⟨HonestNode.lt hn, HonestNode.isSome hn⟩]
  simp only [AbstractProtocol2Sum.lockstep1]

theorem firstAdmitEnters_holds (wf : Runtime.Message → Bool) :
    FirstEntry.FirstAdmitEnters (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy hI hq h0 hs
  obtain ⟨id, n', k, hn', hk'⟩ := hs
  obtain ⟨n, hn, e1, -, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hk0 : ∀ k, k ∉ n.second.held := fun k hk => h0 ⟨id, n, k, hn, hk⟩
  obtain ⟨c, l', hT, hcl'⟩ : ∃ c l', (JoinStep.clTr wf crypto codec st tr qy).base = .local_ id c l' ∧
      n'.second = AbstractRClients.nextNodeLocal (clPC pcall0 codec) crypto (clSt st)
        (JoinStep.clTr wf crypto codec st tr qy) n.second := by
    rw [e3] at hk'
    revert hk'
    unfold AbstractRClients.nextNode
    split
    · rename_i d c l hb
      split_ifs with hid
      · subst hid
        intro _
        exact ⟨c, l, hb, by rw [e3]; simp only [AbstractRClients.nextNode, hb, ite_true]⟩
      · intro hk; exact absurd hk (hk0 k)
    · intro hk; exact absurd hk (hk0 k)
  obtain ⟨C, l0, hb0, hcC, hl⟩ := InvarChain.transition2_ctx codec _ st _ hT hn
  obtain ⟨q, trctx, hqy, htb, hC, hch, -, hcl⟩ :=
    JoinStep.rTrCtx_at wf pcall0 crypto codec st tr qy hq.1 hb0 hn
  subst hqy
  have hrel : ∀ msg, (clPC pcall0 codec).relay msg =
      AbstractRClients.relayOf (clCodec codec) msg := by
    have hQ := hq.1.2 q rfl
    rw [htb] at hQ
    have h3 : AbstractRClients.QueryValid (clPC pcall0 codec)
        (clCodec codec) (clSt st) id q.second := hQ.2
    unfold AbstractRClients.QueryValid at h3
    have hh : HonestNode (clSt st).nodes id n.second := honest_nodes2 hn
    rw [ifHonest_of_honestNode hh] at h3
    exact h3.2
  have hcs : AbstractChainState.QueryValid (csSt st) id
      (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second := by
    have hQ := hq.1.2 q rfl
    rw [htb] at hQ
    have h2 := hQ.1.2
    rw [← htb] at h2
    exact h2
  subst hcC
  subst hC
  have hnt : ∀ t, l' ≠ .timeout t := by
    rintro t rfl
    rw [hcl', NodeStep.rc_timeout _ crypto _ _ _ hT] at hk'
    exact hk0 k hk'
  have hAC := hcl.2.2.2.2.2.2.2.1
  have hHA := hcl.2.2.2.2.2.2.2.2
  obtain ⟨x, hx, -⟩ : ∃ x, AbstractRClients.offered (clPC pcall0 codec)
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.clTr wf crypto codec st tr (some q)).base) =
        some x ∧ True := by
    have := (NodeStep.rc_held (clPC pcall0 codec) crypto (clSt st)
      (JoinStep.clTr wf crypto codec st tr (some q)) n.second hT hnt hAC hHA k).1 (hcl' ▸ hk')
    rcases this with ⟨hk, -⟩ | ⟨x, hx, -, -⟩
    · exact absurd hk (hk0 k)
    · exact ⟨x, hx, trivial⟩
  rw [hT] at hx
  have hMV := hI.1.2.2
  obtain ⟨hnv, hbC⟩ : AbstractChain.msgViewOf (chainPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto tr.base) = none ∧
      (JoinStep.chainTr wf crypto codec st tr (some q)).base = .local_ id (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first .interrupt := by
    have hin : ∀ {cr src msg ps}, l0 = .message cr src msg ps →
        (∀ m, codec.dec msg ≠ some (.first m)) →
        AbstractChain.msgViewOf (chainPC pcall0 codec)
            (EnumeratedNetwork.transitionEvent crypto tr.base) = none ∧
          (JoinStep.chainTr wf crypto codec st tr (some q)).base =
            .local_ id (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first .interrupt := by
      intro cr src msg ps hl0 hm
      subst hl0
      refine ⟨?_, ?_⟩
      · rw [htb]
        show (chainPC pcall0 codec).msgView msg = none
        cases hv : (chainPC pcall0 codec).msgView msg with
        | none => rfl
        | some w =>
          obtain ⟨m, hm'⟩ := hMV msg w hv
          obtain ⟨-, m', h0'⟩ := decode_first codec hm'
          exact absurd h0' (hm m')
      · have h1 := transition1_not_first codec
          (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0 st _ hb0 hm
          hn
        obtain ⟨lC, hbC, hlC⟩ := InvarCover.transition1_fwd (AbstractProtocol2Sum.codec1 codec) _
          (AbstractProtocol2Sum.state1 st) _ h1 (honest_nodes1 hn)
        have : lC = .interrupt := by
          rcases hlC with h | ⟨h, -⟩ <;> exact h
        subst this
        exact hbC
    rcases hl with rfl | ⟨rfl, cr, src, msg, ps, rfl⟩
    · cases l' with
      | timeout t => exact absurd rfl (hnt t)
      | interrupt =>
        refine ⟨by rw [htb]; rfl, ?_⟩
        obtain ⟨l1, hb1, hl1⟩ := InvarCover.transition1_fwd codec _ st _ hb0 hn
        have : l1 = .interrupt := by rcases hl1 with h | ⟨h, -⟩ <;> exact h
        subst this
        obtain ⟨lC, hbC, hlC⟩ := InvarCover.transition1_fwd (AbstractProtocol2Sum.codec1 codec) _
          (AbstractProtocol2Sum.state1 st) _ hb1 (honest_nodes1 hn)
        have : lC = .interrupt := by rcases hlC with h | ⟨h, -⟩ <;> exact h
        subst this
        exact hbC
      | message cr src msg ps =>
        have hp : ∃ p, (clPC pcall0 codec).relay msg = some p := by
          simp only [AbstractRClients.offered, EnumeratedNetwork.transitionEvent] at hx
          revert hx
          cases (clPC pcall0 codec).relay msg with
          | none => simp
          | some p => intro _; exact ⟨p, rfl⟩
        obtain ⟨p, hp⟩ := hp
        rw [hrel] at hp
        obtain ⟨m2, hm2⟩ := relayOf_second codec hp
        exact hin rfl fun m h => by rw [hm2] at h; cases h
    ·
      exfalso
      rw [htb] at hx
      simp [AbstractRClients.offered, EnumeratedNetwork.transitionEvent,
        HotStuffLogServiceImplementation.context, HotStuffLogServiceImplementation.incoming]
        at hx
  obtain ⟨hcom, -, -, hen, hvc, -⟩ := hch.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
  obtain ⟨hpv, hpe⟩ := readings_none wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
    trctx.checkRequest
    (fun ⟨v, c, val⟩ h => by
      have := ((hcom _).2 v c val h).1; rw [hnv] at this; cases this)
    (fun ⟨v, p, pl⟩ h => by
      have := ((hvc _).2 v p pl h).1; rw [hnv] at this; cases this)
    (fun ⟨v, p⟩ h => by
      have := ((hen _).2 v p h).1; rw [hnv] at this; cases this)
  have hent : (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pentry.isSome =
        true := by
    rw [hpe]; exact LiveCurEntered.cs_entryProof_cur (honest_nodes2 (honest_nodes1 hn)) hcs
  have hie := LiveGap.interruptEntry_pview wf codec _ q trctx.checkRequest hent
  rw [hpv] at hie
  refine ⟨q.first.second.curView (), id, n', hn', ?_⟩
  rw [e1]
  have hlt : id < (chainSt st).nodes.length := HonestNode.lt (honest_nodes1 (honest_nodes1 hn))
  simp only [AbstractChain.nextNode, hbC, true_and, if_pos hlt, AbstractChain.nextNodeLocal]
  exact LiveInvarNoGap.nvn_entry_of_interrupt _ crypto _ _ _ _ _ hbC rfl hie

theorem issuedEntered_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (h : IssuedEntered st) :
    IssuedEntered (nextState wf pcall0 crypto codec st tr qy) :=
  FirstEntry.someHeldEntered_next wf (firstAdmitEnters_holds wf) pcall0 crypto codec st tr qy
    hI hq h

end FirstEntry2

end HotStuffLogServiceRestriction
