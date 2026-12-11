import Lib4H.HotStuffLogService.LogFacts
import Lib4H.HotStuffLogService.InvarAuthStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CertifiedPreStep

open JoinStep InvarAuthStep

variable {M CS P1 P2 Nonce : Type}

theorem mem_checkedAt (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) (ast : HSLedgerLogService.State (Private P1 P2))
    (hastn : ast.nodes =
      ProofBuilder.semiInterpretNodes interpretNode codec st)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    {d : NodeID} {trctx : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : atr.base = .local_ d trctx l) {N : Node}
    (hN : HonestNode st.nodes d N) {p : ViewProof}
    {v : ProtocolDefinitions.Value}
    (h : trctx.checkRequest p () = some v) :
    (p, v) ∈ AbstractReplicatedLogService.checkedAt ast atr := by
  unfold AbstractReplicatedLogService.checkedAt
  rw [hb]
  have hH : ∃ node, HonestNode ast.nodes d node :=
    ⟨_, hastn ▸ honest_semiInterpret_of (refn := interpretNode) hN⟩
  simp only [hH, ↓reduceIte]
  exact h

theorem ctx_checked (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hT : TargetCtx st tr.base)
    {d : NodeID} {c : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {m : AbstractChain.Node} (hm : HonestNode (chainSt st).nodes d m) :
    ∃ trctx l0 N, tr.base = .local_ d trctx l0 ∧ HonestNode st.nodes d N ∧
      CtxReq (fun rq => ∀ p v,
        RClientsImplementation.unpackRequest rq = some (p, v) →
        trctx.checkRequest p () = some v) c := by
  have hm' : HonestNode (AbstractProtocol2Sum.nodes1
      (AbstractProtocol2Sum.nodes1 st.nodes)) d m := hm
  obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hm'
  obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    chainCtx_at wf pcall0 crypto codec st tr qy hqv h hN
  refine ⟨trctx, l0, N, htb, hN, ?_⟩
  subst hc
  have hR := chainReads_eq wf codec _ q trctx.checkRequest (clSt st) d
    N.first.second N.second hcs hcl
  have hvch := hT.vouched htb hN
  obtain ⟨hci, -, -, -, hev, -, hho⟩ := hinvE.1.2.2.2 d N hN
  refine ctxReq_of_interruptOk (chainPC pcall0 codec)
    st.extra.first.first.priv _ ?_ ?_
  · intro rq hr p' v' hun'
    have e : (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx).first.first.toReads =
        (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q
          trctx.checkRequest).chainReads := rfl
    rw [e, hR] at hr
    simp only [readsAt, HotStuffLogServiceImplementation.wrapCheck] at hr
    split at hr
    · rename_i p v hun
      rw [hun] at hun'
      cases hun'
      split_ifs at hr with hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1
      · cases hr
    · cases hr
  · exact s5_interruptOk wf codec pcall0 st _ q trctx.checkRequest N hm hch
      hcs hN hcl hci hev hho hvch (hinvE.2.1 d N hN)

theorem vouched_sub (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hT : TargetCtx st tr.base)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hastn : ast.nodes =
      ProofBuilder.semiInterpretNodes interpretNode codec st)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    (hatr : atr.base = tr.base) :
    vouchedOf (nextState wf pcall0 crypto codec st tr qy) ⊆
      vouchedOf st ∪ AbstractReplicatedLogService.checkedAt ast atr := by
  set W := vouchedOf st ∪ AbstractReplicatedLogService.checkedAt ast atr
    with hW
  let VQ : ViewProof → Prop := fun rq =>
    ∀ x, RClientsImplementation.unpackRequest rq = some x → x ∈ W
  have hctxQ : ∀ dest ctx l n,
      (chainTr wf crypto codec st tr qy).base = .local_ dest ctx l →
      HonestNode (chainSt st).nodes dest n → CtxReq VQ ctx := by
    intro dest ctx l n hb hn
    obtain ⟨trctx, l0, N, htb, hN, hc⟩ :=
      ctx_checked wf pcall0 crypto codec st tr qy hinvE hqv hT hb hn
    refine hc.mono (fun rq h x hx => ?_)
    rcases x with ⟨p, v⟩
    exact Or.inr (mem_checkedAt codec st ast hastn atr (hatr.trans htb) hN
      (h p v hx))
  have hbase := nextBase_req (Q := VQ) (chainPC pcall0 codec) crypto
    (chainSt st) (chainTr wf crypto codec st tr qy)
    (fun w b rq hs hr x hx =>
      Or.inl (Or.inr (Or.inr (Or.inl ⟨w, b, rq, hs, hr, hx⟩))))
    (fun w b rq hc hr x hx =>
      Or.inl (Or.inr (Or.inr (Or.inr ⟨w, b, rq, hc, hr, hx⟩))))
    hctxQ
  intro x hx
  rcases hx with ⟨h, node', hn', k, hk, rfl⟩ |
    ⟨h, node', w, b, rq, hn', hacc, hreq, hun⟩ |
    ⟨w, b, rq, hs, hreq, hun⟩ | ⟨w, b, rq, hc, hreq, hun⟩
  ·
    obtain ⟨n, hn, -, -, e3⟩ :=
      nextState_honest wf pcall0 crypto codec st tr qy hn'
    have hold : ∀ k, k ∈ n.second.held →
        ((n.second.held.get! k).2, (n.second.held.get! k).1) ∈ W :=
      fun k hk => Or.inl (Or.inl ⟨h, n, hn, k, hk, rfl⟩)
    have key : ∀ k, k ∈ node'.second.held →
        ((node'.second.held.get! k).2, (node'.second.held.get! k).1) ∈ W := by
      rw [e3]
      unfold AbstractRClients.nextNode
      rcases hb : (clTr wf crypto codec st tr qy).base with g | ⟨d, ctx, l⟩
      · exact hold
      simp only
      split_ifs with hd
      · subst hd
        refine nextNodeLocal_heldQ (fun k e => (e.2, e.1) ∈ W)
          _ crypto _ _ n.second hold ?_
        intro d' ctx' l' c hb' hoff hok _
        rw [hb] at hb'
        cases hb'
        obtain ⟨C, l0, hb0, hc0⟩ := transition2_local _ _ _ _ hb hn
        obtain ⟨q, trctx, _, htb, hC, -, -, -⟩ :=
          rTrCtx_at wf pcall0 crypto codec st tr qy hqv hb0 hn
        subst hc0; subst hC
        have hT' := hT
        rw [htb] at hT'
        obtain ⟨⟨-, -, hread, -, hinc, -⟩, -⟩ := hT' ⟨n, hn⟩
        have hpass : trctx.checkRequest c.proof () = some c.val := by
          rcases hoff with hi | ⟨p, hr⟩
          · have hi' : HotStuffLogServiceImplementation.incoming
                (EnumeratedNetwork.transitionEvent crypto tr.base) trctx () =
                some c := hi
            cases he : EnumeratedNetwork.transitionEvent crypto tr.base with
            | interrupt =>
              rw [he] at hi'
              exact (hinc c hi' hok).1
            | message _ _ => rw [he] at hi'; cases hi'
            | timeout _ => rw [he] at hi'; cases hi'
          · obtain ⟨hp, -, hiff⟩ := hread p c hr
            subst hp
            exact hiff.1 hok
        exact Or.inr (mem_checkedAt codec st ast hastn atr (hatr.trans htb)
          hn hpass)
      · exact hold
    exact key k hk
  ·
    obtain ⟨n, hn, e1, -, -⟩ :=
      nextState_honest wf pcall0 crypto codec st tr qy hn'
    rw [e1] at hacc
    exact nextNode_accepted_req (Q := VQ) (chainPC pcall0 codec) crypto
      (chainSt st) (chainTr wf crypto codec st tr qy) h n.first.first
      (fun w b rq ha hr x hx =>
        Or.inl (Or.inr (Or.inl ⟨h, n, w, b, rq, hn, ha, hr, hx⟩)))
      (fun ctx l hb => hctxQ h ctx l n.first.first hb
        (honest_nodes1 (honest_nodes1 hn)))
      w b rq hacc hreq x hun
  ·
    have hs' : ((AbstractChain.nextBase (chainPC pcall0 codec) crypto
        (chainSt st) (chainTr wf crypto codec st tr qy)).send w).bind
        (fun s => AbstractChain.blockOf s.1) = some b := by
      have := hs
      unfold sendBlock at this
      rw [chain_extra_eq] at this
      exact this
    exact hbase.1 w b rq hs' hreq x hun
  ·
    rw [chain_extra_eq] at hc
    exact hbase.2 w b rq hc hreq x hun

theorem log_vouched {P1 P2 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2) (hca : CertifiedAuthentic wf st.extra.first.first)
    {n : SeqNum} {v : ProtocolDefinitions.Value}
    (h : logOf reqValue st n = some (some v)) :
    ∃ p, (p, v) ∈ vouchedOf st := by
  unfold logOf at h
  split_ifs at h
  unfold decidedBlock at h
  split at h
  · rename_i hex
    obtain ⟨_, _, u, -, -, hcu, -, -⟩ := Classical.choose_spec hex
    simp only [Option.map_some, Option.some.injEq,
      HotStuffBlock.valueOf] at h
    cases hrq : (Classical.choose hex).request with
    | none => rw [hrq] at h; cases h
    | some rq =>
      rw [hrq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨p, v0, hun, -⟩ := hca.1 u _ rq hcu hrq
      have hv : reqValue rq = v0 := by
        simp only [reqValue, RClientsImplementation.valueOfRequest, hun]
      refine ⟨p, Or.inr (Or.inr (Or.inr ⟨u, _, rq, hcu, hrq, ?_⟩))⟩
      rw [hun, ← h, hv]
  · cases h

theorem vouchedVals_sub (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    (hsub : vouchedOf (nextState wf pcall0 crypto codec st tr qy) ⊆
      vouchedOf st ∪ AbstractReplicatedLogService.checkedAt ast atr)
    (hca : CertifiedAuthentic wf
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first)
    (hnb : AbstractReplicatedLogService.ContextStep ast atr) :
    vouchedValsOf (nextState wf pcall0 crypto codec st tr qy) ⊆
      vouchedValsOf st ∪ AbstractReplicatedLogService.checkedValsAt ast atr
      := by
  intro v hv
  have hp : ∃ p, (p, v) ∈ vouchedOf
      (nextState wf pcall0 crypto codec st tr qy) := by
    rcases hv with hp | ⟨n, hn⟩
    · exact hp
    · exact log_vouched wf _ hca hn
  obtain ⟨p, hp⟩ := hp
  rcases hsub hp with hold | hck
  · exact Or.inl (Or.inl ⟨p, hold⟩)
  · right
    unfold AbstractReplicatedLogService.checkedAt at hck
    unfold AbstractReplicatedLogService.checkedValsAt
    unfold AbstractReplicatedLogService.ContextStep at hnb
    rcases hb : atr.base with g | ⟨d, ctx, l⟩
    · rw [hb] at hck; exact hck
    rw [hb] at hck hnb
    simp only at hck hnb ⊢
    split_ifs at hck ⊢ with hH
    · have hc : ctx.checkRequest p () = some v := hck
      refine ⟨p, ?_⟩
      unfold AbstractReplicatedLogService.batchCheck
      rw [((hnb hH).1.2.2.2.2.2 p v hc).1]
      simpa using hc
    · exact hck

end CertifiedPreStep

end HotStuffLogServiceRestriction
