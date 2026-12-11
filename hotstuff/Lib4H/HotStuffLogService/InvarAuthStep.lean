import Lib4H.HotStuffLogService.JoinStep
import Lib4H.HotStuffLogService.InvarAuth
import Lib4H.HotStuffLogService.Query
import Lib4H.HotStuffLogService.InvarEntry
import Lib4H.Chain.Invar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace InvarAuthStep

open JoinStep

variable {M CS P1 P2 Nonce : Type}

theorem decidedUnique_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) :
    let ch' := (nextState wf pcall0 crypto codec st tr qy).extra.first.first
    ChainSafe ch' ∧ ∀ n b b', DecidedBlock ch' n b → DecidedBlock ch' n b' →
      b = b' := by
  intro ch'
  have hs : ChainSafe ch' := by
    show ChainSafe (nextState wf pcall0 crypto codec st tr qy).extra.first.first
    rw [chain_extra_eq]
    exact AbstractChain.chainInv_nextBase _ crypto _ _ hinv.1
  exact ⟨hs, decided_unique hs⟩

def TargetCtx {P1 P2 Nonce : Type} (st : State P1 P2)
    (base : EnumeratedNetwork.Transition ReplicatedLogServiceAPI.Context
      Nonce) : Prop :=
  match base with
  | .local_ dest ctx l =>
    (∃ node : Node, HonestNode st.nodes dest node) →
      ((∀ p v, (p, v) ∈ vouchedOf st → ctx.checkRequest p () = some v) ∧
      (∀ x, x ∈ vouchedValsOf st →
        ∃ P, AbstractReplicatedLogService.batchCheck ctx.checkRequest P =
          some x) ∧
      (∀ p c, ctx.readRequest p = some c →
        c.proof = p ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key ∧
        (c.ok () = true ↔ ctx.checkRequest p () = some c.val)) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ∃ c, ctx.readRequest p = some c ∧ c.val = v) ∧
      (∀ c, ctx.incoming () = some c → c.ok () = true →
        ctx.checkRequest c.proof () = some c.val ∧
          ReplicatedLogServiceAPI.keyOfVal c.val = c.key) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ClientValueCodec.isBatch p = false ∧
          ClientValueCodec.isBatch v = false)) ∧
      (match l with
       | .message _ _ _ _ => ctx.incoming () = none
       | _ => True)
  | .global _ => True

theorem targetCtx_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    (h : AbstractReplicatedLogService.ContextStep
      (ProofBuilder.semiInterpretStateExtra codec
        (refinement wf pcall0 params crypto).refst
        (refinement wf pcall0 params crypto).refn st) atr) :
    TargetCtx st atr.base := by
  unfold AbstractReplicatedLogService.ContextStep at h
  unfold TargetCtx
  rcases hb : atr.base with g | ⟨d, c, l⟩
  · trivial
  rw [hb] at h
  rintro ⟨N, hN⟩
  exact h ⟨_, honest_semiInterpret_of hN⟩

theorem TargetCtx.vouched {P1 P2 Nonce : Type} {st : State P1 P2}
    {base : EnumeratedNetwork.Transition ReplicatedLogServiceAPI.Context Nonce}
    (hT : TargetCtx st base) {d : NodeID}
    {c : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : base = .local_ d c l) {N : Node} (hN : HonestNode st.nodes d N) :
    ∀ p v, (p, v) ∈ vouchedOf st → c.checkRequest p () = some v := by
  subst hb; exact (hT ⟨N, hN⟩).1.1

theorem TargetCtx.nonBatch {P1 P2 Nonce : Type} {st : State P1 P2}
    {base : EnumeratedNetwork.Transition ReplicatedLogServiceAPI.Context Nonce}
    (hT : TargetCtx st base) {d : NodeID}
    {c : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : base = .local_ d c l) {N : Node} (hN : HonestNode st.nodes d N) :
    ∀ p v, c.checkRequest p () = some v →
      ClientValueCodec.isBatch p = false ∧
        ClientValueCodec.isBatch v = false := by
  subst hb; exact (hT ⟨N, hN⟩).1.2.2.2.2.2

theorem entered_checks (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL))
    (pcall0 : PrePrivateCall M CS CL P1 P2) (st : State P1 P2)
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (N : Node) {d : NodeID}
    (hhon : HonestNode (chainSt st).nodes d N.first.first)
    (hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d evt
      q.first.first) :
    ∀ v p, (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).entered = some (v, p) →
      (chainPC pcall0 codec).checkEntry st.extra.first.first.priv v p = true := by
  obtain ⟨hnode, -, -, -, -, hces⟩ := hch
  obtain ⟨hcm, -, -, hen, hvc, -⟩ := hnode N.first.first hhon
  let chpc := chainPC pcall0 codec
  let priv := st.extra.first.first.priv
  let r := HotStuffLogServiceImplementation.readings wf codec evt q chk
  let R := r.chainReads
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

theorem ctx_auth (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base)
    {d : NodeID} {c : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {m : AbstractChain.Node} (hm : HonestNode (chainSt st).nodes d m) :
    CtxReq (RequestOk wf) c := by
  have hm' : HonestNode (AbstractProtocol2Sum.nodes1
      (AbstractProtocol2Sum.nodes1 st.nodes)) d m := hm
  obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hm'
  obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    chainCtx_at wf pcall0 crypto codec st tr qy hqv h hN
  subst hc
  have hR := chainReads_eq wf codec _ q trctx.checkRequest (clSt st) d
    N.first.second N.second hcs hcl
  have hvch := hT.vouched htb hN
  have hnb := hT.nonBatch htb hN
  obtain ⟨hci, -, -, -, hev, -, hho⟩ := hinvE.1.2.2.2 d N hN
  refine ctxReq_of_interruptOk (chainPC pcall0 codec)
    st.extra.first.first.priv _ ?_ ?_
  · intro rq hr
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
      split_ifs at hr with hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hk, hw⟩ := hok
        exact ⟨p, v, hun, hw, hnb p v hk⟩
      · cases hr
    · cases hr
  · exact s5_interruptOk wf codec pcall0 st _ q trctx.checkRequest N hm hch
      hcs hN hcl hci hev hho hvch (hinvE.2.1 d N hN)

theorem requestsVerify_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id
      node') :
    RequestsVerify wf
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first node' := by
  obtain ⟨n, hn, e1, -, -⟩ :=
    nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [chain_extra_eq]
  exact requestsVerify_step wf (chainPC pcall0 codec) crypto
    (chainSt st) (chainTr wf crypto codec st tr qy) id n node'
    (honest_nodes1 (honest_nodes1 hn)) e1 (hinvE.1.2.2.2 id n hn).2.2.2.1
    hinvE.1.2.2.1.1
    (fun _ _ _ _ hb hm => ctx_auth wf pcall0 crypto codec st tr qy hinvE hqv
      hT hb hm)

theorem certifiedAuthentic_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base) :
    CertifiedAuthentic wf
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first := by
  rw [chain_extra_eq]
  exact certifiedAuthentic_step wf (chainPC pcall0 codec) crypto (chainSt st)
    (chainTr wf crypto codec st tr qy) hinvE.1.2.2.1
    (fun _ _ _ _ hb hm => ctx_auth wf pcall0 crypto codec st tr qy hinvE hqv
      hT hb hm)

def HeldSub (n' n : AbstractRClients.Node) : Prop :=
  ∀ k, k ∈ n'.held → k ∈ n.held ∧ n'.held.get? k = n.held.get? k

theorem HeldSub.refl (n : AbstractRClients.Node) : HeldSub n n :=
  fun _ hk => ⟨hk, rfl⟩

theorem HeldSub.trans {a b c : AbstractRClients.Node} (h1 : HeldSub a b)
    (h2 : HeldSub b c) : HeldSub a c := fun k hk =>
  let ⟨hb, e1⟩ := h1 k hk
  let ⟨hc, e2⟩ := h2 k hb
  ⟨hc, e1.trans e2⟩

theorem releaseKey_heldSub (n : AbstractRClients.Node) (key : RClientsAPI.Key) :
    HeldSub (AbstractRClients.releaseKey n key) n := by
  unfold AbstractRClients.releaseKey
  by_cases h : key ∈ n.held
  · simp only [h, ↓reduceIte]
    intro k hk
    simp only [Dafny.Map.mem_erase] at hk
    exact ⟨hk.2, Dafny.Map.get?_erase_of_ne _ _ _ hk.1⟩
  · simp only [h, ↓reduceIte]; exact HeldSub.refl n

theorem release_heldSub (n : AbstractRClients.Node) (keys : List RClientsAPI.Key) :
    HeldSub (AbstractRClients.release n keys) n := by
  unfold AbstractRClients.release
  induction keys generalizing n with
  | nil => exact HeldSub.refl n
  | cons k ks ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (releaseKey_heldSub n k)

theorem unflightDecided_held (n : AbstractRClients.Node)
    (d : Option (Nat × Option RClientsAPI.Key)) :
    (AbstractRClients.unflightDecided n d).held = n.held := by
  unfold AbstractRClients.unflightDecided
  split <;> rfl

theorem mark_held (n : AbstractRClients.Node)
    (p : Option (View × Option RClientsAPI.Key)) :
    (AbstractRClients.mark n p).held = n.held := by
  rcases p with _ | ⟨v, _ | key⟩
  · rfl
  · rfl
  · simp only [AbstractRClients.mark]
    split_ifs <;> rfl

theorem offered_cases (pcall : AbstractRClients.PrivateCall)
    (ctx : RClientsAPI.Context) (evt : Event) {c : CoreAPI.Candidate}
    (h : AbstractRClients.offered pcall ctx evt = some c) :
    ctx.incoming () = some c ∨ ∃ p, ctx.readRequest p = some c := by
  unfold AbstractRClients.offered at h
  split at h
  · exact Or.inl h
  · split at h
    · exact Or.inr ⟨_, h⟩
    · cases h
  · cases h

theorem nextNodeLocal_heldQ {Nonce : Type}
    (Q : RClientsAPI.Key → ProtocolDefinitions.Value × ViewProof → Prop)
    (pcall : AbstractRClients.PrivateCall) (crypto : Cryptosystem Nonce)
    (st : AbstractRClients.State) (tr : AbstractRClients.Transition Nonce)
    (n : AbstractRClients.Node)
    (hold : ∀ k, k ∈ n.held → Q k (n.held.get! k))
    (hadm : ∀ d ctx l c, tr.base = .local_ d ctx l →
      (ctx.incoming () = some c ∨ ∃ p, ctx.readRequest p = some c) →
      c.ok () = true →
      ctx.wellformed (ClientValueCodec.decode c.val).pay = true →
      Q c.key (c.val, c.proof)) :
    ∀ k, k ∈ (AbstractRClients.nextNodeLocal pcall crypto st tr n).held →
      Q k ((AbstractRClients.nextNodeLocal pcall crypto st tr n).held.get! k)
      := by
  unfold AbstractRClients.nextNodeLocal
  rcases hb : tr.base with g | ⟨d, ctx, l⟩
  · exact hold
  simp only
  split
  · exact hold
  · intro k hk
    simp only [mark_held] at hk ⊢
    generalize hn1 : AbstractRClients.release n _ = n1 at hk ⊢
    have hs1 : HeldSub n1 n := hn1 ▸ release_heldSub n _
    have hn2 := unflightDecided_held n1 (ctx.decided ())
    generalize AbstractRClients.unflightDecided n1 (ctx.decided ()) = n2
      at hk hn2 ⊢
    have hold2 : ∀ k, k ∈ n2.held → Q k (n2.held.get! k) := by
      intro k hk
      rw [hn2] at hk ⊢
      obtain ⟨hk', e⟩ := hs1 k hk
      simp only [Dafny.Map.get!, e]
      exact hold k hk'
    unfold AbstractRClients.admit_ at hk ⊢
    split_ifs at hk ⊢ with hA
    · split at hk
      · rename_i c hc
        simp only at hk ⊢
        simp only [Dafny.Map.mem_insert] at hk
        by_cases e : k = c.key
        · subst e
          simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
          rw [hc] at hA
          obtain ⟨-, -, -, hw, -, -, hok⟩ := hA
          exact hadm d ctx _ c hb
            (offered_cases pcall ctx _ hc) hok hw
        · have hk' : k ∈ n2.held := hk.resolve_left e
          simp only [Dafny.Map.get!,
            Dafny.Map.get?_insert_of_ne _ _ _ _ e]
          exact hold2 k hk'
      · exact hold2 k hk
    · exact hold2 k hk

theorem heldOk_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id
      node') :
    HeldOk wf node' := by
  obtain ⟨n, hn, -, -, e3⟩ :=
    nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hold := (hinv.2.2.2 id n hn).2.2.2.2.2.2
  unfold HeldOk
  rw [e3]
  unfold AbstractRClients.nextNode
  rcases hb : (clTr wf crypto codec st tr qy).base with g | ⟨d, ctx, l⟩
  · exact hold
  simp only
  split_ifs with hd
  · subst hd
    refine nextNodeLocal_heldQ (fun k e =>
        ReplicatedLogServiceAPI.keyOfVal e.1 = k ∧
        ClientValueCodec.isBatch e.2 = false ∧
        ClientValueCodec.isBatch e.1 = false ∧
        wf (ClientValueCodec.decode e.1).pay = true)
      _ crypto _ _ n.second hold ?_
    intro d' ctx' l' c hb' hoff hok hw
    rw [hb] at hb'
    cases hb'
    obtain ⟨C, l0, hb0, hc0⟩ := transition2_local _ _ _ _ hb hn
    obtain ⟨q, trctx, _, htb, hC, -, -, -⟩ :=
      rTrCtx_at wf pcall0 crypto codec st tr qy hqv hb0 hn
    subst hc0; subst hC
    have hT' := hT
    rw [htb] at hT'
    obtain ⟨⟨-, -, hread, -, hinc, hnb⟩, -⟩ := hT' ⟨n, hn⟩
    have hpass : trctx.checkRequest c.proof () = some c.val ∧
        ReplicatedLogServiceAPI.keyOfVal c.val = c.key := by
      rcases hoff with hi | ⟨p, hr⟩
      · have hi' : HotStuffLogServiceImplementation.incoming
            (EnumeratedNetwork.transitionEvent crypto tr.base) trctx () =
            some c := hi
        cases he : EnumeratedNetwork.transitionEvent crypto tr.base with
        | interrupt =>
          rw [he] at hi'
          exact hinc c hi' hok
        | message _ _ => rw [he] at hi'; cases hi'
        | timeout _ => rw [he] at hi'; cases hi'
      · obtain ⟨hp, hk, hiff⟩ := hread p c hr
        subst hp
        exact ⟨hiff.1 hok, hk⟩
    obtain ⟨hb1, hb2⟩ := hnb _ _ hpass.1
    exact ⟨hpass.2, hb1, hb2, hw⟩
  · exact hold

theorem entryVerifies_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    EntryVerifies (chainPC pcall0 codec)
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first node' := by
  obtain ⟨n, hn, -, e2, -⟩ := nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hmono : AbstractChain.CheckMonotonic (chainPC pcall0 codec)
      st.extra.first.first.priv
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first.priv := by
    rw [chain_extra_eq]
    exact checkMonotonic_nextBase (chainPC pcall0 codec) crypto (chainSt st) _
  refine entryVerifies_step (chainPC pcall0 codec) (csPC pcall0 codec) crypto
    (csSt st) (csTr wf crypto codec st tr qy) st.extra.first.first _ hmono id n
    node' e2 (hinv.2.2.2 id n hn).2.2.2.2.1 ?_
  intro ctx l hb w p he _
  obtain ⟨q, trctx, l0, _, _, hc, hch, _, _⟩ :=
    csCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
  subst hc
  exact entered_checks wf codec pcall0 st _ q trctx.checkRequest n
    (honest_nodes1 (honest_nodes1 hn)) hch w p he

theorem frontierDecided_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    ∀ k, k < node'.first.second.frontier →
      (decidedBlock (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        k).isSome = true := by
  obtain ⟨n, hn, -, e2, -⟩ := nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hnv := hinv.2.2.2 id n hn
  rw [chain_extra_eq]
  obtain ⟨hcert, hcom⟩ := nextBase_grows (chainPC pcall0 codec) crypto
    (chainSt st) (chainTr wf crypto codec st tr qy)
  refine frontierDecided_step hcert hcom n.first.second.frontier _
    hnv.2.2.2.2.2.1.1 ?_
  rw [e2]
  unfold AbstractChainState.nextNode
  cases hb : (csTr wf crypto codec st tr qy).base with
  | global g => exact Or.inl rfl
  | local_ dest ctx l =>
    simp only
    by_cases hd : id = dest
    · rw [if_pos hd]
      subst hd
      rw [AbstractChainState.nextNodeLocal_frontier _ crypto _ _ _ id ctx l hb]
      cases hrun : ctx.runs () with
      | false => left; simp
      | true =>
        cases hnd : AbstractChainState.nowDecided n.first.second
            (EnumeratedNetwork.transitionEvent crypto
              (csTr wf crypto codec st tr qy).base) (ctx.committed ()) with
        | none => left; simp
        | some kb =>
          obtain ⟨k, b⟩ := kb
          right
          refine ⟨by simp, ?_⟩
          obtain ⟨q, trctx, l0, _, _, hc, hch, _, _⟩ :=
            csCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
          have hcl := InvarChain.contextLearns_of_query wf codec
            (chainPC pcall0 codec) (chainSt st) id _ q trctx n.first.first
            (honest_nodes1 (honest_nodes1 hn)) hch
          rw [← hc] at hcl
          have hm := (AbstractChainState.applyOpt_inv
            (P := CertP (chainPC pcall0 codec) st.extra.first.first)
            (PL := CertPL st.extra.first.first)
            (PC := CertPC st.extra.first.first)
            (f := AbstractChainState.applyCommitted) (a := ctx.committed ())
            (fun x => CertP (chainPC pcall0 codec) st.extra.first.first x.2 ∧
              CertPL st.extra.first.first x.2 ∧ CertPC st.extra.first.first x.2)
            (fun m x hm hx => AbstractChainState.applyCommitted_inv hm hx) hnv.1
            (fun x hx => hcl.committed x hx)).1
          obtain ⟨hst, hcq⟩ := learned_store_commit (chainPC pcall0 codec)
            st.extra.first.first _ hm.2
          obtain ⟨hk, hdb⟩ := decided_of_nowDecided st.extra.first.first
            n.first.second _ (ctx.committed ()) k b hst hcq hnd
          subst hk
          exact ⟨b, hdb⟩
    · rw [if_neg hd]; exact Or.inl rfl

theorem invarAuth_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : TargetCtx st tr.base) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    let chpc := chainPC pcall0 codec
    let ch' := st'.extra.first.first
    ChainSafe ch' ∧
    (∀ n b b', DecidedBlock ch' n b → DecidedBlock ch' n b' → b = b') ∧
    CertifiedAuthentic wf ch' ∧
    ∀ id node', HonestNode st'.nodes id node' →
      RequestsVerify wf ch' node' ∧
      EntryVerifies chpc ch' node' ∧
      (∀ k, k < node'.first.second.frontier →
        (decidedBlock ch' k).isSome = true) ∧
      HeldOk wf node' := by
  intro st' chpc ch'
  obtain ⟨hs, hu⟩ := decidedUnique_next wf pcall0 crypto codec st tr qy hinvE.1
  exact ⟨hs, hu,
    certifiedAuthentic_next wf pcall0 crypto codec st tr qy hinvE hqv hT,
    fun id node' hn' =>
      ⟨requestsVerify_next wf pcall0 crypto codec st tr qy hinvE hqv hT hn',
       entryVerifies_next wf pcall0 crypto codec st tr qy hinvE.1 hqv hn',
       frontierDecided_next wf pcall0 crypto codec st tr qy hinvE.1 hqv hn',
       heldOk_next wf pcall0 crypto codec st tr qy hinvE.1 hqv hT hn'⟩⟩

end InvarAuthStep

end HotStuffLogServiceRestriction
