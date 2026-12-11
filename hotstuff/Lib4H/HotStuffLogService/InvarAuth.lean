import Lib4H.HotStuffLogService.Defs
import Lib4H.Chain.Invar

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

section Decided

variable {c : View → Option HotStuffBlock.Block}

theorem extends_height (hwf : AbstractChain.ChainWellFormed c)
    {x : View} {bx : HotStuffBlock.Block} {y : View}
    (h : AbstractChain.Extends c x bx y) :
    c x = some bx → ∀ by_, c y = some by_ → by_.height ≤ bx.height := by
  induction h with
  | refl u b =>
    intro hb by_ hy
    rw [hb] at hy; cases hy; exact Nat.le_refl _
  | parent u b p pb v hp hc _ ih =>
    intro hb by_ hy
    have hpo := hwf u b hb
    unfold AbstractChain.ParentOk at hpo
    rw [hp] at hpo
    obtain ⟨_, pb', hc', hh⟩ := hpo
    rw [hc] at hc'; cases hc'
    have := ih hc by_ hy
    omega

theorem extends_unique (hwf : AbstractChain.ChainWellFormed c)
    {x : View} {bx : HotStuffBlock.Block} {y : View}
    (h1 : AbstractChain.Extends c x bx y) :
    c x = some bx → ∀ y' by_ by', AbstractChain.Extends c x bx y' →
      c y = some by_ → c y' = some by' → by_.height = by'.height → y = y' := by
  induction h1 with
  | refl u b =>
    intro hb y' by_ by' h2 hy hy' hh
    rw [hb] at hy; cases hy
    cases h2 with
    | refl => rfl
    | parent _ _ p pb _ hp hc h3 =>
      exfalso
      have hpo := hwf u b hb
      unfold AbstractChain.ParentOk at hpo
      rw [hp] at hpo
      obtain ⟨_, pb', hc', hh'⟩ := hpo
      rw [hc] at hc'; cases hc'
      have := extends_height hwf h3 hc by' hy'
      omega
  | parent u b p pb v hp hc h3 ih =>
    intro hb y' by_ by' h2 hy hy' hh
    cases h2 with
    | refl =>
      exfalso
      rw [hb] at hy'; cases hy'
      have hpo := hwf u b hb
      unfold AbstractChain.ParentOk at hpo
      rw [hp] at hpo
      obtain ⟨_, pb', hc', hh'⟩ := hpo
      rw [hc] at hc'; cases hc'
      have := extends_height hwf h3 hc by_ hy
      omega
    | parent _ _ p' pb' _ hp' hc' h4 =>
      rw [hp] at hp'; cases hp'
      rw [hc] at hc'; cases hc'
      exact ih hc y' by_ by' h4 hy hy' hh

theorem extends_trans {u : View} {b : HotStuffBlock.Block} {v : View}
    (h : AbstractChain.Extends c u b v) :
    ∀ bv x, c u = some b → c v = some bv → AbstractChain.Extends c v bv x →
      AbstractChain.Extends c u b x := by
  induction h with
  | refl u b =>
    intro bv x hb hv h2
    rw [hb] at hv; cases hv; exact h2
  | parent u b p pb v hp hc _ ih =>
    intro bv x _ hv h2
    exact AbstractChain.Extends.parent u b p pb x hp hc (ih bv x hc hv h2)

theorem decided_unique {P1 : Type} {ch : AbstractChain.ExtraState P1}
    (hs : ChainSafe ch) :
    ∀ n b b', DecidedBlock ch n b → DecidedBlock ch n b' → b = b' := by
  obtain ⟨hwf, hce, _⟩ := hs
  have key : ∀ w bw u b w' bw' u' b', ch.committed w = true →
      ch.certified w = some bw → ch.certified u = some b →
      AbstractChain.Extends ch.certified w bw u →
      ch.certified w' = some bw' → ch.certified u' = some b' →
      AbstractChain.Extends ch.certified w' bw' u' →
      b.height = b'.height → w ≤ w' → b = b' := by
    intro w bw u b w' bw' u' b' hw hbw hu he hbw' hu' he' hh hle
    have h1 := hce w w' bw' hw hle hbw'
    have h2 := extends_trans h1 bw u hbw' hbw he
    have := extends_unique hwf h2 hbw' u' b b' he' hu hu' hh
    subst this
    rw [hu] at hu'; cases hu'; rfl
  intro n b b' ⟨w, bw, u, hw, hbw, hu, he, hn⟩ ⟨w', bw', u', hw', hbw', hu',
    he', hn'⟩
  rcases le_total w w' with h | h
  · exact key w bw u b w' bw' u' b' hw hbw hu he hbw' hu' he' (hn.trans hn'.symm) h
  · exact (key w' bw' u' b' w bw u b hw' hbw' hu' he' hbw hu he
      (hn'.trans hn.symm) h).symm

end Decided

section ChainReq

variable {P1 Nonce : Type}

theorem unsealAt_some {pcall : AbstractChain.PrivateCall P1} {priv : P1}
    {r : ChainAPI.Reads} {w : View} {pay : ViewProof}
    (h : (AbstractChain.unsealAt pcall priv r w pay ()).isSome = true) :
    ∃ p rq, HotStuffBlock.decodeProposal pay = some p ∧
      p.block.request = some rq ∧ (r.checkRequest rq ()).isSome = true ∧
      AbstractChain.unsealAt pcall priv r w pay () =
        some (some (HotStuffBlock.encodeBlock p.block), p.highQC) := by
  unfold AbstractChain.unsealAt at h ⊢
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd] at h
  | some p =>
    simp only [hd] at h ⊢
    by_cases hx : AbstractChain.extendsHighQC w p.block p.highQC = true
    · cases hrq : p.block.request with
      | none => simp [hx, hrq] at h
      | some rq =>
        simp only [hx, hrq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        refine ⟨p, rq, rfl, hrq, ?_⟩
        by_cases hc : (pcall.checkEntry priv w p.entry &&
            (RuntimeLibrary.futureOptionBool (r.checkRequest rq)).force () &&
            AbstractChain.parentOkAt pcall priv p.block p.highQC) = true
        · rw [if_pos hc]
          refine ⟨?_, rfl⟩
          simp only [Bool.and_eq_true] at hc
          exact hc.1.2
        · rw [if_neg hc] at h; cases h
    · simp [hx] at h

theorem blockOf_encode (b : HotStuffBlock.Block) :
    AbstractChain.blockOf (some (HotStuffBlock.encodeBlock b)) = some b := by
  simp [AbstractChain.blockOf, HotStuffBlock.blockOfValue,
    HotStuffBlock.decodeBlock_encodeBlock]

def CtxReq (Q : ViewProof → Prop) (ctx : ChainAPI.Context) : Prop :=
  (∀ rq, (ctx.toReads.checkRequest rq ()).isSome = true → Q rq) ∧
  (∀ w b qc e rq, ctx.interrupt () = .propose w b qc e →
    b.request = some rq → Q rq)

theorem CtxReq.mono {Q Q' : ViewProof → Prop} (hq : ∀ rq, Q rq → Q' rq)
    {ctx : ChainAPI.Context} (h : CtxReq Q ctx) : CtxReq Q' ctx :=
  ⟨fun rq hr => hq rq (h.1 rq hr), fun w b qc e rq hi hr =>
    hq rq (h.2 w b qc e rq hi hr)⟩

theorem ctxReq_of_interruptOk {Q : ViewProof → Prop}
    (pcall : AbstractChain.PrivateCall P1) (priv : P1) (ctx : ChainAPI.Context)
    (hq : ∀ rq, (ctx.toReads.checkRequest rq ()).isSome = true → Q rq)
    (hi : AbstractChain.InterruptOk pcall priv ctx.toReads (ctx.interrupt ())) :
    CtxReq Q ctx := by
  refine ⟨hq, fun w b qc e rq he hr => ?_⟩
  rw [he] at hi
  obtain ⟨_, _, _, rq', hrq', hc⟩ := hi
  rw [hr] at hrq'; cases hrq'
  exact hq rq hc

def SendsReq (Q : ViewProof → Prop) (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ w b rq, ((ex.send w).bind fun s => AbstractChain.blockOf s.1) = some b →
    b.request = some rq → Q rq

theorem nextSend_req {Q : ViewProof → Prop}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) (hold : SendsReq Q st.extra)
    (hctx : ∀ dest ctx l, tr.base = .local_ dest ctx l → CtxReq Q ctx)
    (w : View) (b : HotStuffBlock.Block) (rq : ViewProof)
    (hb : ((AbstractChain.nextSend pcall crypto st tr w).bind
      fun s => AbstractChain.blockOf s.1) = some b)
    (hr : b.request = some rq) : Q rq := by
  unfold AbstractChain.nextSend at hb
  by_cases hs : (st.extra.send w).isSome = true
  · rw [if_pos hs] at hb; exact hold w b rq hb hr
  rw [if_neg hs] at hb
  cases hbase : tr.base with
  | global g => rw [hbase] at hb; simp at hb
  | local_ dest ctx l =>
    rw [hbase] at hb
    simp only at hb
    have hc := hctx dest ctx l hbase
    by_cases hh : AbstractChain.HonestProposal pcall crypto st tr w
    · rw [if_pos hh] at hb
      cases hi : ctx.interrupt () with
      | propose w' b' qc e =>
        rw [hi] at hb
        simp only [AbstractChain.proposeSend, Option.bind_some,
          blockOf_encode, Option.some.injEq] at hb
        subst hb
        exact hc.2 w' _ qc e rq hi hr
      | wake w' e => rw [hi] at hb; simp [AbstractChain.proposeSend] at hb
      | noop => rw [hi] at hb; simp [AbstractChain.proposeSend] at hb
    rw [if_neg hh] at hb
    by_cases hm : AbstractChain.MaliciousProposal pcall st tr w
    · rw [if_pos hm] at hb
      cases hpay : tr.abs.msend with
      | none => rw [hpay] at hb; simp at hb
      | some pay =>
        rw [hpay] at hb
        simp only at hb
        cases hu : (AbstractChain.unsealAt pcall st.extra.priv ctx.toReads w
            pay).get () with
        | none => rw [hu] at hb; simp at hb
        | some x =>
          obtain ⟨p, rq', _, hrq', hck, hu'⟩ :=
            unsealAt_some (pcall := pcall) (priv := st.extra.priv)
              (r := ctx.toReads) (w := w) (pay := pay) (by
                show ((AbstractChain.unsealAt pcall st.extra.priv ctx.toReads w
                  pay).get ()).isSome = true
                rw [hu]; rfl)
          have hu'' : (AbstractChain.unsealAt pcall st.extra.priv ctx.toReads w
              pay).get () = some (some (HotStuffBlock.encodeBlock p.block),
                p.highQC) := hu'
          rw [hu''] at hb
          simp only [Option.map_some, Option.bind_some, blockOf_encode,
            Option.some.injEq] at hb
          subst hb
          rw [hr] at hrq'; cases hrq'
          exact hc.1 _ hck
    · rw [if_neg hm] at hb; simp at hb

theorem nextExtra_certified (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) (w : View)
    (b : HotStuffBlock.Block)
    (h : (AbstractChain.nextExtra pcall crypto st tr).certified w = some b) :
    st.extra.certified w = some b ∨
      ∃ d ctx l, tr.base = .local_ d ctx l ∧ ∀ rq, b.request = some rq →
        (ctx.toReads.checkRequest rq ()).isSome = true := by
  rcases AbstractChain.nextExtra_certified_cases pcall crypto st tr w b h with
    h1 | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem nextBase_cases (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) :
    AbstractChain.nextBase pcall crypto st tr = st.extra ∨
    ∃ dest ctx l n, tr.base = .local_ dest ctx l ∧ HonestNode st.nodes dest n ∧
      AbstractChain.nextBase pcall crypto st tr =
        AbstractChain.nextExtra pcall crypto st tr := by
  unfold AbstractChain.nextBase
  split
  · exact Or.inl rfl
  · rename_i dest ctx l hb
    unfold ifHonest
    split
    · rename_i n hn
      exact Or.inr ⟨dest, ctx, l, n, hb, hn, rfl⟩
    · exact Or.inl rfl

theorem nextBase_req {Q : ViewProof → Prop}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State P1) (tr : AbstractChain.Transition P1 Nonce)
    (hsend : SendsReq Q st.extra)
    (hcert : ∀ w b rq, st.extra.certified w = some b → b.request = some rq →
      Q rq)
    (hctx : ∀ dest ctx l n, tr.base = .local_ dest ctx l →
      HonestNode st.nodes dest n → CtxReq Q ctx) :
    SendsReq Q (AbstractChain.nextBase pcall crypto st tr) ∧
    (∀ w b rq, (AbstractChain.nextBase pcall crypto st tr).certified w = some b →
      b.request = some rq → Q rq) := by
  rcases nextBase_cases pcall crypto st tr with he | ⟨dest, ctx, l, n, hb, hn, he⟩
  · rw [he]; exact ⟨hsend, hcert⟩
  · have hctx' : ∀ d c l', tr.base = .local_ d c l' → CtxReq Q c := by
      intro d c l' h
      rw [hb] at h; cases h
      exact hctx dest ctx l n hb hn
    have hs := nextSend_req pcall crypto st tr hsend hctx'
    rw [he]
    refine ⟨fun w b rq h hr => hs w b rq h hr, fun w b rq h hr => ?_⟩
    rcases nextExtra_certified pcall crypto st tr w b h with
      h' | ⟨d, c, l', hb', hck⟩
    · exact hcert w b rq h' hr
    · exact (hctx' d c l' hb').1 rq (hck rq hr)

theorem ownProposal_some {pcall : AbstractChain.PrivateCall P1}
    {crypto : Cryptosystem Nonce} {priv : P1} {vn : AbstractChain.ViewNode}
    {tr : AbstractChain.Transition P1 Nonce} {w : View}
    {b : HotStuffBlock.Block} (h : AbstractChain.ownProposal pcall crypto priv vn tr w = some b) :
    ∃ dest ctx l qc e, tr.base = .local_ dest ctx l ∧
      ctx.interrupt () = .propose w b qc e := by
  unfold AbstractChain.ownProposal at h
  cases hb : tr.base with
  | global g => rw [hb] at h; simp at h
  | local_ dest ctx l =>
    rw [hb] at h
    simp only at h
    split at h
    · cases hi : ctx.interrupt () with
      | propose w' b' qc e =>
        rw [hi] at h
        simp only at h
        by_cases hw : w' = w
        · rw [if_pos hw] at h
          cases h; subst hw
          exact ⟨dest, ctx, l, qc, e, rfl, hi⟩
        · rw [if_neg hw] at h; cases h
      | wake _ _ => rw [hi] at h; simp at h
      | noop => rw [hi] at h; simp at h
    · cases h

theorem acceptPay_some {pcall : AbstractChain.PrivateCall P1} {priv : P1}
    {r : ChainAPI.Reads} {id : NodeID} {evt : Event} {w : View}
    {pay : ViewProof}
    (h : AbstractChain.acceptPay pcall priv r id evt w = some pay) :
    (AbstractChain.unsealAt pcall priv r w pay ()).isSome = true := by
  unfold AbstractChain.acceptPay at h
  split at h
  · rename_i msg sigs
    by_cases hm : pcall.msgView msg = some w
    · rw [if_pos hm] at h
      split at h
      · rename_i pay' _
        by_cases hu : (AbstractChain.unsealAt pcall priv r w pay' ()).isSome = true
        · rw [if_pos hu] at h
          cases h; exact hu
        · rw [if_neg hu] at h; cases h
      · cases h
    · rw [if_neg hm] at h; cases h
  · cases h

theorem nextNode_accepted_req {Q : ViewProof → Prop}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State P1) (tr : AbstractChain.Transition P1 Nonce)
    (id : NodeID) (n : AbstractChain.Node)
    (hold : ∀ w b rq, (n.views w).accepted = some b → b.request = some rq →
      Q rq)
    (hctx : ∀ ctx l, tr.base = .local_ id ctx l → CtxReq Q ctx) :
    ∀ w b rq, ((AbstractChain.nextNode pcall crypto st tr id n).views w).accepted
      = some b → b.request = some rq → Q rq := by
  intro w b rq hb hr
  unfold AbstractChain.nextNode at hb
  cases hbase : tr.base with
  | global g => rw [hbase] at hb; exact hold w b rq hb hr
  | local_ dest ctx l =>
    rw [hbase] at hb
    simp only at hb
    by_cases hd : id = dest ∧ id < st.nodes.length
    · rw [if_pos hd] at hb
      obtain ⟨rfl, _⟩ := hd
      have hc := hctx ctx l hbase
      simp only [AbstractChain.nextNodeLocal, hbase,
        AbstractChain.nextViewNode] at hb
      by_cases ha : (n.views w).accepted.isSome = true
      · simp only [ha, ↓reduceIte] at hb; exact hold w b rq hb hr
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hb
        cases hop : AbstractChain.ownProposal pcall crypto st.extra.priv (n.views w) tr w with
        | some b' =>
          rw [hop] at hb
          simp only [Option.some.injEq] at hb
          subst hb
          obtain ⟨d', c', l', qc, e, hb', hi⟩ := ownProposal_some hop
          rw [hbase] at hb'; cases hb'
          exact hc.2 w b' qc e rq hi hr
        | none =>
          rw [hop] at hb
          simp only at hb
          split_ifs at hb with hacc
          · cases hp : AbstractChain.acceptPay pcall st.extra.priv ctx.toReads id
                (EnumeratedNetwork.transitionEvent crypto
                  (.local_ id ctx l)) w with
            | none => rw [hp] at hb; simp at hb
            | some pay =>
              rw [hp] at hb
              obtain ⟨p, rq', hdec, hrq', hck, _⟩ := unsealAt_some
                (acceptPay_some hp)
              simp only [Option.bind_some, AbstractChain.proposalBlock, hdec,
                Option.map_some, Option.some.injEq] at hb
              subst hb
              rw [hr] at hrq'; cases hrq'
              exact hc.1 _ hck
          · exact hold w b rq hb hr
    · rw [if_neg hd] at hb; exact hold w b rq hb hr

end ChainReq

section Auth

variable {P1 Nonce : Type}

theorem requestsVerify_step (wf : Runtime.Message → Bool)
    (chpc : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (st1 : AbstractChain.State P1) (tr1 : AbstractChain.Transition P1 Nonce)
    (id : NodeID) (node node' : Node)
    (hhon : HonestNode st1.nodes id node.first.first)
    (hnode' : node'.first.first =
      AbstractChain.nextNode chpc crypto st1 tr1 id node.first.first)
    (hold : RequestsVerify wf st1.extra node)
    (hcert : ∀ w b rq, st1.extra.certified w = some b → b.request = some rq →
      RequestOk wf rq)
    (hctx : ∀ dest ctx l n, tr1.base = .local_ dest ctx l →
      HonestNode st1.nodes dest n → CtxReq (RequestOk wf) ctx) :
    RequestsVerify wf (AbstractChain.nextBase chpc crypto st1 tr1) node' := by
  have hsend : SendsReq (RequestOk wf) st1.extra := fun w b rq hb hr =>
    hold w b rq (Or.inr hb) hr
  obtain ⟨hs', _⟩ := nextBase_req chpc crypto st1 tr1 hsend hcert hctx
  have hacc := nextNode_accepted_req chpc crypto st1 tr1 id node.first.first
    (fun w b rq hb hr => hold w b rq (Or.inl hb) hr)
    (fun ctx l hb => hctx id ctx l node.first.first hb hhon)
  intro w b rq hb hr
  rcases hb with hb | hb
  · rw [hnode'] at hb; exact hacc w b rq hb hr
  · exact hs' w b rq hb hr

theorem certifiedAuthentic_step (wf : Runtime.Message → Bool)
    (chpc : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (st1 : AbstractChain.State P1) (tr1 : AbstractChain.Transition P1 Nonce)
    (hold : CertifiedAuthentic wf st1.extra)
    (hctx : ∀ dest ctx l n, tr1.base = .local_ dest ctx l →
      HonestNode st1.nodes dest n → CtxReq (RequestOk wf) ctx) :
    CertifiedAuthentic wf (AbstractChain.nextBase chpc crypto st1 tr1) := by
  obtain ⟨hs', hc'⟩ := nextBase_req (Q := RequestOk wf) chpc crypto st1 tr1
    hold.2 hold.1 hctx
  exact ⟨hc', hs'⟩

end Auth

section Entry

variable {P1 P2 Nonce : Type}

theorem checkMonotonic_refl (pcall : AbstractChain.PrivateCall P1) (priv : P1) :
    AbstractChain.CheckMonotonic pcall priv priv :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ h => h, fun _ _ _ => rfl⟩

theorem checkMonotonic_nextBase (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) :
    AbstractChain.CheckMonotonic pcall st.extra.priv
      (AbstractChain.nextBase pcall crypto st tr).priv := by
  rcases nextBase_cases pcall crypto st tr with he | ⟨_, _, _, _, _, _, he⟩
  · rw [he]; exact checkMonotonic_refl pcall _
  · rw [he]
    simp only [AbstractChain.nextExtra]
    split_ifs with h
    · exact h
    · exact checkMonotonic_refl pcall _

def EnteredChecked (chpc : AbstractChain.PrivateCall P1) (priv : P1)
    (ctx : ChainStateAPI.Context) : Prop :=
  ∀ w p, ctx.entered () = some (w, p) → 0 < w → chpc.checkEntry priv w p = true

theorem csNextNode_entry (cspc : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State P2)
    (tr : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (n : AbstractChainState.Node) :
    let n' := AbstractChainState.nextNode cspc crypto st tr id n
    (n'.curView = n.curView ∧ n'.entry = n.entry) ∨
    ∃ ctx l, tr.base = .local_ id ctx l ∧
      ctx.entered () = some (n'.curView, n'.entry) ∧ n.curView < n'.curView := by
  intro n'
  simp only [n', AbstractChainState.nextNode]
  cases hb : tr.base with
  | global g => exact Or.inl ⟨rfl, rfl⟩
  | local_ dest ctx l =>
    simp only
    by_cases hd : id = dest
    · rw [if_pos hd]
      subst hd
      rcases AbstractChainState.nextNodeLocal_entry cspc crypto st tr n id ctx l
        hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨ctx, l, rfl, h⟩
    · rw [if_neg hd]; exact Or.inl ⟨rfl, rfl⟩

theorem entryVerifies_step (chpc : AbstractChain.PrivateCall P1)
    (cspc : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (st2 : AbstractChainState.State P2)
    (tr2 : AbstractChainState.Transition P2 Nonce)
    (ch ch' : AbstractChain.ExtraState P1)
    (hmono : AbstractChain.CheckMonotonic chpc ch.priv ch'.priv)
    (id : NodeID) (node node' : Node)
    (hnode' : node'.first.second =
      AbstractChainState.nextNode cspc crypto st2 tr2 id node.first.second)
    (hold : EntryVerifies chpc ch node)
    (hctx : ∀ ctx l, tr2.base = .local_ id ctx l →
      EnteredChecked chpc ch.priv ctx) :
    EntryVerifies chpc ch' node' := by
  intro w p hw hp
  have key : ∀ m : AbstractChainState.Node,
      AbstractChainState.entryProof m w = some p ↔
        (w = m.curView ∧ p = m.entry) := by
    intro m
    unfold AbstractChainState.entryProof
    by_cases h1 : w = m.curView
    · simp [h1, eq_comm]
    · simp [h1, hw]
  rw [key, hnode'] at hp
  obtain ⟨hwv, hpe⟩ := hp
  rcases csNextNode_entry cspc crypto st2 tr2 id node.first.second with
    ⟨hv, he⟩ | ⟨ctx, l, hb, hent, hlt⟩
  · have := hold w p hw ((key _).2 ⟨hwv.trans hv, hpe.trans he⟩)
    exact hmono.2.2.2.2.1 w p this
  · rw [← hwv, ← hpe] at hent
    exact hmono.2.2.2.2.1 w p (hctx ctx l hb w p hent (Nat.pos_of_ne_zero hw))

end Entry

section Decide

variable {P1 Nonce : Type}

theorem extends_mono {c c' : View → Option HotStuffBlock.Block}
    (hm : ∀ v b, c v = some b → c' v = some b) {u : View}
    {b : HotStuffBlock.Block} {v : View} (h : AbstractChain.Extends c u b v) :
    AbstractChain.Extends c' u b v := by
  induction h with
  | refl u b => exact .refl u b
  | parent u b p pb v hp hc _ ih => exact .parent u b p pb v hp (hm p pb hc) ih

theorem decidedBlock_mono {ch ch' : AbstractChain.ExtraState P1}
    (hcert : ∀ v b, ch.certified v = some b → ch'.certified v = some b)
    (hcom : ∀ v, ch.committed v = true → ch'.committed v = true) {n : Nat}
    {b : HotStuffBlock.Block} (h : DecidedBlock ch n b) : DecidedBlock ch' n b := by
  obtain ⟨w, bw, u, hw, hbw, hu, he, hn⟩ := h
  exact ⟨w, bw, u, hcom w hw, hcert w bw hbw, hcert u b hu,
    extends_mono hcert he, hn⟩

theorem nextBase_grows (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) :
    (∀ v b, st.extra.certified v = some b →
      (AbstractChain.nextBase pcall crypto st tr).certified v = some b) ∧
    (∀ v, st.extra.committed v = true →
      (AbstractChain.nextBase pcall crypto st tr).committed v = true) := by
  rcases nextBase_cases pcall crypto st tr with he | ⟨_, _, _, _, _, _, he⟩
  · rw [he]; exact ⟨fun _ _ h => h, fun _ h => h⟩
  · rw [he]
    refine ⟨fun v b h => ?_, fun v h => ?_⟩
    · exact AbstractChain.nextExtra_certified_keep pcall crypto st tr v b h
    · simp [AbstractChain.nextExtra, h]

theorem walk_extends_cert {c : View → Option HotStuffBlock.Block}
    (store : Dafny.Map View HotStuffBlock.Block)
    (hst : ∀ v b, store.get? v = some b → c v = some b) (h : Nat) :
    ∀ v blk w, c v = some blk →
      AbstractChainState.heightViewFrom store v blk h = some w →
      ∃ b, c w = some b ∧ b.height = h ∧ AbstractChain.Extends c v blk w := by
  intro v blk w
  induction hn : blk.height using Nat.strong_induction_on generalizing v blk
    with
  | _ k ih =>
    intro hc hw
    rcases (AbstractChainState.heightViewFrom_some store v blk h w).1 hw with
      ⟨e, e'⟩ | ⟨_, pv, pb, hp, hs, hh, hw'⟩
    · subst e'; exact ⟨blk, hc, e, .refl _ _⟩
    · obtain ⟨b, hb, hbh, he⟩ := ih pb.height (by omega) pv pb rfl
        (hst pv pb hs) hw'
      exact ⟨b, hb, hbh, .parent v blk pv pb w hp (hst pv pb hs) he⟩

theorem decided_of_nowDecided (ch : AbstractChain.ExtraState P1)
    (node : AbstractChainState.Node) (evt : Event)
    (committed : Option (View × AbstractChainState.QC)) (n : Nat)
    (b : HotStuffBlock.Block)
    (hst : ∀ v b, (AbstractChainState.applyOpt AbstractChainState.applyCommitted
      node committed).store.get? v = some b → ch.certified v = some b)
    (hcq : ∀ c val, (AbstractChainState.applyOpt
      AbstractChainState.applyCommitted node committed).decidedQC = some (c, val) →
      ch.committed c.view = true ∧
      ch.certified c.view = HotStuffBlock.blockOfValue val)
    (hd : AbstractChainState.nowDecided node evt committed = some (n, b)) :
    n = node.frontier ∧ DecidedBlock ch n b := by
  obtain ⟨hn, _, c, val, cb, w, hc, hcb, _, hw, hb⟩ :=
    AbstractChainState.nowDecided_some node evt committed n b hd
  obtain ⟨hcom, hcert⟩ := hcq c val hc
  rw [hcb] at hcert
  obtain ⟨b', hb', hh, he⟩ := walk_extends_cert _ hst node.frontier c.view cb w
    hcert hw
  have := hst w b hb
  rw [this] at hb'; cases hb'
  exact ⟨hn, c.view, cb, w, hcom, hcert, this, he, hn ▸ hh⟩

theorem learned_store_commit (chpc : AbstractChain.PrivateCall P1)
    (ch : AbstractChain.ExtraState P1) (m : AbstractChainState.Node)
    (hl : AbstractChainState.Learned (CertP chpc ch) (CertPL ch) (CertPC ch) m) :
    (∀ v b, m.store.get? v = some b → ch.certified v = some b) ∧
    (∀ c val, m.decidedQC = some (c, val) → ch.committed c.view = true ∧
      ch.certified c.view = HotStuffBlock.blockOfValue val) := by
  refine ⟨fun v b h => ?_, fun c val h => ?_⟩
  · obtain ⟨cv, hp, hv, hb⟩ := hl.store v b h
    rw [← hv, hp.2.2]
    exact hb
  · obtain ⟨hp, _, hpc⟩ := hl.decided.2.1 (c, val) h
    exact ⟨hpc, hp.2.2⟩

theorem decidedBlock_isSome {ch : AbstractChain.ExtraState P1} {n : Nat} :
    (decidedBlock ch n).isSome = true ↔ ∃ b, DecidedBlock ch n b := by
  unfold decidedBlock
  by_cases h : ∃ b, DecidedBlock ch n b
  · simp [h]
  · simp [h]

theorem frontierDecided_step {ch ch' : AbstractChain.ExtraState P1}
    (hcert : ∀ v b, ch.certified v = some b → ch'.certified v = some b)
    (hcom : ∀ v, ch.committed v = true → ch'.committed v = true)
    (f f' : Nat) (hold : ∀ n, n < f → (decidedBlock ch n).isSome = true)
    (hf : f' = f ∨ (f' = f + 1 ∧ ∃ b, DecidedBlock ch f b)) :
    ∀ n, n < f' → (decidedBlock ch' n).isSome = true := by
  intro n hn
  apply decidedBlock_isSome.2
  have hlt : n < f ∨ (n = f ∧ ∃ b, DecidedBlock ch f b) := by
    rcases hf with rfl | ⟨rfl, hb⟩
    · exact Or.inl hn
    · rcases Nat.lt_or_ge n f with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hb⟩
  rcases hlt with h | ⟨rfl, b, hb⟩
  · obtain ⟨b, hb⟩ := decidedBlock_isSome.1 (hold n h)
    exact ⟨b, decidedBlock_mono hcert hcom hb⟩
  · exact ⟨b, decidedBlock_mono hcert hcom hb⟩

end Decide

end HotStuffLogServiceRestriction
