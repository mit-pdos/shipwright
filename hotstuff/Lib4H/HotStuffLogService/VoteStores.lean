import Lib4H.HotStuffLogService.VotedStored

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace VoteStores

open VotedStored CertVoted LiveRef LiveGlue Measure MeasureV3
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts

variable {M CS P1 P2 Nonce : Type}

theorem keep_learnQC (m : CsNode) (c : AbstractChainState.QC) (v : View)
    (h : (m.store.get? v).isSome = true) :
    ((AbstractChainState.learnQC m c).store.get? v).isSome = true := by
  cases hbo : HotStuffBlock.blockOfValue c.2 with
  | none => simp only [AbstractChainState.learnQC, hbo]; exact h
  | some b'' =>
    simp only [AbstractChainState.learnQC, hbo]
    by_cases hv : c.1.view = v
    · rw [hv]; simp
    · first
      | (rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hv]; exact h)
      | (rw [Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm hv)]; exact h)

theorem keep_applyCommitted (m : CsNode) (c : View × AbstractChainState.QC) (v : View)
    (h : (m.store.get? v).isSome = true) :
    ((AbstractChainState.applyCommitted m c).store.get? v).isSome = true := by
  unfold AbstractChainState.applyCommitted
  rw [AbstractChainState.learnCommit_eq, AbstractChainState.learnLock_eq]
  exact keep_learnQC _ _ _ h

theorem keep_applyLearned (m : CsNode) (c : View × AbstractChainState.QC) (v : View)
    (h : (m.store.get? v).isSome = true) :
    ((AbstractChainState.applyLearned m c).store.get? v).isSome = true := by
  unfold AbstractChainState.applyLearned
  rw [AbstractChainState.learnCommit_eq]
  exact keep_learnQC _ _ _ h

theorem keep_applyOpt {α : Type} {v : View} (f : CsNode → α → CsNode)
    (hf : ∀ m a, (m.store.get? v).isSome = true → ((f m a).store.get? v).isSome = true)
    (m : CsNode) (o : Option α) (h : (m.store.get? v).isSome = true) :
    ((AbstractChainState.applyOpt f m o).store.get? v).isSome = true := by
  cases o with
  | none => exact h
  | some a => exact hf m a h

theorem keep_enter (m : CsNode) (wp : View × ViewProof) (v : View)
    (h : (m.store.get? v).isSome = true) :
    ((AbstractChainState.enter m wp).store.get? v).isSome = true := by
  unfold AbstractChainState.enter; split <;> exact h

theorem applyContext_stores (m : CsNode) (ctx : ChainStateAPI.Context)
    (cv : AbstractChainState.QC) (b : Block) (hq : ctx.proposalQC () = some cv)
    (hb : HotStuffBlock.blockOfValue cv.2 = some b) :
    ((AbstractChainState.applyContext m ctx).store.get? cv.1.view).isSome = true := by
  unfold AbstractChainState.applyContext
  dsimp only
  refine keep_applyOpt _ (fun m a h => keep_enter m a _ h) _ _ ?_
  refine keep_applyOpt _ (fun m a h => keep_learnQC m a _ h) _ _ ?_
  refine keep_applyOpt _ (fun m a h => keep_applyCommitted m a _ h) _ _ ?_
  refine keep_applyOpt _ (fun m a h => by
    unfold AbstractChainState.applyPrecommitted
    rw [AbstractChainState.learnLock_eq]; exact keep_learnQC _ _ _ h) _ _ ?_
  refine keep_applyOpt _ (fun m a h => keep_learnQC m a.2 _ h) _ _ ?_
  rw [hq]
  show ((AbstractChainState.learnQC m cv).store.get? cv.1.view).isSome = true
  unfold AbstractChainState.learnQC; simp [hb]

theorem nextNodeLocal_stores {P : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P)
    (T : AbstractChainState.Transition P Nonce) (d : NodeID) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hT : T.base = .local_ d ctx l)
    (hl : ∀ t, l ≠ .timeout t) (cv : AbstractChainState.QC) (b : Block)
    (hq : ctx.proposalQC () = some cv) (hb : HotStuffBlock.blockOfValue cv.2 = some b)
    (m : CsNode) :
    ((AbstractChainState.nextNodeLocal pcall crypto S T m).store.get? cv.1.view).isSome
      = true := by
  unfold AbstractChainState.nextNodeLocal
  simp only [hT]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | _ =>
    all_goals
      rw [AbstractChainState.retargetF_ite_store]
      exact isSome_enteredStage _ _ _ _
        (keep_applyOpt _ (fun m a h => keep_applyLearned m a _ h) _ _
          (keep_applyOpt _ (fun m a h => keep_learnQC m a _ h) _ _
            (applyContext_stores m ctx cv b hq hb)))

theorem unseal_check {P1 : Type} (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (w : View) (pay : ViewProof) (prop : HotStuffBlock.Proposal)
    (c : ValueCertificate)
    (h : (AbstractChain.unsealAt pcall priv r w pay ()).isSome = true)
    (hd : HotStuffBlock.decodeProposal pay = some prop) (hc : prop.highQC = some c) :
    c.view < w ∧ ∃ v b, pcall.checkAny priv c = some v ∧
      HotStuffBlock.blockOfValue v = some b := by
  unfold AbstractChain.unsealAt at h
  simp only [hd] at h
  cases he : AbstractChain.extendsHighQC w prop.block prop.highQC with
  | false => simp [he, RuntimeLibrary.futureNone] at h
  | true =>
    have hlt : c.view < w := by
      simp only [AbstractChain.extendsHighQC, hc, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    refine ⟨hlt, ?_⟩
    simp only [he] at h
    cases hr : prop.block.request with
    | none => simp [hr, RuntimeLibrary.futureNone] at h
    | some rq =>
      simp only [hr] at h
      have hp : AbstractChain.parentOkAt pcall priv prop.block prop.highQC = true := by
        by_contra hx
        simp only [Bool.not_eq_true] at hx
        simp [hx] at h
      simp only [AbstractChain.parentOkAt, hc] at hp
      cases hk : pcall.checkAny priv c with
      | none => simp [hk] at hp
      | some v =>
        cases hbo : AbstractChain.blockOf v with
        | none => simp [hk, hbo] at hp
        | some b => exact ⟨v, b, rfl, hbo⟩

theorem votePay_message {P1 : Type} (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) (pay : ViewProof)
    (h : AbstractChain.votePay pcall priv r id evt w = some pay) :
    ∃ msg sigs, evt = .message msg sigs := by
  cases evt with
  | message msg sigs => exact ⟨msg, sigs, rfl⟩
  | _ => simp [AbstractChain.votePay] at h

theorem voteStoresStep (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : VoteStoresStep wf pcall0 crypto codec := by
  intro st tr qy hI hq id x u pay prop c ctx l hx hb hvp hd hc
  obtain ⟨n, hn, rfl⟩ := honest_chain_back hx
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hlC, ⟨lS, hbS, hlS⟩, hchq, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr qy hq.1 hn hb
  rw [hb] at hvp
  obtain ⟨msg, sigs, hev⟩ := votePay_message _ _ _ _ _ _ _ hvp
  rw [hev] at hvp
  have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
    rw [htb]; exact InvarCover.LStep.event' hlC id id ctx trctx hev
  obtain ⟨hlt, v, bp, hck, hbv⟩ :=
    unseal_check _ _ _ _ _ prop c (votePay_unseal _ _ _ _ _ _ _ hvp) hd hc
  have hV := ((hchq.1 n.first.first hx).2.2.2.2.2.2.2).1.2
  rw [hevJ] at hV
  have hnow := (hV ctx.toReads u pay prop hvp hd).2 c v hc (Nat.ne_of_lt hlt) hck
  subst hcc
  have hP : (HotStuffLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second.proposalQC ()
      = some (c, v) := by
    simp only [HotStuffLogServiceImplementation.context, HotStuffLogServiceImplementation.readings] at hnow ⊢
    rw [hnow]
    rfl
  have hl0 : ∀ t, l0 ≠ .timeout t := by
    rintro t rfl
    rw [htb] at hevJ
    simp [EnumeratedNetwork.transitionEvent] at hevJ
  have hlS' : ∀ t, lS ≠ .timeout t := by
    rintro t rfl
    rcases hlS with h | ⟨h, -⟩
    · exact hl0 t h.symm
    · cases h
  obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr (some q) hn
  have e := (node_join wf pcall0 crypto codec st tr (some q) hn hn').1
  have hs : (n'.first.second.store.get? c.view).isSome = true := by
    have hbS' : (JoinStep.csTr wf crypto codec st tr (some q)).base = .local_ id
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second lS := hbS
    rw [e]
    unfold AbstractChainState.nextNode
    simp only [hbS']
    rw [if_pos trivial]
    exact nextNodeLocal_stores _ crypto _ _ id _ lS hbS' hlS' (c, v) bp hP hbv _
  have hinv' := (invarLive_next wf pcall0 crypto codec st tr (some q) hI hq).1.1
  have hNI := hinv'.2.2.2 id n' hn'
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hs
  have e1 := storeCert hNI hb'
  have hcs : (n'.first.second.certs.get? c.view).isSome = true := by
    rw [← hNI.1.1.domain c.view]; exact hs
  obtain ⟨cv', hcv'⟩ := Option.isSome_iff_exists.1 hcs
  have hP' := (hNI.1.2.certs c.view cv' hcv').2.2
  have hview := (hNI.1.1.certs c.view cv' hcv').1
  rw [hview, e1] at hP'
  exact ⟨n'.first.second, b', cv', honest_nodes2 (honest_nodes1 hn'), hb', hcv', hP'.symm⟩

end VoteStores

end HotStuffLogServiceRestriction
