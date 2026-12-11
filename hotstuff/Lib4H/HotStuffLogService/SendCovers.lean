import Lib4H.HotStuffLogService.LiveCtxCore
import Lib4H.HotStuffLogService.LiveCtxInv
import Lib4H.HotStuffLogService.LiveCommitted
import Lib4H.Chain.EdgeInvar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SendCovers

open LiveClosedLS LiveCtxCore LiveCtxStep LiveCtxLinks VotedStored

variable {M CS P1 P2 : Type}

theorem majorities_meet {T : Type} (nodes : List (Option T))
    (f g : Fin nodes.length → Bool)
    (hf : Quorum.majority (Partition.count (AbstractChain.seqHonest nodes))
      (Partition.count (Dafny.Seq.gen nodes.length f)) = true)
    (hg : Quorum.majority (Partition.count (AbstractChain.seqHonest nodes))
      (Partition.count (Dafny.Seq.gen nodes.length g)) = true)
    (hfh : ∀ i, f i = true → nodes[i].isSome = true)
    (hgh : ∀ i, g i = true → nodes[i].isSome = true) :
    ∃ i : Fin nodes.length, f i = true ∧ g i = true := by
  have hlh : (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  have hal : (Dafny.Seq.gen nodes.length f).length = nodes.length :=
    ChainRestriction.gen_length _ _
  have hbl : (Dafny.Seq.gen nodes.length g).length = nodes.length :=
    ChainRestriction.gen_length _ _
  obtain ⟨i, hia, hib, ha, hb⟩ := ChainRestriction.exists_both_of_count
    (a := Dafny.Seq.gen nodes.length f) (b := Dafny.Seq.gen nodes.length g)
    (h := EnumeratedNetwork.honestNodes nodes)
    (hal.trans hlh.symm) (hbl.trans hlh.symm)
    (fun i hi h1 => by
      rw [ChainRestriction.gen_getElem] at h1
      have := hfh _ h1
      simpa [EnumeratedNetwork.honestNodes] using this)
    (fun i hi h1 => by
      rw [ChainRestriction.gen_getElem] at h1
      have := hgh _ h1
      simpa [EnumeratedNetwork.honestNodes] using this)
    (ChainRestriction.majority_add hf hg)
  rw [ChainRestriction.gen_getElem] at ha hb
  exact ⟨_, ha, hb⟩

theorem count_le_of_imp : ∀ (a b : List Bool) (hl : a.length = b.length),
    (∀ i (hi : i < a.length), a[i] = true → b[i]'(hl ▸ hi) = true) →
    Partition.count a ≤ Partition.count b
  | [], _, _, _ => by simp [Partition.count_nil]
  | x :: a, [], hl, _ => by simp at hl
  | x :: a, y :: b, hl, h => by
    have ih := count_le_of_imp a b (by simpa using hl)
      (fun i hi hx => by
        have := h (i + 1) (by simpa using hi) (by simpa using hx)
        simpa using this)
    have h0' : x = true → y = true := fun hx => by simpa using h (0) (by simp) (by simpa using hx)
    simp only [Partition.count_cons]
    rcases x with _ | _ <;> rcases y with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · exact absurd (h0' rfl) (by decide)
    · simp only [↓reduceIte]; omega

theorem majority_gen_mono {T T' : Type} (ns : List (Option T)) (ns' : List (Option T'))
    (hl : ns'.length = ns.length)
    (hh : Partition.count (AbstractChain.seqHonest ns') =
      Partition.count (AbstractChain.seqHonest ns))
    (f : Fin ns.length → Bool) (g : Fin ns'.length → Bool)
    (hfg : ∀ i : Fin ns.length, f i = true → g ⟨i, by rw [hl]; exact i.2⟩ = true)
    (hm : Quorum.majority (Partition.count (AbstractChain.seqHonest ns))
      (Partition.count (Dafny.Seq.gen ns.length f)) = true) :
    Quorum.majority (Partition.count (AbstractChain.seqHonest ns'))
      (Partition.count (Dafny.Seq.gen ns'.length g)) = true := by
  rw [hh]
  refine Quorum.majority_monotonic _ _ _ ?_ hm
  apply count_le_of_imp
  · intro i hi h1
    rw [ChainRestriction.gen_getElem] at h1 ⊢
    have hi' : i < ns.length := by simpa [ChainRestriction.gen_length] using hi
    exact hfg ⟨i, hi'⟩ h1
  · simp [hl]

theorem freshPayload_mono (nodes : List (Option AbstractChain.Node)) (w : View)
    (pc pc' : Option ValueCertificate)
    (hle : ∀ c, pc = some c → ∃ c', pc' = some c' ∧ c.view ≤ c'.view)
    (h : AbstractChain.FreshPayload nodes w pc) : AbstractChain.FreshPayload nodes w pc' := by
  unfold AbstractChain.FreshPayload at h ⊢
  refine majority_gen_mono nodes nodes rfl rfl _ _ (fun i hi => ?_) h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
  refine ⟨hi.1, ?_⟩
  revert hi
  cases (nodes[i].get!.views w).payload with
  | none => intro hi; trivial
  | some x =>
    cases pc with
    | none => intro hi; exact absurd hi.2 id
    | some c =>
      intro hi
      obtain ⟨c', hc', hcc⟩ := hle c rfl
      rw [hc']
      exact Nat.le_trans hi.2 hcc

def MajorityCoversAt (nodes : List (Option AbstractChain.Node)) (w x : View) : Prop :=
  Quorum.majority (Partition.count (AbstractChain.seqHonest nodes))
    (Partition.count (Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
      nodes[i].isSome && (!(nodes[i].get!.views x).left ||
        match (nodes[i].get!.views x).payload with
        | some q => decide (w ≤ q.1.view)
        | none => false)))) = true

def LockPrecommitted (st : State P1 P2) : Prop :=
  ∀ id (node : AbstractChain.Node) w, HonestNode (chainSt st).nodes id node →
    (((node.views w).locked).isSome = true ∨ ((node.views w).commit).isSome = true) →
    (chainSt st).extra.precommitted w = true

def PrecommitQuorumCovers (st : State P1 P2) : Prop :=
  ∀ w x, w ≤ x → (chainSt st).extra.precommitted w = true →
    MajorityCoversAt (chainSt st).nodes w x

def SendFreshTop (st : State P1 P2) : Prop :=
  ∀ u v pf p, (∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u') →
    (chainSt st).extra.send u = some (v, some pf) →
    HotStuffBlock.decodeProposal pf = some p → 1 ≤ u →
    (∃ h, p.highQC = some h ∧ u - 1 ≤ h.view) ∨
    AbstractChain.FreshPayload (chainSt st).nodes (u - 1) p.highQC

section lockpre

variable {Nonce Pr : Type} (pcall : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
  (S : AbstractChain.State Pr) (T : AbstractChain.Transition Pr Nonce)

theorem nvn_lockpre (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (h : (AbstractChain.nextViewNode pcall crypto S time T w vn).locked.isSome = true ∨
      (AbstractChain.nextViewNode pcall crypto S time T w vn).commit.isSome = true) :
    (vn.locked.isSome = true ∨ vn.commit.isSome = true) ∨
      S.extra.precommitted w = true ∨ S.extra.committed w = true := by
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · exact Or.inl h
  · simp only [AbstractChain.nextViewNode] at h
    by_cases hp : AbstractChain.PrecommitStep pcall S.extra ctx.toReads vn id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) w
    · unfold AbstractChain.PrecommitStep at hp; exact Or.inr (Or.inl hp.2.2.2.1)
    by_cases hc : AbstractChain.CommitStep pcall S.extra ctx.toReads vn id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) w
    · unfold AbstractChain.CommitStep at hc
      exact Or.inr (Or.inr hc.2.1)
    · left; simpa [hp, hc] using h

theorem node_lockpre (id : NodeID) (nd : AbstractChain.Node) (w : View)
    (h : ((AbstractChain.nextNode pcall crypto S T id nd).views w).locked.isSome = true ∨
      ((AbstractChain.nextNode pcall crypto S T id nd).views w).commit.isSome = true) :
    ((nd.views w).locked.isSome = true ∨ (nd.views w).commit.isSome = true) ∨
      S.extra.precommitted w = true ∨ S.extra.committed w = true := by
  rcases LiveCtxStep.chain_view_cases pcall crypto S T id nd w with e | e <;> rw [e] at h
  · exact Or.inl h
  · exact nvn_lockpre pcall crypto S T _ w _ h

theorem nvn_left_payload (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (h : vn.left = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).left = true ∧
      (AbstractChain.nextViewNode pcall crypto S time T w vn).payload = vn.payload := by
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · exact ⟨h, rfl⟩
  · simp [AbstractChain.nextViewNode, h]

theorem node_left_payload (id : NodeID) (nd : AbstractChain.Node) (w : View)
    (h : (nd.views w).left = true) :
    ((AbstractChain.nextNode pcall crypto S T id nd).views w).left = true ∧
      ((AbstractChain.nextNode pcall crypto S T id nd).views w).payload = (nd.views w).payload := by
  rcases LiveCtxStep.chain_view_cases pcall crypto S T id nd w with e | e <;> rw [e]
  · exact ⟨h, rfl⟩
  · exact nvn_left_payload pcall crypto S T _ w _ h

end lockpre

theorem lockPrecommitted_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : LockPrecommitted st := by
  obtain ⟨⟨hnodes, _⟩, _, _⟩ := hi
  intro id node v hn hl
  rw [hnodes id node hn] at hl
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at hl

theorem lockPrecommitted_next {Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hC : LiveCommitted.CommittedPre st) (h : LockPrecommitted st) :
    LockPrecommitted (nextState wf pcall0 crypto codec st tr qy) := by
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  intro id x' v hn hl
  obtain ⟨x, hx, rfl⟩ := honest_chain_bwd wf pcall0 crypto codec st tr qy hn
  apply hg.2.2.1 v
  rcases node_lockpre _ crypto _ _ id x v hl with h1 | h1 | h1
  · exact h id x v hx h1
  · exact h1
  · exact hC v h1

theorem sendCoversLock_holds (st : State P1 P2) (hA : LockPrecommitted st)
    (hB : PrecommitQuorumCovers st) (hC : SendFreshTop st) :
    LiveCtxCore.SendCoversLock st := by
  intro u v pf p htop hs hp id node w hn hwu hlk
  have hpre := hA id node w hn hlk
  have key : ∀ a b : Nat, a < b → a ≤ b - 1 := fun a b h => by omega
  have hw1 : w ≤ u - 1 := key w u hwu
  have hcov := hB w (u - 1) hw1 hpre
  rcases hC u v pf p htop hs hp (Nat.lt_of_le_of_lt (Nat.zero_le _) hwu) with ⟨h, hh, hle⟩ | hfr
  · exact ⟨h, hh, Nat.le_trans hw1 hle⟩
  · obtain ⟨i, hfi, hgi⟩ := majorities_meet _ _ _ hfr hcov
      (fun i h1 => by simp only [Bool.and_eq_true] at h1; exact h1.1.1)
      (fun i h1 => by simp only [Bool.and_eq_true] at h1; exact h1.1)
    revert hfi hgi
    generalize ((chainSt st).nodes[i].get!.views (u - 1)) = vn
    intro hfi hgi
    cases hq : vn.payload with
    | none =>
      rw [hq] at hgi
      simp only [Bool.and_eq_true] at hfi
      simp [hfi.1.2] at hgi
    | some q =>
      rw [hq] at hfi hgi
      simp only [Bool.and_eq_true] at hfi
      simp only [hfi.1.2, Bool.and_eq_true, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hgi
      cases hc : p.highQC with
      | none => rw [hc] at hfi; simp at hfi
      | some c =>
        rw [hc] at hfi
        simp only [decide_eq_true_eq] at hfi
        exact ⟨c, rfl, Nat.le_trans hgi.2 hfi.2⟩

end SendCovers

end HotStuffLogServiceRestriction
