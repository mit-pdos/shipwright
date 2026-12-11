import Lib4H.HotStuffLogService.LiveCommitHit
import Lib4H.HotStuffLogService.LiveCurEntered

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseViews

open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap

variable {M CS P1 P2 Nonce : Type}

def ViewsInv (st : State P1 P2) : Prop :=
  CommitHitInv st ∧ CommittedPre st ∧ PrecommittedSend st

theorem viewsInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ViewsInv st :=
  ⟨commitHitInv_init hi, committedPrecommitted_init hi, precommittedSend_init hi⟩

theorem viewsInv_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : InvarAuthStep.TargetCtx st tr.base) (h : ViewsInv st) :
    ViewsInv (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨commitHitInv_next wf pcall0 crypto codec st tr qy hinvE hqv hT h.1,
   committedPrecommitted_next wf pcall0 crypto codec st tr qy h.2.1,
   precommittedSend_next_of_invar wf pcall0 crypto codec st tr qy hinvE.1 h.2.2⟩

theorem nodeAt_iff {st : State P1 P2} {id : NodeID} {n : Node} :
    nodeAt st id = some n ↔ HonestNode st.nodes id n := by
  unfold nodeAt
  rcases h : st.nodes[id]? with _ | _ | m <;> simp [HonestNode, h]

theorem honest_fwd (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {id : NodeID} {n : Node}
    (h : HonestNode st.nodes id n) :
    ∃ n', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n' :=
  let ⟨n', hn', _⟩ := LedgerStep.next_honest_fwd _ _ _ st (rTr wf crypto codec tr qy) h
  ⟨n', hn'⟩

def CommitHitKept (st st' : State P1 P2) : Prop :=
  ∀ u, CommitHit st u → CommitHit st' u

theorem commitKept_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hck : CommitHitKept st (nextState wf pcall0 crypto codec st tr qy)) :
    CommitKept st (nextState wf pcall0 crypto codec st tr qy) :=
  fun u ⟨⟨v, pf, hs⟩, hit⟩ =>
    ⟨⟨v, pf, sendsKept_next wf pcall0 crypto codec st tr qy u _ hs⟩, hck u hit⟩

def CertKept (ex ex' : AbstractChain.ExtraState P1) : Prop :=
  ∀ u b, ex.certified u = some b → ex'.certified u = some b

theorem decidedKept_next (value : ViewProof → ProtocolDefinitions.Value)
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hcert : CertKept (Ex st) (Ex (nextState wf pcall0 crypto codec st tr qy))) :
    DecidedKept value (Ex st) (Ex (nextState wf pcall0 crypto codec st tr qy)) := by
  rintro k ⟨h, b, ⟨w, bw, u, hc, hcw, hcu, hext, hh⟩, hkey⟩
  exact ⟨h, b, ⟨w, bw, u, committed_mono_next wf pcall0 crypto codec st tr qy w hc,
    hcert _ _ hcw, hcert _ _ hcu, extends_mono hcert hext, hh⟩, hkey⟩

def NodesLen (st st' : State P1 P2) : Prop :=
  st'.nodes.length = st.nodes.length

def AllArrived (st : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  ∀ id n, HonestNode st.nodes id n → k0 ∈ n.second.arrivals

theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;>
      first | omega | (have := h a hp; rw [hq] at this; cases this)

theorem countP_lt_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) {x : α} (hx : x ∈ l) (hq : q x = true)
    (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.countP_cons]
    have hle := countP_le_of_imp l p q h
    rcases List.mem_cons.mp hx with e | hx'
    · subst e
      rw [hp, hq]; simp
      omega
    · have := ih hx'
      cases hpa : p a <;> cases hqa : q a <;> simp <;>
        first | omega | (have := h a hpa; rw [hqa] at this; cases this)

theorem countP_range_eq (p : Nat → Bool) {N : Nat} (hp : ∀ u, p u = true → u < N) :
    ∀ M, N ≤ M → (List.range M).countP p = (List.range N).countP p := by
  intro M
  induction M with
  | zero => intro h; have : N = 0 := by omega
            subst this; rfl
  | succ M ih =>
    intro h
    rcases Nat.lt_or_ge M N with hl | hl
    · have : N = M + 1 := by omega
      subst this; rfl
    · rw [List.range_succ, List.countP_append, ih hl]
      have : p M = false := by
        cases e : p M
        · rfl
        · exact absurd (hp M e) (by omega)
      simp [this]

theorem sendTop_mono {st st' : State P1 P2} (hsk : SendsKept (Ex st) (Ex st'))
    (hsf' : SendsFiniteH st') : sendTop st ≤ sendTop st' :=
  baseOf_mono (fun _ ⟨v, pf, hs⟩ => ⟨v, pf, hsk _ _ hs⟩) hsf'

theorem wOfC_spec {st : State P1 P2} {w : View} (e : wOfC st = some w) :
    baseC st ≤ w ∧ EnteredJ st w ∧ ∀ v, baseC st ≤ v → EnteredJ st v → w ≤ v := by
  unfold wOfC at e
  split at e
  · rename_i h
    cases e
    exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun v hv hj => Nat.find_min' h ⟨hv, hj⟩⟩
  · cases e

theorem wOfC_none {st : State P1 P2} (e : wOfC st = none) :
    ∀ v, baseC st ≤ v → ¬ EnteredJ st v := by
  unfold wOfC at e
  split at e
  · cases e
  · rename_i h
    exact fun v hv hj => h ⟨v, hv, hj⟩

theorem wOfC_step {st st' : State P1 P2} (hb : baseC st' = baseC st)
    (he : EntriesKept st st') :
    flagC st' ≤ flagC st ∧ (flagC st' = flagC st → gapC st' ≤ gapC st) ∧
    (flagC st' = flagC st → gapC st' = gapC st → awaitedV3 st' = awaitedV3 st) := by
  cases e : wOfC st with
  | some w =>
    obtain ⟨hw, hj, -⟩ := wOfC_spec e
    cases e' : wOfC st' with
    | none => exact absurd (he w hj) (wOfC_none e' w (by rw [hb]; exact hw))
    | some w' =>
      obtain ⟨hw', -, hmin'⟩ := wOfC_spec e'
      have hle := hmin' w (by rw [hb]; exact hw) (he w hj)
      refine ⟨by simp [flagC, e, e'], fun _ => ?_, fun _ hg => ?_⟩
      · simp only [gapC, e, e']; rw [hb]; exact Nat.sub_le_sub_right hle _
      · simp only [gapC, e, e'] at hg
        rw [hb] at hg hw'
        have : w' = w := by
          calc w' = w' - baseC st + baseC st := (Nat.sub_add_cancel hw').symm
            _ = w - baseC st + baseC st := by rw [hg]
            _ = w := Nat.sub_add_cancel hw
        simp only [awaitedV3, e, e', this]
  | none => cases e' : wOfC st' <;> simp [flagC, gapC, awaitedV3, e, e', hb]

theorem honest_chainSt {st : State P1 P2} {id : NodeID} {n : Node}
    (h : HonestNode st.nodes id n) : HonestNode (chainSt st).nodes id n.first.first :=
  honest_nodes1 (honest_nodes1 h)

theorem honest_of_chainSt {st : State P1 P2} {id : NodeID} {m : AbstractChain.Node}
    (h : HonestNode (chainSt st).nodes id m) :
    ∃ n, HonestNode st.nodes id n ∧ n.first.first = m := by
  obtain ⟨n1, hn1, e1⟩ := honest_of_nodes1 (nodes := (AbstractProtocol2Sum.state1 st).nodes) h
  obtain ⟨n, hn, e⟩ := honest_of_nodes1 (nodes := st.nodes) hn1
  subst e1; subst e
  exact ⟨n, hn, rfl⟩

def FairConcl (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce) (w : View) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto T.base
  match T.base with
  | .local_ dest ctx (.message ..) =>
    ∃ node, HonestNode S.nodes dest node ∧
    ∃ u, w ≤ u ∧ AbstractChain.HonestSend S.extra u ∧
      (AbstractChain.CommitStep pcall S.extra ctx.toReads (node.views u) dest evt u ∨
       ((node.views (u + 1)).entry = none ∧
        ∃ p, ((AbstractChain.nextNodeLocal pcall crypto S node T).views (u + 1)).entry =
          some p ∧ AbstractChain.CommitEntry p u))
  | _ => False

def FairReads (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (st st' : State P1 P2) (T : AbstractChain.Transition P1 Nonce) (w : View) : Prop :=
  FairConcl pcall crypto (chainSt st) T w →
    ∃ u, w ≤ u ∧ AbstractChain.HonestSend (Ex st) u ∧ CommitHit st' u

end PhaseViews

end HotStuffLogServiceRestriction
