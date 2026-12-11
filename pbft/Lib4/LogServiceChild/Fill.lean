import Lib4.LogServiceChild.Rules
import Lib4.ReplicatedLogService.CoreViewProof

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogServiceChild

open ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

def keepL (x : AbstractLog.ExtraState P1) : LogX P1 :=
  { params := x.params, priv := x.priv, log := x.log, pfs := x.pfs, sent := x.sent,
    props := x.props }

def fillL (x : LogX P1) : AbstractLog.ExtraState P1 :=
  { params := x.params, priv := x.priv, log := x.log, pfs := x.pfs, sent := x.sent,
    unstable := ∅, deadlines := fun _ => none, props := x.props }

def keepM (x : AbstractLogManager.ExtraState P2) : LMX P2 :=
  { params := x.params, priv := x.priv, clocks := x.clocks, ckcast := x.ckcast }

def fillM (x : LMX P2) : AbstractLogManager.ExtraState P2 :=
  { params := x.params, priv := x.priv, clocks := x.clocks, ckreach := fun _ => none,
    fetchreach := fun _ => none, decreach := fun _ => none, stablereach := fun _ => none,
    ckcast := x.ckcast }

def keepC (x : AbstractCoreReq.ExtraState) : CRX :=
  { params := x.params, clocks := x.clocks }

def fillC (x : CRX) : AbstractCoreReq.ExtraState :=
  { params := x.params, clocks := x.clocks, learn := fun _ => none }

def fillLT (t : AbstractLog.ExtraTransition P1) : AbstractLog.ExtraTransition P1 :=
  { t with unstable := ∅, deadlines := fun _ => none }

def fillMT (t : AbstractLogManager.ExtraTransition P2) : AbstractLogManager.ExtraTransition P2 :=
  { priv := t.priv, ckreach := fun _ => none, fetchreach := fun _ => none,
    decreach := fun _ => none, stablereach := fun _ => none }

def fillCT : AbstractCoreReq.ExtraTransition := { learn := fun _ => none }

theorem fillT_keepT (t : ExtraTransitionJ P1 P2 P4) :
    fillT (keepT t) = { first := { first := fillLT t.first.first,
                                   second := { first := fillMT t.first.second.first,
                                               second := fillCT } },
                        second := t.second } := rfl

theorem keepX_eq (x : ExtraStateJ P1 P2 P4) :
    keepX x = { first := { first := keepL x.first.first,
                           second := { first := keepM x.first.second.first,
                                       second := keepC x.first.second.second } },
                second := x.second } := rfl

theorem log_keep (pc : AbstractLog.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (SeqNum × M)) (S : AbstractLog.State P1)
    (T : AbstractLog.Transition P1 Nonce) :
    keepL (AbstractLog.nextBase pc crypto codec { S with extra := fillL (keepL S.extra) }
        { base := T.base, abs := fillLT T.abs }) =
      keepL (AbstractLog.nextBase pc crypto codec S T) := by
  obtain ⟨b, a⟩ := T
  cases b with
  | global g => rfl
  | local_ d c l =>
    simp only [AbstractLog.nextBase, ifHonest]
    split <;> rfl

theorem lm_keep (pc : AbstractLogManager.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerAPI.Message) (S : AbstractLogManager.State P2)
    (T : AbstractLogManager.Transition P2 Nonce) :
    keepM (AbstractLogManager.nextBase pc crypto codec
        { S with extra := fillM (keepM S.extra) } { base := T.base, abs := fillMT T.abs }) =
      keepM (AbstractLogManager.nextBase pc crypto codec S T) := by
  obtain ⟨b, a⟩ := T
  cases b with
  | global g => rfl
  | local_ d c l =>
    simp only [AbstractLogManager.nextBase,
      show (fillM (keepM S.extra)).priv = S.extra.priv from rfl,
      show (fillMT a).priv = a.priv from rfl]
    split_ifs <;> rfl

theorem cr_keep (pc : AbstractCoreReq.PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes CoreReqAPI.Message) (S : AbstractCoreReq.State)
    (T : AbstractCoreReq.Transition Nonce) :
    keepC (AbstractCoreReq.nextBase pc crypto codec { S with extra := fillC (keepC S.extra) }
        { base := T.base, abs := fillCT }) =
      keepC (AbstractCoreReq.nextBase pc crypto codec S T) := by
  obtain ⟨b, a⟩ := T
  cases b with
  | global g => rfl
  | local_ d c l =>
    simp only [AbstractCoreReq.nextBase]
    split_ifs <;> rfl

def fillTr (tr : TransitionC P1 P2 P4 Nonce) : TransitionC P1 P2 P4 Nonce :=
  { base := tr.base, abs := fillT (keepT tr.abs) }

theorem keepX_extra (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (pc : PrePrivateCallJ M P1 P2 P4) (s : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce) :
    keepX ((J M P1 P2 P4 Nonce).extra' crypto codec pc (resetJ s) (fillTr tr)) =
      keepX ((J M P1 P2 P4 Nonce).extra' crypto codec pc s tr) := by
  rw [keepX_eq, keepX_eq]
  simp only [J, LogServiceJoin.spec, LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.extra]
  congr 1
  congr 1
  · exact log_keep _ _ _ (AbstractProtocol2Sum.state1 (AbstractProtocol2Sum.state1 s))
      (AbstractProtocol2Sum.transition1 _ _ (AbstractProtocol2Sum.state1 s)
        (AbstractProtocol2Sum.transition1 _ _ s tr))
  · congr 1
    · exact lm_keep _ _ _
        (AbstractProtocol2Sum.state1 (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 s)))
        (AbstractProtocol2Sum.transition1 _ _
          (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 s))
          (AbstractProtocol2Sum.transition2 _ _ (AbstractProtocol2Sum.state1 s)
            (AbstractProtocol2Sum.transition1 _ _ s tr)))
    · exact cr_keep _ _ _
        (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 s)))
        (AbstractProtocol2Sum.transition2 _ _
          (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 s))
          (AbstractProtocol2Sum.transition2 _ _ (AbstractProtocol2Sum.state1 s)
            (AbstractProtocol2Sum.transition1 _ _ s tr)))

theorem tick_reset (s : StateJ P1 P2 P4) (h : (J M P1 P2 P4 Nonce).Tickp s) :
    (J M P1 P2 P4 Nonce).Tickp (resetJ s) := by
  obtain ⟨⟨hl, hm, hc⟩, he⟩ := h
  refine ⟨⟨fun k hk => absurd hk (by simp [AbstractProtocol2Sum.state1, resetJ, fillX]),
    fun hs => ?_, fun hs => ?_⟩, he⟩
  · obtain ⟨h1, -⟩ := hm hs
    refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> exact fun k hk => absurd hk (by
      simp [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2, resetJ, fillX,
        Dafny.IMap.Mem])
  · obtain ⟨h1, -⟩ := hc hs
    exact ⟨h1, fun k hk => absurd hk (by
      simp [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2, resetJ, fillX,
        Dafny.IMap.Mem])⟩

theorem keep_next (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (pc : PrePrivateCallJ M P1 P2 P4) (s : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (hframe : ¬ (J M P1 P2 P4 Nonce).Tickp s →
      (J M P1 P2 P4 Nonce).extra' crypto codec pc s { base := .global .tick, abs := tr.abs } =
        s.extra) :
    resetJ (ProofBuilder.next (J M P1 P2 P4 Nonce).Tickp
        ((J M P1 P2 P4 Nonce).extra' crypto codec pc) ((J M P1 P2 P4 Nonce).node' crypto codec pc)
        (resetJ s) (fillTr tr)) =
      { resetJ (ProofBuilder.next (J M P1 P2 P4 Nonce).Tickp
          ((J M P1 P2 P4 Nonce).extra' crypto codec pc) ((J M P1 P2 P4 Nonce).node' crypto codec pc)
          s tr) with
        time := (ProofBuilder.next (J M P1 P2 P4 Nonce).Tickp
          ((J M P1 P2 P4 Nonce).extra' crypto codec pc) ((J M P1 P2 P4 Nonce).node' crypto codec pc)
          (resetJ s) (fillTr tr)).time } := by
  have hx := keepX_extra crypto codec pc s tr
  obtain ⟨b, a⟩ := tr
  simp only [fillTr] at hx ⊢
  cases b with
  | local_ d c l =>
    simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte]
    simp only [resetJ] at hx ⊢
    rw [hx]; rfl
  | global g =>
    cases g with
    | stabilize =>
      simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte]
      simp only [resetJ] at hx ⊢
      rw [hx]
    | noop => rfl
    | tick =>
      by_cases ht : (J M P1 P2 P4 Nonce).Tickp s
      · have ht' := tick_reset s ht
        simp only [ProofBuilder.next, ht, ht', not_true_eq_false, and_false, ↓reduceIte]
        simp only [resetJ] at hx ⊢
        rw [hx]
      · have hf : (J M P1 P2 P4 Nonce).extra' crypto codec pc s ⟨.global .tick, a⟩ = s.extra :=
          hframe ht
        by_cases ht' : (J M P1 P2 P4 Nonce).Tickp (resetJ s)
        · simp only [ProofBuilder.next, ht, ht', not_true_eq_false, and_false,
            not_false_eq_true, and_true, ↓reduceIte]
          simp only [resetJ] at hx ⊢
          rw [hx, hf]
        · simp only [ProofBuilder.next, ht, ht', not_false_eq_true, and_true, ↓reduceIte]
          rfl

theorem init_reset (pc : PrePrivateCallJ M P1 P2 P4)
    (params : List (Option ReplicatedLogServiceAPI.ParametersJ)) (s : StateJ P1 P2 P4)
    (h : (J M P1 P2 P4 Nonce).Init pc params s) : (J M P1 P2 P4 Nonce).Init pc params (resetJ s) := by
  obtain ⟨⟨hp1, ⟨hp11, hl1, hl2, hl3, hl4, hl5, -, -, hl8⟩, hp12, ⟨hp121, hm1, hm2, -, -,
    -, -, hm7⟩, hp122, hc1, hc2, -⟩, he⟩ := h
  exact ⟨⟨hp1, ⟨hp11, hl1, hl2, hl3, hl4, hl5, rfl, rfl, hl8⟩, hp12,
    ⟨hp121, hm1, hm2, rfl, rfl, rfl, rfl, hm7⟩, hp122, hc1, hc2, rfl⟩, he⟩

theorem maxEpochUpTo_nodes (S S' : ReplicatedLogServiceRestriction.State P1 P2 P4) (h : S.nodes = S'.nodes) (n : Nat) :
    maxEpochUpTo S n = maxEpochUpTo S' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maxEpochUpTo, ih, h]

theorem maxEpoch_nodes (S S' : ReplicatedLogServiceRestriction.State P1 P2 P4) (h : S.nodes = S'.nodes) :
    maxEpoch S = maxEpoch S' := by
  unfold maxEpoch; rw [h]; exact maxEpochUpTo_nodes S S' h _

theorem maxEpoch_reset (s : StateJ P1 P2 P4) : maxEpoch (resetJ s) = maxEpoch s :=
  maxEpoch_nodes (resetJ s) s rfl

theorem epochOf_resetT (s : StateJ P1 P2 P4) (t : Time) :
    epochOf (resetJ { s with time := t }) = epochOf s :=
  maxEpoch_nodes (resetJ { s with time := t }) s rfl

theorem invarJ_reset (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (s : StateJ P1 P2 P4)
    (h : Invar wf pcJ crypto codec s) : Invar wf pcJ crypto codec (resetJ s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
  have hm := maxEpoch_reset s
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_, ?_, h16, h17, ?_, h19⟩
  · obtain ⟨e1, e2, e3, e4⟩ := h14
    refine ⟨e1, e2, fun e id hh => ?_, e4⟩
    rw [hm]; exact e3 e id hh
  · obtain ⟨g1, g2, g3, -, g5, -⟩ := h15
    refine ⟨g1, g2, g3, fun k hk => absurd hk (by simp [resetJ, fillX, Dafny.IMap.Mem]),
      fun k hk => ?_, fun k hk => absurd hk (by simp [resetJ, fillX])⟩
    rw [hm]; exact g5 k hk
  · obtain ⟨-, -, -, -, t2⟩ := h18
    refine ⟨?_, ?_, ?_, ?_, t2⟩ <;>
      exact fun k hk => absurd hk (by simp [resetJ, fillX, Dafny.IMap.Mem])

theorem measureAtP_reset (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (s : StateJ P1 P2 P4) (h src : NodeID)
    (hp : ¬ P2At wf codec s h src) :
    measureAtP wf pcJ codec (.advanceF h src) (resetJ s) =
      measureAtP wf pcJ codec (.advanceF h src) s := by
  by_cases hl : LagsP wf (posState (aState wf codec s)) h src
  · have hl' : LagsP wf (posState (aState wf codec (resetJ s))) h src := hl
    simp only [measureAtP, hl, hl', ↓reduceIte]
    rfl
  · have hl' : ¬ LagsP wf (posState (aState wf codec (resetJ s))) h src := hl
    simp only [measureAtP, hl, hl', ↓reduceIte]
    have hD : measureDeliver wf (resetJ s) src h = measureDeliver wf s src h := by
      have hs : (resetJ s).stable = s.stable := rfl
      have hc : ClocksFresh (resetJ s) ↔ ClocksFresh s := Iff.rfl
      have hr : Runs wf (resetJ s) src h ↔ Runs wf s src h := Iff.rfl
      have hfr : FetchReady wf (resetJ s) src h ↔ FetchReady wf s src h := Iff.rfl
      simp only [measureDeliver]
      rw [hs]
      by_cases hs0 : s.stable = true
      · simp only [hs0, not_true_eq_false, ↓reduceIte]
        by_cases hc0 : ClocksFresh s
        · simp only [hc.2 hc0, hc0, not_true_eq_false, ↓reduceIte]
          by_cases hd0 : Runs wf s src h ∨ FetchReady wf s src h
          · have hd1 : Runs wf (resetJ s) src h ∨ FetchReady wf (resetJ s) src h := hd0
            simp only [hd0, hd1, ↓reduceIte]; rfl
          · exact absurd ⟨hl, hs0, hc0, fun h' => hd0 (Or.inl h'), fun h' => hd0 (Or.inr h')⟩ hp
        · simp only [(not_congr hc).2 hc0, hc0, not_false_eq_true, ↓reduceIte]
      · simp only [hs0, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    rw [hD]

theorem required_reset (wf : Runtime.Message → Bool) (good : Set (NodeID × NodeID))
    (GE : Set Nat) (s s' : StateJ P1 P2 P4) (t : Time) :
    Required wf good GE (resetJ s) (resetJ { s' with time := t }) = Required wf good GE s s' := by
  have e1 : epochOf (resetJ s) = epochOf s := maxEpoch_reset s
  have e2 := epochOf_resetT s' t
  ext p
  simp only [Required, Set.mem_union, Set.mem_ofPred_eq, e1, e2]
  exact Iff.rfl

end AbstractLogServiceChild
