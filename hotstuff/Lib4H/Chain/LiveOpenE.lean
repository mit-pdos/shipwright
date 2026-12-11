import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenE

variable {M P Nonce : Type}

open LiveRegion LivePending

theorem committed_locked (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (hI : ChainEdgeInvar pcall0 codec st) (w : View)
    (h : (AbstractHotStuffView.computeCommitSend (viewNodes st.nodes w)).isSome = true) :
    ∃ id n, HonestNode st.nodes id n ∧ (viewNode n w).lock.isSome = true := by
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨id, n, hn, hf⟩ := found_node st.nodes w
    (AbstractHotStuffView.nodesCommitSends (viewNodes st.nodes w))
    (by simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen])
    (fun n => if n.cvote = true then n.lock.map (·.2) else none) val
    (by unfold AbstractHotStuffView.computeCommitSend at hval; exact hval)
  refine ⟨id, n, hn, ?_⟩
  by_cases hc : (viewNode n w).cvote = true
  · exact (hI.1.2 id n hn).2.2 w hc
  · simp [hc] at hf

theorem pendingUncommitted_proved (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    LiveOpenB.PendingUncommitted pcall0 codec := by
  intro st hI hP
  obtain ⟨_, ⟨exc, _, _, _, hexc, _, _, _, _, hsend, _⟩, _⟩ := hP
  show (AbstractHotStuffView.computeCommitSend (viewNodes st.nodes (frontier st))).isSome = false
  by_contra hne
  obtain ⟨id, n, hn, hl⟩ := committed_locked pcall0 codec st hI (frontier st)
    (by simpa using (Bool.not_eq_false _).mp hne)
  have := hI.2.2.2.2.lockSent id n (frontier st) hn hl exc hexc
  simp [hsend] at this

theorem pendingRUncommitted_proved (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    LiveOpenB.PendingRUncommitted pcall0 codec := by
  intro st hI hP
  obtain ⟨⟨exc, _, _, _, _, hexc, _, _, _, _, hsend, _⟩, _⟩ := hP
  show (AbstractHotStuffView.computeCommitSend (viewNodes st.nodes (frontier st))).isSome = false
  by_contra hne
  obtain ⟨id, n, hn, hl⟩ := committed_locked pcall0 codec st hI (frontier st)
    (by simpa using (Bool.not_eq_false _).mp hne)
  have := hI.2.2.2.2.lockSent id n (frontier st) hn hl exc hexc
  simp [hsend] at this

def PendNF (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) : Prop :=
  PendStep pcall0 params crypto codec st tr qy w ∧ st.stable = true ∧ SyncOk st ∧
    FrontierBounded st ∧ Pending st (frontier st) ∧
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st ∧
    ¬ LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) ∧
    ¬ (ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy) ∧
      st.time = vdeadlineAt st (frontier st - 1))

def PendExtraKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, PendNF pcall0 params crypto codec st tr qy w →
    (∃ exc exp, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some exc ∧
      (nextState pcall0 crypto codec st tr qy).extra (frontier st - 1) = some exp ∧
      exc.send = none ∧ exc.cstable = true ∧ exp.vstable = true ∧
      exp.vdeadline.isSome = true) ∧
    vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1) ≤
      vdeadlineAt st (frontier st - 1) ∧
    (nextState pcall0 crypto codec st tr qy).time ≤
      vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1)

def PendStartKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, PendNF pcall0 params crypto codec st tr qy w →
    StartBound (nextState pcall0 crypto codec st tr qy) (frontier st)
      (vdeadlineAt st (frontier st - 1))

def PendQuietKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, PendNF pcall0 params crypto codec st tr qy w →
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st)

theorem startBound_mono (st : State P) (w : View) {T T' : Nat} (hT : T' ≤ T)
    (h : StartBound st w T) : StartBound st w T' := by
  intro id node hn
  have := h id node hn
  split <;> rename_i hc <;> simp only [hc] at this <;> simp at this <;> omega

theorem leader_of_not_heard (st : State P) (w : View) (h : ¬ LeaderHeard st w) :
    ∃ id node, leaderAt st w = some id ∧ HonestNode st.nodes id node ∧
      (viewNode node (w - 1)).nvrecv = false := by
  unfold LeaderHeard at h
  push_neg at h
  obtain ⟨id, node, h1, h2, h3⟩ := h
  exact ⟨id, node, h1, h2, by simpa using h3⟩

theorem pendingKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hX : PendExtraKept pcall0 params crypto codec)
    (hS : PendStartKept pcall0 params crypto codec)
    (hQ : PendQuietKept pcall0 params crypto codec) :
    LivePending.PendingKept pcall0 params crypto codec := by
  intro st tr qy w hPS hs hy hF hP hfr hLH hLT
  have hN : PendNF pcall0 params crypto codec st tr qy w := ⟨hPS, hs, hy, hF, hP, hfr, hLH, hLT⟩
  obtain ⟨⟨exc, exp, hexc, hexp, hsend, hcs, hvs, hvd⟩, hle, htime⟩ := hX st tr qy w hN
  obtain ⟨id, node, hlead, hn, hnv⟩ := leader_of_not_heard _ _ hLH
  have hlive : LiveViews st := hPS.1.1.2.2.2.1
  obtain ⟨hW1, ⟨exc0, exp0, id0, node0, _, _, hlead0, hn0, _⟩, hHL, _⟩ := hP
  have hG : Good st (frontier st) := ⟨hW1, hHL, id0, hlead0, node0, hn0⟩
  have hG' := (LiveOpenA.good_iff_next pcall0 crypto codec st tr qy hlive _).mpr hG
  refine ⟨⟨hW1, ⟨exc, exp, id, node, hexc, hexp, hlead, hn, hnv, hsend, hcs, hvs, hvd⟩,
    hG'.2.1, startBound_mono _ _ hle (hS st tr qy w hN), htime, hQ st tr qy w hN⟩, hle⟩

def ArrPrem (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  LiveRegion.APremiseCore (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (LiveRegion.aTr pcall0 crypto codec st tr qy) ∧
  ¬ LiveRegion.AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (LiveRegion.aTr pcall0 crypto codec st tr qy) ∧
  ∃ p, leaderAt st (frontier st + 1) = some p ∧
    AbstractChain.LiveStepP p (interpretPrivateCall pcall0 codec) crypto (istate codec st)
      (LiveRegion.aTr pcall0 crypto codec st tr qy)

def PrimedG {P : Type} (st : State P) (W : View) : Prop :=
  honestLeader st (W + 1) ∧ True ∧
  (∀ ex, st.extra (W + 1) = some ex → ex.cstable = true ∧ ex.send = none) ∧
  Quiet st (W + 1) ∧ True

def ArrNF (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  LiveRotate.Pre pcall0 params crypto codec st tr qy ∧
  ArrPrem pcall0 crypto codec (LiveRegion.taskView atask) st tr qy ∧
  st.stable = true ∧ SyncOk st ∧ FrontierBounded st ∧
  ¬ RegionAt st (frontier st) ∧ True ∧
  FrontierBounded (nextState pcall0 crypto codec st tr qy) ∧
  frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 ∧
  PrimedG st (frontier st)

theorem ArrNF.ofOld (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hpre : LiveRotate.Pre pcall0 params crypto codec st tr qy)
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy)
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hR : ¬ RegionAt st (frontier st))
    (hF' : FrontierBounded (nextState pcall0 crypto codec st tr qy))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1)
    (hPr : Primed st (frontier st)) :
    ArrNF pcall0 params crypto codec atask st tr qy := by
  obtain ⟨id, hl, hh⟩ := hPr.1.2.2
  exact ⟨hpre, ⟨LiveRegion.nf_core pcall0 params crypto codec hnf,
    LiveRegion.nf_conclusion pcall0 params crypto codec hnf, id, hl,
    LiveRegion.nf_liveStepP pcall0 params crypto codec id hnf⟩, hs, hy, hF, hR, trivial,
    hF', hfr, ⟨id, hl, hh⟩, trivial, hPr.2.2.1, hPr.2.2.2.1, trivial⟩

def ArriveHeardRegion (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st + 1)

def ArriveExtra (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    ¬ LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    (∃ exc exp, (nextState pcall0 crypto codec st tr qy).extra (frontier st + 1) = some exc ∧
      (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some exp ∧
      exc.send = none ∧ exc.cstable = true ∧ exp.vstable = true ∧
      exp.vdeadline.isSome = true) ∧
    (nextState pcall0 crypto codec st tr qy).time ≤
      vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st)

def ArriveStart (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    Primed st (frontier st) →
    ¬ LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    StartBound (nextState pcall0 crypto codec st tr qy) (frontier st + 1)
      (vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st))

def ArriveQuiet (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st + 1)

end LiveOpenE

end ChainRestriction
