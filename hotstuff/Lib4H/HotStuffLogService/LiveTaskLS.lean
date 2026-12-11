import Lib4H.HotStuffLogService.LiveViews
import Lib4H.HotStuffLogService.LiveGlue
import Lib4H.HotStuffLogService.PhaseRunsFetch2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveTaskLS

open LiveRef LiveGlue LiveViews
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted
  LiveCommitHit

variable {M CS P1 P2 Nonce : Type}

structure LsParams (P1 P2 : Type) where
  learn : State P1 P2 → Nat
  learnTask : State P1 P2 → ProofBuilder.AbstractTask Task
  coverM : State P1 P2 → NodeID → NodeID → ProtocolDefinitions.Counter → Nat
  coverTask : State P1 P2 → NodeID → NodeID → ProtocolDefinitions.Counter →
    ProofBuilder.AbstractTask Task
  h0 : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → Nat
  decided : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → Prop
  fkey : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → ProtocolDefinitions.Counter → LsPrefix
  fkey_pA : ∀ value st h src cnt,
    pA (fkey value st h src cnt) = Task.aComp st h src cnt
  fkey_phase : ∀ value st h src cnt, 0 < Task.aComp st h src cnt →
    pPhase (fkey value st h src cnt) = 1
  ftask : State P1 P2 → NodeID → NodeID → ProofBuilder.AbstractTask Task
  dkey : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → ProtocolDefinitions.Counter → LsPrefix
  dkey_pA : ∀ value st h src cnt,
    pA (dkey value st h src cnt) = Task.aComp st h src cnt
  dkey_phase : ∀ value st h src cnt, pPhase (dkey value st h src cnt) = 0
  dtask : State P1 P2 → NodeID → NodeID → ProofBuilder.AbstractTask Task
  done : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 →
    RClientsAPI.Key → Prop
  vkey : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → ProtocolDefinitions.Counter → LsPrefix
  vkey_pA : ∀ value st h src cnt,
    pA (vkey value st h src cnt) = Task.aComp st h src cnt
  vkey_phase : ∀ value st h src cnt, pPhase (vkey value st h src cnt) = 4
  vtask : State P1 P2 → NodeID → NodeID → ProofBuilder.AbstractTask Task
  holder : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → Prop
  gkey : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → NodeID →
    NodeID → ProtocolDefinitions.Counter → LsPrefix
  gkey_pA : ∀ value st h src cnt,
    pA (gkey value st h src cnt) = Task.aComp st h src cnt
  gkey_phase : ∀ value st h src cnt, pPhase (gkey value st h src cnt) = 3
  gtask : State P1 P2 → NodeID → NodeID → ProofBuilder.AbstractTask Task
  extra : (ViewProof → ProtocolDefinitions.Value) → State P1 P2 → Prop

def CoveredAt (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (h src : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes h node ∧ Covered node.first.second (h0 st h src)

def DeliverCase (st : State P1 P2) (h src : NodeID) : Prop :=
  (∀ m n, HonestNode st.nodes m n →
    ExecutionLedger.expected n.second.ledger src = expectedAt st h src) ∧
  AllHold st (nextKey st h src)

def keyCover (P : LsParams P1 P2) (st : State P1 P2) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 2 (P.coverM st h src cnt) 0 0 0 0 0

noncomputable def lsKeyAt (P : LsParams P1 P2)
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  if Task.aComp st h src cnt = 0 then mk8 0 0 0 0 0 0 0 0
  else if ¬ P.done value st (nextKey st h src) then P.vkey value st h src cnt
  else if ¬ P.holder value st h src then P.gkey value st h src cnt
  else if ¬ CoveredAt (P.h0 value) st h src then keyCover P st h src cnt
  else if ¬ P.decided value st h src then P.fkey value st h src cnt
  else P.dkey value st h src cnt

noncomputable def lsTaskAt (P : LsParams P1 P2)
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) :
    ProofBuilder.AbstractTask Task :=
  if Task.aComp st h src cnt = 0 then P.dtask st h src
  else if ¬ P.done value st (nextKey st h src) then P.vtask st h src
  else if ¬ P.holder value st h src then P.gtask st h src
  else if ¬ CoveredAt (P.h0 value) st h src then P.coverTask st h src cnt
  else if ¬ P.decided value st h src then P.ftask st h src
  else P.dtask st h src

noncomputable def lsKey (P : LsParams P1 P2)
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2)
    (h src : NodeID) : LsPrefix :=
  lsKeyAt P value st h src (Task.frontierOf st h src)

noncomputable def lsTask (P : LsParams P1 P2)
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2)
    (h src : NodeID) : ProofBuilder.AbstractTask Task :=
  lsTaskAt P value st h src (Task.frontierOf st h src)

section Pure

variable {P : LsParams P1 P2} {value : ViewProof → ProtocolDefinitions.Value}
  {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter}

theorem lsKey_views (hA : Task.aComp st h src cnt ≠ 0)
    (hd : ¬ P.done value st (nextKey st h src)) :
    lsKeyAt P value st h src cnt = P.vkey value st h src cnt := by
  rw [lsKeyAt, if_neg hA, if_pos hd]

theorem lsTask_views (hA : Task.aComp st h src cnt ≠ 0)
    (hd : ¬ P.done value st (nextKey st h src)) :
    lsTaskAt P value st h src cnt = P.vtask st h src := by
  rw [lsTaskAt, if_neg hA, if_pos hd]

theorem lsKey_ghost (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : ¬ P.holder value st h src) :
    lsKeyAt P value st h src cnt = P.gkey value st h src cnt := by
  rw [lsKeyAt, if_neg hA, if_neg (not_not.mpr hd), if_pos hh]

theorem lsTask_ghost (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : ¬ P.holder value st h src) :
    lsTaskAt P value st h src cnt = P.gtask st h src := by
  rw [lsTaskAt, if_neg hA, if_neg (not_not.mpr hd), if_pos hh]

theorem lsKey_cover (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
      (hc : ¬ CoveredAt (P.h0 value) st h src) :
    lsKeyAt P value st h src cnt = keyCover P st h src cnt := by
  rw [lsKeyAt, if_neg hA, if_neg (not_not.mpr hd), if_neg (not_not.mpr hh),
      if_pos hc]

theorem lsTask_cover (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
      (hc : ¬ CoveredAt (P.h0 value) st h src) :
    lsTaskAt P value st h src cnt = P.coverTask st h src cnt := by
  rw [lsTaskAt, if_neg hA, if_neg (not_not.mpr hd), if_neg (not_not.mpr hh),
      if_pos hc]

theorem lsKey_fetch (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
      (hc : CoveredAt (P.h0 value) st h src)
    (hf : ¬ P.decided value st h src) :
    lsKeyAt P value st h src cnt = P.fkey value st h src cnt := by
  rw [lsKeyAt, if_neg hA, if_neg (not_not.mpr hd), if_neg (not_not.mpr hh),
      if_neg (not_not.mpr hc),
    if_pos hf]

theorem lsTask_fetch (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
      (hc : CoveredAt (P.h0 value) st h src)
    (hf : ¬ P.decided value st h src) :
    lsTaskAt P value st h src cnt = P.ftask st h src := by
  rw [lsTaskAt, if_neg hA, if_neg (not_not.mpr hd), if_neg (not_not.mpr hh),
      if_neg (not_not.mpr hc),
    if_pos hf]

theorem lsKey_decide (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
      (hc : CoveredAt (P.h0 value) st h src)
    (hf : P.decided value st h src) :
    lsKeyAt P value st h src cnt = P.dkey value st h src cnt := by
  rw [lsKeyAt, if_neg hA, if_neg (not_not.mpr hd), if_neg (not_not.mpr hh),
      if_neg (not_not.mpr hc),
    if_neg (not_not.mpr hf)]

theorem lsTask_decide (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
      (hc : CoveredAt (P.h0 value) st h src)
    (hf : P.decided value st h src) :
    lsTaskAt P value st h src cnt = P.dtask st h src := by
  rw [lsTaskAt, if_neg hA, if_neg (not_not.mpr hd), if_neg (not_not.mpr hh),
      if_neg (not_not.mpr hc),
    if_neg (not_not.mpr hf)]

theorem pPhase_lsKey_covered (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src)
    (hc : CoveredAt (P.h0 value) st h src) :
    pPhase (lsKeyAt P value st h src cnt) ≤ 1 := by
  by_cases hf : P.decided value st h src
  · rw [lsKey_decide hA hd hh hc hf, P.dkey_phase]; exact Nat.zero_le _
  · rw [lsKey_fetch hA hd hh hc hf,
      P.fkey_phase value st h src cnt (Nat.pos_of_ne_zero hA)]

theorem pA_lsKey :
    pA (lsKeyAt P value st h src cnt) = Task.aComp st h src cnt := by
  by_cases hA : Task.aComp st h src cnt = 0
  · rw [lsKeyAt, if_pos hA]; exact hA.symm
  by_cases hd : P.done value st (nextKey st h src)
  · by_cases hh : P.holder value st h src
    · by_cases hc : CoveredAt (P.h0 value) st h src
      · by_cases hf : P.decided value st h src
        · rw [lsKey_decide hA hd hh hc hf]; exact P.dkey_pA value st h src cnt
        · rw [lsKey_fetch hA hd hh hc hf]; exact P.fkey_pA value st h src cnt
      · rw [lsKey_cover hA hd hh hc]; rfl
    · rw [lsKey_ghost hA hd hh]; exact P.gkey_pA value st h src cnt
  · rw [lsKey_views hA hd]; exact P.vkey_pA value st h src cnt

theorem pPhase_lsKey_held (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) (hh : P.holder value st h src) :
    pPhase (lsKeyAt P value st h src cnt) ≤ 2 := by
  by_cases hc : CoveredAt (P.h0 value) st h src
  · exact Nat.le_trans (pPhase_lsKey_covered hA hd hh hc) (by decide)
  · rw [lsKey_cover hA hd hh hc]; exact Nat.le_refl _

theorem pPhase_lsKey_decided (hA : Task.aComp st h src cnt ≠ 0)
    (hd : P.done value st (nextKey st h src)) :
    pPhase (lsKeyAt P value st h src cnt) ≤ 3 := by
  by_cases hh : P.holder value st h src
  · exact Nat.le_trans (pPhase_lsKey_held hA hd hh) (by decide)
  · rw [lsKey_ghost hA hd hh, P.gkey_phase]

theorem lsLess_post {st' : State P1 P2}
    (e : Task.aComp st' h src cnt = Task.aComp st h src cnt)
    (hlt : pPhase (lsKeyAt P value st' h src cnt) <
      pPhase (lsKeyAt P value st h src cnt)) :
    lsLess (lsKeyAt P value st' h src cnt) (lsKeyAt P value st h src cnt) :=
  lex_lt_at1 (by rw [pA_lsKey, pA_lsKey, e]) hlt

end Pure

def StepPre (P : LsParams P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (cnt : ProtocolDefinitions.Counter) :
    Prop :=
  InvarLive wf pcall0 crypto codec st ∧ P.extra reqValue st ∧
    LogFacts.QV pcall0 crypto codec st tr qy ∧
    InvarAuthStep.TargetCtx st tr.base ∧ DeliverCase st h src ∧
    cnt = Task.frontierOf st h src

def CoverOpen (P : LsParams P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (cnt : ProtocolDefinitions.Counter) :
    Prop :=
  AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
  CoveredAt (P.h0 reqValue) (nextState wf pcall0 crypto codec st tr qy) h src ∨
  lsLess (keyCover P (nextState wf pcall0 crypto codec st tr qy) h src cnt)
    (keyCover P st h src cnt) ∨
  (keyCover P (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      keyCover P st h src cnt ∧
    P.coverTask (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      P.coverTask st h src cnt ∧
    ¬ ChildFair wf pcall0 crypto codec st tr qy (P.coverTask st h src cnt))

structure LsLiveOpen (P : LsParams P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop where
  viewsStep : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    ¬ P.done reqValue st (nextKey st h src) →
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt <
      Task.aComp st h src cnt ∨
    (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        Task.aComp st h src cnt ∧
      nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
        nextKey st h src ∧
      P.done reqValue (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src)) ∨
    lsLess (P.vkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src
        cnt)
      (P.vkey reqValue st h src cnt) ∨
    (P.vkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        P.vkey reqValue st h src cnt ∧
      P.vtask (nextState wf pcall0 crypto codec st tr qy) h src =
        P.vtask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (P.vtask st h src))
  doneKept : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    P.done reqValue (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src)
  ghostStep : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    0 < Task.aComp st h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    ¬ P.holder reqValue st h src →
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt <
      Task.aComp st h src cnt ∨
    P.holder reqValue (nextState wf pcall0 crypto codec st tr qy) h src ∨
    lsLess (P.gkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src
        cnt)
      (P.gkey reqValue st h src cnt) ∨
    (P.gkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        P.gkey reqValue st h src cnt ∧
      P.gtask (nextState wf pcall0 crypto codec st tr qy) h src =
        P.gtask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (P.gtask st h src))
  holderKept : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    P.holder reqValue st h src →
    P.holder reqValue (nextState wf pcall0 crypto codec st tr qy) h src
  cover : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    0 < Task.aComp st h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    P.holder reqValue st h src →
    ¬ CoveredAt (P.h0 reqValue) st h src →
    CoverOpen P wf pcall0 params crypto codec st tr qy h src cnt
  fetchStep : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    0 < Task.aComp st h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    P.holder reqValue st h src →
    CoveredAt (P.h0 reqValue) st h src →
    ¬ P.decided reqValue st h src →
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    P.decided reqValue (nextState wf pcall0 crypto codec st tr qy) h src ∨
    lsLess (P.fkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src
        cnt)
      (P.fkey reqValue st h src cnt) ∨
    (P.fkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        P.fkey reqValue st h src cnt ∧
      P.ftask (nextState wf pcall0 crypto codec st tr qy) h src =
        P.ftask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (P.ftask st h src))
  decideStep : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    0 < Task.aComp st h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    P.holder reqValue st h src →
    CoveredAt (P.h0 reqValue) st h src →
    P.decided reqValue st h src →
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    lsLess (P.dkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src
        cnt)
      (P.dkey reqValue st h src cnt) ∨
    (P.dkey reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        P.dkey reqValue st h src cnt ∧
      P.dtask (nextState wf pcall0 crypto codec st tr qy) h src =
        P.dtask st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (P.dtask st h src))
  decidedKept : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    CoveredAt (P.h0 reqValue) st h src →
    P.decided reqValue st h src →
    P.decided reqValue (nextState wf pcall0 crypto codec st tr qy) h src
  coveredKept : ∀ st tr qy h src cnt,
    StepPre P wf pcall0 crypto codec st tr qy h src cnt →
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src →
    P.done reqValue st (nextKey st h src) →
    CoveredAt (P.h0 reqValue) st h src →
    CoveredAt (P.h0 reqValue) (nextState wf pcall0 crypto codec st tr qy) h src

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL))

theorem step_deliver_at (P : LsParams P1 P2)
    (ho : LsLiveOpen P wf pcall0 params crypto codec) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2))
    (qy : Option Query)
    (hpre : StepPre P wf pcall0 crypto codec st tr qy h src cnt) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    lsLess
      (lsKeyAt P reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (lsKeyAt P reqValue st h src cnt) ∨
    (lsKeyAt P reqValue (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        lsKeyAt P reqValue st h src cnt ∧
      lsTaskAt P reqValue (nextState wf pcall0 crypto codec st tr qy) h src
          cnt = lsTaskAt P reqValue st h src cnt ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        (lsTaskAt P reqValue st h src cnt)) := by
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt
      st tr qy (Nat.le_of_eq hpre.2.2.2.2.2.symm) hA)
  have hpos : 0 < Task.aComp st h src cnt := Nat.pos_of_ne_zero hA
  by_cases hk : nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src
  swap
  · refine Or.inr (Or.inl (lex_lt_at0 ?_))
    rw [pA_lsKey, pA_lsKey]
    exact aComp_lt_of_nextKey_change wf pcall0 crypto codec st tr qy h src cnt
      hpos hk
  have hA' := aComp_eq_of_key wf pcall0 crypto codec st tr qy h src cnt hpos hk
  have hA'ne : Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src
      cnt ≠ 0 := by
    rw [hA']; exact hA
  by_cases hd : P.done reqValue st (nextKey st h src)
  · have hd' : P.done reqValue (nextState wf pcall0 crypto codec st tr qy)
        (nextKey (nextState wf pcall0 crypto codec st tr qy) h src) := by
      rw [hk]; exact ho.doneKept st tr qy h src cnt hpre hk hd
    by_cases hh : P.holder reqValue st h src
    · have hh' := ho.holderKept st tr qy h src cnt hpre hk hd hh
      by_cases hc : CoveredAt (P.h0 reqValue) st h src
      ·
        have hc' := ho.coveredKept st tr qy h src cnt hpre hk hd hc
        by_cases hf : P.decided reqValue st h src
        · have hf' := ho.decidedKept st tr qy h src cnt hpre hk hd hc hf
          rw [lsKey_decide hA hd hh hc hf, lsKey_decide hA'ne hd' hh' hc' hf',
            lsTask_decide hA hd hh hc hf, lsTask_decide hA'ne hd' hh' hc' hf']
          rcases ho.decideStep st tr qy h src cnt hpre hpos hk hd hh hc hf with
            h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
        · by_cases hf' : P.decided reqValue
              (nextState wf pcall0 crypto codec st tr qy) h src
          · refine Or.inr (Or.inl (lsLess_post hA' ?_))
            rw [lsKey_fetch hA hd hh hc hf, lsKey_decide hA'ne hd' hh' hc' hf',
              P.dkey_phase, P.fkey_phase _ _ _ _ _ hpos]
            exact Nat.zero_lt_one
          · rw [lsKey_fetch hA hd hh hc hf, lsKey_fetch hA'ne hd' hh' hc' hf',
              lsTask_fetch hA hd hh hc hf, lsTask_fetch hA'ne hd' hh' hc' hf']
            rcases ho.fetchStep st tr qy h src cnt hpre hpos hk hd hh hc hf with
              h1 | h1 | h1 | h1
            · exact Or.inl h1
            · exact absurd h1 hf'
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h1)
      ·
        by_cases hc' : CoveredAt (P.h0 reqValue)
            (nextState wf pcall0 crypto codec st tr qy) h src
        · refine Or.inr (Or.inl (lsLess_post hA' ?_))
          rw [lsKey_cover hA hd hh hc]
          exact Nat.lt_of_le_of_lt (pPhase_lsKey_covered hA'ne hd' hh' hc')
            (Nat.lt_succ_self 1)
        · rw [lsKey_cover hA hd hh hc, lsKey_cover hA'ne hd' hh' hc',
            lsTask_cover hA hd hh hc, lsTask_cover hA'ne hd' hh' hc']
          rcases ho.cover st tr qy h src cnt hpre hpos hk hd hh hc with
            h1 | h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd h1 hc'
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
    ·
      have hG := ho.ghostStep st tr qy h src cnt hpre hpos hk hd hh
      by_cases hh' : P.holder reqValue
          (nextState wf pcall0 crypto codec st tr qy) h src
      · refine Or.inr (Or.inl (lsLess_post hA' ?_))
        rw [lsKey_ghost hA hd hh, P.gkey_phase]
        exact Nat.lt_of_le_of_lt (pPhase_lsKey_held hA'ne hd' hh') (by decide)
      · rw [lsKey_ghost hA hd hh, lsKey_ghost hA'ne hd' hh', lsTask_ghost hA hd hh,
          lsTask_ghost hA'ne hd' hh']
        rcases hG with h1 | h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (lex_lt_at0 (by
            rw [P.gkey_pA reqValue, P.gkey_pA reqValue]; exact h1)))
        · exact absurd h1 hh'
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
  ·
    have hD := ho.viewsStep st tr qy h src cnt hpre hd
    by_cases hd' : P.done reqValue (nextState wf pcall0 crypto codec st tr qy)
        (nextKey (nextState wf pcall0 crypto codec st tr qy) h src)
    · refine Or.inr (Or.inl (lsLess_post hA' ?_))
      rw [lsKey_views hA hd, P.vkey_phase]
      exact Nat.lt_of_le_of_lt (pPhase_lsKey_decided hA'ne hd') (by decide)
    · rw [lsKey_views hA hd, lsKey_views hA'ne hd', lsTask_views hA hd,
        lsTask_views hA'ne hd']
      rcases hD with h1 | h1 | ⟨_, _, h1⟩ | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (lex_lt_at0 (by
          rw [P.vkey_pA reqValue, P.vkey_pA reqValue]; exact h1)))
      · rw [hk] at hd'; exact absurd h1 hd'
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)

theorem step_deliver (P : LsParams P1 P2)
    (ho : LsLiveOpen P wf pcall0 params crypto codec) (h src : NodeID)
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2))
    (qy : Option Query) (hinv : InvarLive wf pcall0 crypto codec st)
    (hx : P.extra reqValue st) (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hT : InvarAuthStep.TargetCtx st tr.base) (hD : DeliverCase st h src) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src ≠
      nextKey st h src ∨
    lsLess (lsKey P reqValue (nextState wf pcall0 crypto codec st tr qy) h src)
      (lsKey P reqValue st h src) ∨
    (lsKey P reqValue (nextState wf pcall0 crypto codec st tr qy) h src =
        lsKey P reqValue st h src ∧
      lsTask P reqValue (nextState wf pcall0 crypto codec st tr qy) h src =
        lsTask P reqValue st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        (lsTask P reqValue st h src)) := by
  by_cases hk : nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      nextKey st h src
  swap
  · exact Or.inr (Or.inl hk)
  have ef : Task.frontierOf (nextState wf pcall0 crypto codec st tr qy) h src =
      Task.frontierOf st h src := by
    rw [← expectedAt_eq, ← expectedAt_eq]; exact congrArg Prod.snd hk
  have hs := step_deliver_at wf pcall0 params crypto codec P ho h src
    (Task.frontierOf st h src) st tr qy ⟨hinv, hx, hqv, hT, hD, rfl⟩
  unfold lsKey lsTask
  rw [ef]
  rcases hs with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

end Steps

end LiveTaskLS

end HotStuffLogServiceRestriction
