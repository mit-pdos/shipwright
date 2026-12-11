import Lib4H.Chain.Defs
import Framework.Measures

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

def SomeEnteredAt {P : Type} (st : State P) (w : View) : Prop :=
  ∃ id node, HonestNode st.nodes id node ∧ (viewNode node w).eproof.isSome = true

def FrontierBounded {P : Type} (st : State P) : Prop :=
  (∃ w, SomeEnteredAt st w) ∧ ∃ B, ∀ u, SomeEnteredAt st u → u ≤ B

noncomputable def frontier {P : Type} (st : State P) : View :=
  if h : FrontierBounded st then
    Nat.findGreatest (SomeEnteredAt st) (Nat.find h.2)
  else 0

theorem frontier_greatest {P : Type} (st : State P) (h : FrontierBounded st)
    (u : View) (hu : SomeEnteredAt st u) : u ≤ frontier st := by
  simp only [frontier, h, ↓reduceDIte]
  exact Nat.le_findGreatest (Nat.find_spec h.2 u hu) hu

theorem frontier_spec {P : Type} (st : State P) (h : FrontierBounded st) :
    SomeEnteredAt st (frontier st) := by
  obtain ⟨w, hw⟩ := h.1
  simp only [frontier, h, ↓reduceDIte]
  exact Nat.findGreatest_spec (Nat.find_spec h.2 w hw) hw

def leaderAt {P : Type} (st : State P) (u : View) : Option NodeID :=
  (st.extra u).map fun ex => AbstractHotStuffView.leader ex.params st.nodes.length

def honestLeader {P : Type} (st : State P) (u : View) : Prop :=
  ∃ id, leaderAt st u = some id ∧ ∃ node, HonestNode st.nodes id node

def Good {P : Type} (st : State P) (g : View) : Prop :=
  1 ≤ g ∧ honestLeader st (g - 1) ∧ honestLeader st g

noncomputable def pairDist {P : Type} (st : State P) (w : View) : Nat :=
  if h : ∃ d, Good st (w + d) then Nat.find h else 0

def Lacks {P : Type} (st : State P) (w : View) (id : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes id node ∧ (viewNode node w).nvrecv = false ∧
    (viewNode node w).ccert = none

def LacksCommit {P : Type} (st : State P) (w : View) (id : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes id node ∧ (viewNode node w).ccert = none

noncomputable def lack {P : Type} (st : State P) (w : View) : Nat :=
  (List.range st.nodes.length).countP fun id => decide (Lacks st w id)

noncomputable def lagger {P : Type} (st : State P) (w : View) : NodeID :=
  if h : ∃ id, Lacks st w id then Nat.find h else 0

noncomputable def uncommitted {P : Type} (st : State P) (w : View) : NodeID :=
  if h : ∃ id, LacksCommit st w id then Nat.find h else 0

def SyncOk {P : Type} (st : State P) : Prop :=
  st.stable = true → ∀ id node, HonestNode st.nodes id node →
    st.time ≤ (viewNode node 0).time + st.delay + 1

def slack (d : Nat) : Nat := 3 * d + 3

def StartBound {P : Type} (st : State P) (w : View) (T : Nat) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    if (viewNode node w).eproof.isSome then T ≤ (viewNode node w).start + slack st.delay
    else T ≤ (viewNode node w).time + slack st.delay

def Quiet {P : Type} (st : State P) (w : View) : Prop :=
  ¬ AbstractHotStuffView.ExistsSent (viewNodes st.nodes w)

def vdeadlineAt {P : Type} (st : State P) (u : View) : Nat :=
  ((st.extra u).bind (·.vdeadline)).getD 0

def VStable {P : Type} (st : State P) (u : View) : Prop :=
  ∃ ex, st.extra u = some ex ∧ ex.vstable = true

def Primed {P : Type} (st : State P) (W : View) : Prop :=
  Good st (W + 1) ∧ VStable st W ∧
  (∀ ex, st.extra (W + 1) = some ex → ex.cstable = true ∧ ex.send = none) ∧
  Quiet st (W + 1) ∧
  (AbstractHotStuffView.MajoritySent (viewNodes st.nodes W) →
    ¬ AbstractHotStuffView.AllNewViewDelivered (viewNodes st.nodes W) →
    ∃ T, (st.extra W).bind (·.vdeadline) = some T ∧ StartBound st (W + 1) T)

def RegionAt {P : Type} (st : State P) (w : View) : Prop :=
  (∃ ex, st.extra w = some ex ∧ ex.committing = true ∧ ex.cstable = true ∧
    ∃ v pf, ex.send = some (v, some pf)) ∧
  Quiet st w ∧
  ∀ id node, HonestNode st.nodes id node → (viewNode node w).eproof.isSome = true →
    st.time ≤ (viewNode node w).start + AbstractHotStuffView.committingTimer st.delay

def Pending {P : Type} (st : State P) (w : View) : Prop :=
  1 ≤ w ∧
  (∃ exc exp id node, st.extra w = some exc ∧ st.extra (w - 1) = some exp ∧
    leaderAt st w = some id ∧ HonestNode st.nodes id node ∧
    (viewNode node (w - 1)).nvrecv = false ∧
    exc.send = none ∧ exc.cstable = true ∧
    exp.vstable = true ∧ exp.vdeadline.isSome = true) ∧
  honestLeader st (w - 1) ∧
  StartBound st w (vdeadlineAt st (w - 1)) ∧ st.time ≤ vdeadlineAt st (w - 1) ∧
  Quiet st w

def leaderId {P : Type} (st : State P) (w : View) : NodeID := (leaderAt st w).getD 0

def LeaderEntered {P : Type} (st : State P) (w : View) : Prop :=
  ∀ id node, leaderAt st w = some id → HonestNode st.nodes id node →
    (viewNode node w).eproof.isSome = true

def PendingR {P : Type} (st : State P) (w : View) : Prop :=
  (∃ exc id node R T,
    st.extra w = some exc ∧ leaderAt st w = some id ∧ HonestNode st.nodes id node ∧
    (viewNode node w).eproof.isNone = true ∧ exc.entryreach id = some R ∧
    exc.send = none ∧ exc.cstable = true ∧
    R + 1 ≤ T ∧ StartBound st w T ∧ st.time ≤ T) ∧ Quiet st w

def togoBound {P : Type} (st : State P) : Nat := 2 * st.nodes.length + 1

noncomputable def togo {P : Type} (st : State P) (W : View) : Nat :=
  if h : ∃ d, d < togoBound st ∧ 1 ≤ d ∧ Good st (W + d) ∧ (d = 1 → Primed st W)
  then Nat.find h else togoBound st

def GoodP {P : Type} (st : State P) (p : NodeID) (g : View) : Prop :=
  leaderAt st g = some p ∧ ∃ node, HonestNode st.nodes p node

def PrimedP {P : Type} (st : State P) (p : NodeID) (W : View) : Prop :=
  GoodP st p (W + 1) ∧
  (∀ ex, st.extra (W + 1) = some ex → ex.cstable = true ∧ ex.send = none) ∧ Quiet st (W + 1)

def PendingRP {P : Type} (st : State P) (p : NodeID) (w : View) : Prop :=
  leaderAt st w = some p ∧ PendingR st w

def togoBoundP {P : Type} (st : State P) : Nat := st.nodes.length + 1

noncomputable def togoP {P : Type} (st : State P) (p : NodeID) (W : View) : Nat :=
  if h : ∃ d, d < togoBoundP st ∧ 1 ≤ d ∧ GoodP st p (W + d) then Nat.find h else togoBoundP st

noncomputable def anchor {P : Type} (st : State P) : NodeID :=
  if h : ∃ id, ∃ node, HonestNode st.nodes id node then Nat.find h else 0

noncomputable def measure {M P : Type} (_codec : Codec.Bytes (View × M))
    (_task : AbstractChain.Task) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  if ¬ st.stable = true then ((9, 0), .stabilizeF)
  else if ¬ SyncOk st then ((8, 0), .tickF)
  else if ¬ FrontierBounded st then ((0, 0), .stabilizeF)
  else
    let W := frontier st
    if RegionAt st W then ((1, 0), .extraF (W, .commitF (uncommitted st W)))
    else if PendingR st W then ((2, 0), .extraF (W, .relayF (leaderId st W)))
    else ((3, togo st W * (st.nodes.length + 1) + lack st W),
      .extraF (W, .terminateF (lagger st W)))

noncomputable def measureP {M P : Type} (_codec : Codec.Bytes (View × M)) (p : NodeID)
    (_task : AbstractChain.Task) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  if ¬ st.stable = true then ((9, 0), .stabilizeF)
  else if ¬ SyncOk st then ((8, 0), .tickF)
  else if ¬ FrontierBounded st then ((0, 0), .stabilizeF)
  else
    let W := frontier st
    if RegionAt st W then ((1, 0), .extraF (W, .commitF (uncommitted st W)))
    else if PendingRP st p W then ((2, 0), .extraF (W, .relayF (leaderId st W)))
    else ((3, togoP st p W * (st.nodes.length + 1) + lack st W),
      .extraF (W, .terminateF (lagger st W)))

noncomputable def measureAdv {M P : Type} (_codec : Codec.Bytes (View × M)) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  if ¬ st.stable = true then ((9, 0), .stabilizeF)
  else if ¬ SyncOk st then ((8, 0), .tickF)
  else if ¬ FrontierBounded st then ((0, 0), .stabilizeF)
  else ((3, lack st (frontier st)),
    .extraF (frontier st, .terminateF (lagger st (frontier st))))

end ChainRestriction
