import Lib4H.Chain.Invar

open ProtocolDefinitions (View)
open Classical

namespace ChainedHotStuff

open AbstractChain (Block ParentOk Extends ChainWellFormed CommitsExtended)

structure NodeState where
  voted : View → Option Block
  lockView : Option View

structure State (N : Type) where
  certified : View → Option Block
  node : N → NodeState

def gpView (c : View → Option Block) (b : Block) : Option View :=
  match b.parentView with
  | none => none
  | some p => (c p).bind (·.parentView)

def maxO : Option View → Option View → Option View
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

def SafeNode (lock : Option View) (b : Block) : Prop :=
  match lock with
  | none => True
  | some l => ∃ pv, b.parentView = some pv ∧ l ≤ pv

def VoteOk {N : Type} (honest : N → Prop) (s : State N) (n : N) (v : View)
    (b : Block) : Prop :=
  honest n ∧ (∀ w, v ≤ w → (s.node n).voted w = none) ∧
  ParentOk s.certified v b ∧ SafeNode (s.node n).lockView b

def CertQuorum {N : Type} (honest : N → Prop) (Quorum : (N → Prop) → Prop)
    (s : State N) (v : View) (c : Block) : Prop :=
  ∃ Q, Quorum Q ∧ ∀ n, Q n → honest n → (s.node n).voted v = some c

def QuorumIntersect {N : Type} (honest : N → Prop)
    (Quorum : (N → Prop) → Prop) : Prop :=
  ∀ Q₁ Q₂, Quorum Q₁ → Quorum Q₂ → ∃ n, honest n ∧ Q₁ n ∧ Q₂ n

def NodeState.vote (c : View → Option Block) (ns : NodeState) (v : View)
    (b : Block) : NodeState :=
  { voted := fun w => if w = v then some b else ns.voted w
    lockView := maxO ns.lockView (gpView c b) }

def init (N : Type) : State N :=
  { certified := fun _ => none
    node := fun _ => { voted := fun _ => none, lockView := none } }

inductive Step {N : Type} (honest : N → Prop) (Quorum : (N → Prop) → Prop) :
    State N → State N → Prop where
  | vote (s : State N) (n : N) (v : View) (b : Block) :
      VoteOk honest s n v b →
      Step honest Quorum s
        { s with node := fun m => if m = n then (s.node n).vote s.certified v b
                                  else s.node m }
  | certify (s : State N) (v : View) (c : Block) :
      s.certified v = none → CertQuorum honest Quorum s v c →
      Step honest Quorum s
        { s with certified := AbstractChain.setAt s.certified v c }

inductive Reach {N : Type} (honest : N → Prop) (Quorum : (N → Prop) → Prop) :
    State N → Prop where
  | init : Reach honest Quorum (init N)
  | step (s s' : State N) : Reach honest Quorum s → Step honest Quorum s s' →
      Reach honest Quorum s'

def OneChain (c : View → Option Block) (u : View) : Prop := (c u).isSome = true

def TwoChain (c : View → Option Block) (u : View) : Prop :=
  OneChain c u ∧ ∃ b', c (u + 1) = some b' ∧ b'.parentView = some u

def ThreeChain (c : View → Option Block) (u : View) : Prop :=
  TwoChain c u ∧ ∃ b'', c (u + 2) = some b'' ∧ b''.parentView = some (u + 1)

def committedC (c : View → Option Block) (u : View) : Prop := ThreeChain c u

noncomputable def committedB (c : View → Option Block) (u : View) : Bool :=
  decide (committedC c u)

end ChainedHotStuff
