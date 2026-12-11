import Lib4H.Chained.Quorum

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChained

open AbstractChain (Block ParentOk setAt)
open ChainedHotStuff (SafeNode gpView maxO CertQuorum honestC quorumC ThreeChain)

structure Node where
  voted : View → Option Block
  lockView : Option View

def initNode : Node := { voted := fun _ => none, lockView := none }

structure ExtraState where
  certified : View → Option Block
  send : View → Option Block

abbrev State := ProofBuilder.AbstractState ExtraState Node

structure ExtraTransition where
  certify : Option (View × Block)
  send : Option (View × Block)

abbrev Transition (Ctx Nonce : Type) :=
  AbstractNetwork.Transition Ctx Nonce ExtraTransition

structure PrivateCall where
  msgProposal : Runtime.Message → Option (View × Block)

variable {Ctx Nonce : Type}

def proposalOf (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (tr : Transition Ctx Nonce) : Option (View × Block) :=
  match EnumeratedNetwork.transitionEvent crypto tr.base with
  | .message msg _ => pcall.msgProposal msg
  | _ => none

def toNS (n : Node) : ChainedHotStuff.NodeState := ⟨n.voted, n.lockView⟩

def projNodes (nodes : List (Option Node)) (i : Nat) :
    ChainedHotStuff.NodeState :=
  ifHonest nodes i toNS ⟨fun _ => none, none⟩

def projOf (c : View → Option Block) (nodes : List (Option Node)) :
    ChainedHotStuff.State Nat :=
  { certified := c, node := projNodes nodes }

def proj (st : State) : ChainedHotStuff.State Nat :=
  projOf st.extra.certified st.nodes

def VoteOkN (c : View → Option Block) (n : Node) (v : View) (b : Block) : Prop :=
  (∀ w, v ≤ w → n.voted w = none) ∧ ParentOk c v b ∧ SafeNode n.lockView b

def Node.vote (c : View → Option Block) (n : Node) (v : View) (b : Block) :
    Node :=
  { voted := fun w => if w = v then some b else n.voted w
    lockView := maxO n.lockView (gpView c b) }

noncomputable def nextNodeLocal (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State) (node : Node)
    (tr : Transition Ctx Nonce) : Node :=
  match proposalOf pcall crypto tr with
  | some (v, b) =>
    if VoteOkN st.extra.certified node v b then
      node.vote st.extra.certified v b
    else node
  | none => node

noncomputable def nextNode (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Ctx Nonce) (id : NodeID) (node : Node) :
    Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then nextNodeLocal pcall crypto st node tr else node
  | .global _ => node

noncomputable def nextExtra (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Ctx Nonce) : ExtraState :=
  let nodes' := ProofBuilder.nextNodes (nextNode pcall crypto) st tr
  let c := st.extra.certified
  let certified' : View → Option Block :=
    match tr.abs.certify with
    | some (v, b) =>
      if c v = none ∧
          CertQuorum (honestC nodes') (quorumC nodes') (projOf c nodes') v b
      then setAt c v b else c
    | none => c
  let send' : View → Option Block :=
    match tr.abs.send with
    | some (v, b) => if st.extra.send v = none then setAt st.extra.send v b
      else st.extra.send
    | none => st.extra.send
  { certified := certified', send := send' }

noncomputable def nextBase (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Ctx Nonce) : ExtraState :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ => nextExtra pcall crypto st tr) st.extra

def TickOk (_ : State) : Prop := True

noncomputable def next (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Ctx Nonce) : State :=
  ProofBuilder.next TickOk (nextBase pcall crypto) (nextNode pcall crypto) st tr

def Init (st : State) : Prop :=
  (∀ id node, HonestNode st.nodes id node → node = initNode) ∧
  (∀ w, st.extra.certified w = none) ∧
  (∀ w, st.extra.send w = none)

inductive Reachable (pcall : PrivateCall) (crypto : Cryptosystem Nonce) :
    State → Prop where
  | init (st : State) : Init st → Reachable pcall crypto st
  | step (st : State) (tr : Transition Ctx Nonce) : Reachable pcall crypto st →
      Reachable pcall crypto (next pcall crypto st tr)

noncomputable def nowCommitted (st st' : State) : Option View :=
  if h : ∃ u, ThreeChain st'.extra.certified u ∧
      ¬ ThreeChain st.extra.certified u then some (Classical.choose h)
  else none

def HighQCOk (st : State) : Option View → Prop
  | none => ∀ u, st.extra.certified u = none
  | some w => st.extra.certified w ≠ none ∧
      ∀ u, st.extra.certified u ≠ none → u ≤ w

end AbstractChained
