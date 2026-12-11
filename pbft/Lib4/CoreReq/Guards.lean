import Lib4.CoreReq.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open Classical

namespace AbstractCoreReq

variable {Nonce : Type}

theorem exists2_honestNode_iff (nodes : List (Option Node)) (i j : Nat)
    (P : Node → Node → Prop) :
    (∃ a b, HonestNode nodes i a ∧ HonestNode nodes j b ∧ P a b) ↔
      (i < nodes.length ∧ nodes[i]!.isSome = true) ∧
        (j < nodes.length ∧ nodes[j]!.isSome = true) ∧
        P nodes[i]!.get! nodes[j]!.get! := by
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 ha
    obtain ⟨hl', hs', e'⟩ := honestNode_iff_get!.1 hb
    subst e e'
    exact ⟨⟨hl, hs⟩, ⟨hl', hs'⟩, hp⟩
  · rintro ⟨g, g', hp⟩
    exact ⟨_, _, honestNode_of_guard' g, honestNode_of_guard' g', hp⟩
where
  honestNode_of_guard' {id : Nat}
      (g : id < nodes.length ∧ nodes[id]!.isSome = true) :
      HonestNode nodes id nodes[id]!.get! :=
    honestNode_iff_get!.2 ⟨g.1, g.2, rfl⟩

theorem get_eq_get! (o : Option Node) (h : o.isSome = true) :
    o.get h = o.get! := by
  cases o <;> simp_all

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, ∀ h : id < nodes.length ∧ nodes[id]!.isSome = true,
        nodes[id]!.get h.2 = initNode := by
  simp only [InitNodes]
  constructor
  · intro h id g
    have := h id _ (honestNode_of_guard g)
    simpa using this
  · intro h id node hn
    have := h id hn.guard
    rw [hn.get hn.guard] at this
    exact this

theorem clocksOk_iff (st : State) : ClocksOk st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        ∃ h : id ∈ st.extra.clocks, st.time ≤
          st.extra.clocks.get id h + st.delay := by
  simp only [ClocksOk]
  exact forall_congr' fun id => forall_honest_iff st.nodes id _

theorem suspectEnabled_iff (st : State) (tr : Transition Nonce)
    (id : NodeID) (key : Key) (epoch : Nat) :
    SuspectEnabled st tr id key epoch ↔ (id < st.nodes.length ∧
      st.nodes[id]!.isSome = true ∧
      let node := st.nodes[id]!.get!
      node.epoch = epoch ∧
      node.suspected ≤ node.epoch ∧
      key ∈ node.held ∧
      (match tr.base with
        | .local_ d ctx _ => d = id → key.2 = ctx.expected key.1 ∧
            key ∉ ctx.executed
        | .global _ => True) ∧
      st.stable = true) := by
  unfold SuspectEnabled
  refine (exists_honestNode_iff_get! st.nodes id _).trans ?_
  try exact Iff.rfl

theorem gossipEnabled_iff (st : State) (tr : Transition Nonce)
    (src : NodeID) (dest : NodeID) (epoch : Nat) :
    GossipEnabled st tr src dest epoch ↔ (src < st.nodes.length ∧
      st.nodes[src]!.isSome = true ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true ∧ (st.nodes[src]!.get!).epoch = epoch ∧
      (st.nodes[dest]!.get!).epoch < epoch ∧ (st.nodes[src]!.get!).held.size > 0 ∧
      (match tr.base with
        | .local_ d ctx _ => d = dest →
            ctx.checkEpoch epoch (st.nodes[src]!.get!).ecert () = true
        | .global _ => True) ∧
      st.stable = true) := by
  unfold GossipEnabled
  refine (exists2_honestNode_iff st.nodes src dest _).trans ?_
  try simp only [and_assoc]
  try exact Iff.rfl

theorem queryValid_eq (pcall : PrivateCall)
    (codec : Codec.Bytes Message) (st : State)
    (id : NodeID) (evt : Event) (query : Query) :
    QueryValid pcall codec st id evt query =
      (if h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
        QueryValidHelper pcall st id evt query (st.nodes[id]!.get h.2) ∧
        (∀ msg : Runtime.Message, pcall.relay msg = relayOf codec msg) ∧
        (∀ msg : Runtime.Message, pcall.epochcert msg = epochCertOf codec msg)
      else
        True) := by
  unfold QueryValid
  rw [ifHonest_eq_ite_get!]
  by_cases h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · simp only [h, and_self, ↓reduceIte, ↓reduceDIte, get_eq_get! _ h.2]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

end AbstractCoreReq
