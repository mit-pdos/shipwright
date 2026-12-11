import Lib4H.HotStuffLogService.ViewsHyps

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ViewsResidue

open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps

def HAr (node : AbstractRClients.Node) : Prop :=
  ∀ k, k ∈ node.arrivals → k ∈ node.held

theorem har_releaseKey {node : AbstractRClients.Node} (h : HAr node) (key : RClientsAPI.Key) :
    HAr (AbstractRClients.releaseKey node key) := by
  unfold AbstractRClients.releaseKey
  split
  · intro k hk
    have hk' : k ∈ RClientsImplementation.remove node.arrivals key := hk
    rw [remove_eq_filter] at hk'
    simp only [List.mem_filter, decide_eq_true_eq] at hk'
    show k ∈ node.held.erase key
    simp only [Dafny.Map.mem_erase]
    exact ⟨hk'.2, h k hk'.1⟩
  · exact h

theorem har_release (keys : List RClientsAPI.Key) :
    ∀ {node : AbstractRClients.Node}, HAr node → HAr (AbstractRClients.release node keys) := by
  induction keys with
  | nil => intro node h; exact h
  | cons x xs ih =>
    intro node h
    unfold AbstractRClients.release
    rw [List.foldl_cons]
    exact ih (har_releaseKey h x)

theorem har_unflightDecided {node : AbstractRClients.Node} (h : HAr node)
    (d : Option (Nat × Option RClientsAPI.Key)) :
    HAr (AbstractRClients.unflightDecided node d) := by
  unfold AbstractRClients.unflightDecided
  split <;> exact h

theorem har_admit {node : AbstractRClients.Node} (h : HAr node) (params expected
    wellformed oc) :
    HAr (AbstractRClients.admit_ params node expected wellformed oc) := by
  unfold AbstractRClients.admit_
  split
  · split
    · intro k hk
      have hk' : k ∈ node.arrivals ++ [_] := hk
      simp only [List.mem_append, List.mem_singleton] at hk'
      show k ∈ node.held.insert _ _
      simp only [Dafny.Map.mem_insert]
      rcases hk' with hk' | rfl
      · exact Or.inr (h k hk')
      · exact Or.inl rfl
    · exact h
  · exact h

theorem har_mark {node : AbstractRClients.Node} (h : HAr node) (p) :
    HAr (AbstractRClients.mark node p) := by
  unfold AbstractRClients.mark
  split
  · exact h
  · dsimp only
    split
    · split
      · exact h
      · exact h
    · exact h

theorem har_nextNode {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (h : HAr node) :
    HAr (AbstractRClients.nextNode pcall crypto st tr id node) := by
  unfold AbstractRClients.nextNode
  split
  · split
    · unfold AbstractRClients.nextNodeLocal
      split
      · split
        · exact h
        · exact har_mark (har_admit (har_unflightDecided (har_release _ h) _)
            _ _ _ _) _
      · exact h
    · exact h
  · exact h

variable {M CS P1 P2 Nonce : Type}

theorem heldOfArrivals_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : HeldOfArrivals st := by
  intro id n hn k hk
  rw [(node_init hi hn).2.2] at hk
  simp [AbstractRClients.initNode] at hk

theorem heldOfArrivals_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : HeldOfArrivals st) :
    HeldOfArrivals (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e]
  exact har_nextNode _ _ _ _ _ _ (h id n hn)

theorem noteDecided_sub {dec : Dafny.Map RClientsImplementation.Key SeqNum}
    {d : Option (Nat × Option RClientsAPI.Key)} {e : SeqNum}
    {x : RClientsAPI.Key} (h : x ∈ RClientsImplementation.noteDecided dec d e) :
    x ∈ dec ∨ ∃ s, d = some (s, some x) := by
  unfold RClientsImplementation.noteDecided at h
  dsimp only at h
  have h1 : ∀ (m : Dafny.Map RClientsImplementation.Key SeqNum) (P : RClientsAPI.Key → Bool),
      x ∈ (if (Dafny.Map.size m == 0) = true then m else Dafny.Map.filter m P) → x ∈ m := by
    intro m P hm
    split at hm
    · exact hm
    · exact ((Dafny.Map.mem_filter _ _ _).1 hm).1
  have h2 := h1 _ _ h
  rcases d with _ | ⟨s, _ | key⟩
  · exact Or.inl h2
  · exact Or.inl h2
  · rcases (Dafny.Map.mem_insert _ _ _ _).1 h2 with rfl | h2
    · exact Or.inr ⟨s, rfl⟩
    · exact Or.inl h2

def DQ (D : RClientsAPI.Key → Prop) (node : AbstractRClients.Node) : Prop :=
  ∀ x, x ∈ node.decided → D x

theorem dq_releaseKey {D : RClientsAPI.Key → Prop} {node : AbstractRClients.Node} (h : DQ D node)
    (key : RClientsAPI.Key) : DQ D (AbstractRClients.releaseKey node key) := by
  unfold AbstractRClients.releaseKey
  split
  · exact h
  · exact h

theorem dq_release {D : RClientsAPI.Key → Prop} (keys : List RClientsAPI.Key) :
    ∀ {node : AbstractRClients.Node}, DQ D node → DQ D (AbstractRClients.release node keys) := by
  induction keys with
  | nil => intro node h; exact h
  | cons x xs ih =>
    intro node h
    unfold AbstractRClients.release
    rw [List.foldl_cons]
    exact ih (dq_releaseKey h x)

theorem dq_unflightDecided {D : RClientsAPI.Key → Prop} {node : AbstractRClients.Node}
    (h : DQ D node) (d : Option (Nat × Option RClientsAPI.Key)) :
    DQ D (AbstractRClients.unflightDecided node d) := by
  unfold AbstractRClients.unflightDecided
  split <;> exact h

theorem dq_admit {D : RClientsAPI.Key → Prop} {node : AbstractRClients.Node}
    (h : DQ D node)
    (params expected wellformed oc) :
    DQ D (AbstractRClients.admit_ params node expected wellformed oc) := by
  unfold AbstractRClients.admit_
  split
  · split
    · exact h
    · exact h
  · exact h

theorem dq_mark {D : RClientsAPI.Key → Prop} {node : AbstractRClients.Node} (h : DQ D node) (p) :
    DQ D (AbstractRClients.mark node p) := by
  unfold AbstractRClients.mark
  split
  · exact h
  · dsimp only
    split
    · split
      · exact h
      · exact h
    · exact h

theorem dq_nextNode {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (D : RClientsAPI.Key → Prop) (h : DQ D node)
    (hrel : ∀ x, DecidesAt tr x → D x) :
    DQ D (AbstractRClients.nextNode pcall crypto st tr id node) := by
  unfold AbstractRClients.nextNode
  split
  · rename_i dest ctx l heq
    split
    · unfold AbstractRClients.nextNodeLocal
      simp only [heq]
      split
      · exact h
      · have h4 := dq_mark (dq_admit (dq_unflightDecided (dq_release
          (AbstractRClients.stepped st.extra.params node ctx).2.2 h)
          (ctx.decided ())) st.extra.params
          (ExecutionLedger.expected
            (AbstractRClients.stepped st.extra.params node ctx).1)
          ctx.wellformed (AbstractRClients.offered pcall ctx
            (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx l))))
          (ctx.proposed ())
        intro x hx
        rcases noteDecided_sub hx with hx | ⟨s, hs⟩
        · exact h4 x hx
        · apply hrel x; unfold DecidesAt; rw [heq]; exact ⟨s, hs⟩
    · exact h
  · exact h

def NodeDecidedSound (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2) :
    Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ x, x ∈ n.second.decided → DecidedKey value (Ex st) x

theorem nodeDecidedSound_init (value : ViewProof → ProtocolDefinitions.Value)
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : NodeDecidedSound value st := by
  intro id n hn x hx
  rw [(node_init hi hn).2.2] at hx
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hx

end ViewsResidue

end HotStuffLogServiceRestriction
