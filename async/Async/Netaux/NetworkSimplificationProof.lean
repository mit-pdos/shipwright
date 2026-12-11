import Async.Netaux.NetworkSimplification
import Framework.Principle.SimpleInductiveProof

open Async.Network (Cryptosystem LazySignature Buffer)

namespace Async.NetworkSimplification

theorem schedHandle_facts {Argument Nonce : Type} (sched : Network.Schedule)
    (trans : Network.Transition Argument Nonce) :
    (Network.schedHandle sched trans).pendingm ⊆ sched.pendingm := by
  unfold Network.schedHandle
  split
  · exact Finset.sdiff_subset
  · exact subset_refl _

theorem nextState_facts {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce) (st : Network.State Node)
    (trans : Network.Transition Context Nonce) :
    (Network.nextState crypto addr handle st trans).nodes.length =
      st.nodes.length := by
  unfold Network.nextState
  split
  · split <;> rfl
  · split
    next g _ _ =>
      cases g
      rfl
    next dest ctx l _ _ => exact List.length_set ..

theorem next_sched {Node Context Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce) (st : Network.State Node)
    (trans : Network.Transition Context Nonce) :
    (Network.next crypto addr handle st trans).sched =
      Network.schedHandle st.sched trans ∨
    (∃ buf src, (Network.next crypto addr handle st trans).sched =
      Network.schedTransmit crypto addr (Network.schedHandle st.sched trans) buf
        src) := by
  rcases trans with g | ⟨dest, ctx, l⟩
  · cases g
    left
    by_cases h : Network.TransitionOk st
        (Network.Transition.global (Context := Context) (Nonce := Nonce) .noop)
    · simp [Network.next, Network.nextState, h, Network.schedHandle]
    · simp [Network.next, Network.nextState, h, Network.schedHandle]
  · by_cases h : Network.TransitionOk st
        (Network.Transition.local_ (Nonce := Nonce) dest ctx l)
    · right
      simp only [Network.next, Network.nextState, h,
          not_true_eq_false, dite_false]
      exact ⟨_, _, rfl⟩
    · left
      cases l <;> simp [Network.next, Network.nextState, h, Network.schedHandle]

theorem schedHandle_message_fair {Node Context Nonce : Type}
    (st : Network.State Node)
    (trans : Network.Transition Context Nonce) (mevt : Network.MessageEvent)
    (h : Network.Fair (.messageF mevt) st trans) :
    mevt ∉ (Network.schedHandle st.sched trans).pendingm := by
  rcases trans with g | ⟨dest, ctx, l⟩
  · exact h.elim
  · cases l with
    | message src msg presigs =>
      obtain ⟨_, h1, h2, h3, h5⟩ := h
      simp only [Network.schedHandle, Finset.mem_sdiff, Finset.mem_singleton,
          not_and, not_not]
      intro _
      subst h1 h2 h3
      rw [h5]
    | _ => exact h.elim

theorem presigs_of {Nonce : Type} (sigs : List LazySignature) (nonce : Nonce) :
    Network.presigsMessages (sigs.map (fun s => (s, nonce))) = sigs := by
  apply List.ext_getElem <;> simp [Network.presigsMessages, Dafny.Seq.gen]

theorem terminal_fair_of {Node Context Nonce : Type} (task : Network.Task)
    (st : Network.State Node) (trans tr0 : Network.Transition Context Nonce)
    (h : TerminalSpec.Fair Network.Fair task st trans)
    (h0 : Network.Fair task st tr0) : Network.Fair task st trans := by
  rcases h with h | h
  · exact h
  · exact absurd h0 (h tr0)

theorem message_witness {Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (st : Network.State Node) (e : Network.MessageEvent)
    (he : e ∈ st.sched.pendingm) :
    ∃ tr0 : Network.Transition Context Nonce,
      Network.Fair (.messageF e) st tr0 :=
  ⟨.local_ e.dest Classical.ofNonempty (.message e.src e.msg
      (e.sigs.map (fun s => (s, (Classical.ofNonempty : Nonce))))),
    he, rfl, rfl, rfl, presigs_of _ _⟩

theorem fair_other {Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (atask : Network.Task) (st : Network.State Node)
    (trans : Network.Transition Context Nonce)
    (h : TerminalSpec.Fair Network.Fair atask st trans) :
    SimpleNetwork.Fair atask st trans := by
  cases atask with
  | messageF e =>
    intro he
    obtain ⟨tr0, h0⟩ :=
        message_witness (Context := Context) (Nonce := Nonce) st e he
    have hf := terminal_fair_of _ _ _ _ h h0
    rcases trans with g | ⟨dest, ctx, l⟩
    · exact hf.elim
    · cases l with
      | message src msg presigs => exact hf.2
      | _ => exact hf.elim

theorem soundness {Parameters Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (prog : Network.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (params : List (Option Parameters)) : Refines prog crypto addr params := by
  refine ⟨Orders.natNatThen_spec _ Orders.nat_spec, ?_, ?_, ?_⟩
  ·
    intro st h
    exact ⟨trivial, h⟩
  ·
    intro st trans
    dsimp only [SimpleInductive.RefinesLocal]
    exact fun _ => ⟨trivial, rfl⟩
  ·
    intro atask st trans
    dsimp only [SimpleInductive.RefinesTask]
    intro _
    by_cases hf : TerminalSpec.Fair Network.Fair atask st trans
    · exact Or.inl (fair_other atask st trans hf)
    · right; right
      exact ⟨hf, rfl, rfl⟩

end Async.NetworkSimplification
