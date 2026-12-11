import Async.Link.Abstract
import Framework.Pbftaux.Spec.JoinNetwork2

open Async.Network (Cryptosystem LazySignature Buffer)
open Classical

namespace Async.JoinNetwork2Implementation

export _root_.JoinNetwork2Implementation (wellFoundedTrace less_side_measure0
  less_side_measure1 less_wellFounded)

noncomputable def localInput {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (st : Network.State Node) (dest : Nat) (ctx : Context)
    (l : Network.LocalTransition Nonce) :
    Runtime.Input Buffer Context LazySignature :=
  { sys := Network.procedures crypto (Network.honestNodes st.nodes)
      st.sched.signed st.sched.shared,
    env := ∅, ctx := ctx,
    evt :=
      Network.transitionEvent crypto (Network.Transition.local_ dest ctx l) }

theorem nextState_local_ok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce)
    (st : Network.State Node) (dest : Nat)
    (ctx : Context) (l : Network.LocalTransition Nonce)
    (hok : Network.TransitionOk st (.local_ dest ctx l)) (n : Node)
    (hn : st.nodes[dest]! = some n) :
    Network.nextState crypto addr handle st (.local_ dest ctx l) =
      { st with
        sched := Network.schedTransmit crypto
          addr (Network.schedHandle st.sched (.local_ dest ctx l))
          (handle n (localInput crypto st dest ctx l)).2 dest,
        nodes := st.nodes.set dest
            (some (handle n (localInput crypto st dest ctx l)).1) } := by
  unfold Network.nextState
  simp only [hok, not_true_eq_false, ↓reduceDIte]
  have e : ∀ (o : Option Node) (ho : o.isSome = true), o = some n →
      o.get ho = n := by intro o ho e; subst e; rfl
  rw [e _ _ hn]
  rfl

end Async.JoinNetwork2Implementation
