import Lib4H.HotStuffLogService.ProposalFresh
import Lib4H.HotStuffLogService.LiveInvarNoGap

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveResolve

open AheadCount

theorem releaseKey_held {k : Key} (node : AbstractRClients.Node) (key : Key)
    (h : k ∈ node.held) (hne : k ≠ key) : k ∈ (AbstractRClients.releaseKey node key).held := by
  unfold AbstractRClients.releaseKey
  split
  · simp only [Dafny.Map.mem_erase]; exact ⟨hne, h⟩
  · exact h

theorem release_held {k : Key} (keys : List Key) :
    ∀ (node : AbstractRClients.Node), k ∈ node.held → k ∉ keys →
      k ∈ (AbstractRClients.release node keys).held := by
  induction keys with
  | nil => intro node h _; exact h
  | cons x xs ih =>
    intro node h hn
    show k ∈ (AbstractRClients.release (AbstractRClients.releaseKey node x) xs).held
    exact ih _ (releaseKey_held node x h (fun e => hn (e ▸ List.mem_cons_self)))
      (fun hm => hn (List.mem_cons_of_mem _ hm))

theorem unflightDecided_held {k : Key} (node : AbstractRClients.Node)
    (d : Option (Nat × Option Key)) (h : k ∈ node.held) :
    k ∈ (AbstractRClients.unflightDecided node d).held := by
  unfold AbstractRClients.unflightDecided
  split <;> exact h

variable {Nonce : Type}

theorem held_node2 (st : AbstractRClients.State) (ctx : RClientsAPI.Context)
    (node : AbstractRClients.Node) {k0 : Key} (h : k0 ∈ node.held)
    (hr : k0 ∉ (AbstractRClients.stepped st.extra.params node ctx).2.2) :
    k0 ∈ (AbstractRClients.unflightDecided (AbstractRClients.release node
      (AbstractRClients.stepped st.extra.params node ctx).2.2)
      (ctx.decided ())).held :=
  unflightDecided_held _ _ (release_held _ _ h hr)

theorem not_admits_of_held (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (node : AbstractRClients.Node)
    {k0 : Key} (h : k0 ∈ node.held) (hr : ¬ ReleasesAt st tr node k0) :
    ¬ AdmitsAt pcall crypto st tr node k0 := by
  intro ha
  unfold AdmitsAt admittedAt at ha
  unfold ReleasesAt at hr
  split at ha
  · rename_i dest ctx l heq
    rw [heq] at hr
    split at ha
    · cases ha
    · dsimp only at ha
      split at ha
      · rename_i hok
        cases hoc : AbstractRClients.offered pcall ctx
            (EnumeratedNetwork.transitionEvent crypto tr.base) with
        | none => rw [hoc] at hok; exact hok
        | some c =>
          rw [hoc] at ha hok
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          exact hok.2.1 (held_node2 st ctx node h hr)
      · cases ha
  · cases ha

variable {M CS P1 P2 : Type}

def HeldOfArrivals (st : State P1 P2) : Prop :=
  ∀ id node, HonestNode st.nodes id node → ∀ k, k ∈ node.second.arrivals → k ∈ node.second.held

end LiveResolve

end HotStuffLogServiceRestriction
