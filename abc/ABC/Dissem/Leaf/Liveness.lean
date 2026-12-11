import ABC.Dissem.Leaf.Refinement

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.DissemRemoveNetwork

def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (task : AbstractDissem.Task) (st : Network.State Node) :
    (Nat × Nat) × Network.Task :=
  match task with
  | .notifyF i => ((0, 0), .messageF (wakeEvent codec i))
  | .recordF i =>
    match proposalOf st.nodes (leaderOf params) with
    | some v => ((0, 0), .messageF (proposeEvent codec (leaderOf params) v i))
    | none => ((0, 0), .messageF (wakeEvent codec i))

structure Mono (n n' : Node) : Prop where
  proposed : ∀ w, n.proposed = some w → n'.proposed = some w
  recorded : ∀ w, n.recorded = some w → n'.recorded = some w

theorem node_fwd {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition DissemAPI.Context Nonce) (j : NodeID) (nj : Node)
    (h : HonestNode st.nodes j nj) :
    ∃ nj',
      HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes j
      nj' ∧ Mono nj nj' := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    rw [nextState_eq crypto codec st addr dest ctx l n hn]
    by_cases hj : j = dest
    · subst hj
      rw [h.unique hn]
      refine ⟨_, (ABCLemmas.honestNode_set hn.lt).2 (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
      · intro w hw
        simp only [after]; rw [stepNode_proposed]
        exact propNode_proposed_some n _ w hw
      · intro w hw
        exact stepNode_recorded_some codec n _ w hw
    · exact ⟨nj, (ABCLemmas.honestNode_set hn.lt).2 (Or.inr ⟨hj, h⟩),
        fun _ h => h, fun _ h => h⟩
  · rw [(ABCLemmas.nextState_frame crypto addr (handler codec) st tr
      (ABCLemmas.not_ok_cases st tr hc)).1]
    exact ⟨nj, h, fun _ h => h, fun _ h => h⟩

theorem act_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition DissemAPI.Context Nonce) (i : NodeID)
    (ni ni' : Node) (hi : HonestNode st.nodes i ni) (hi' : HonestNode
      (Network.nextState crypto addr (handler codec) st tr).nodes i
      ni') : AbstractDissem.nextNode (interp codec params st)
      ({ base := tr,
         abs := interpretTransition crypto codec params st tr } :
        AbstractDissem.Transition Nonce) i (absNode ni) = absNode ni' := by
  have h := congrArg (fun l => l[i]?) (nextNodes crypto hinv params st tr hI)
  simp only [AbstractDissem.next_getElem?, interp_nodes, List.getElem?_map] at h
  unfold HonestNode at hi hi'
  rw [hi, hi'] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem not_fair {Nonce : Type} (st : Network.State Node)
    (tr : Network.Transition DissemAPI.Context Nonce)
    (e : Network.MessageEvent) (he : e ∈ st.sched.pendingm)
    (hd : ¬ ABCLemmas.Delivers tr e) :
    ¬ SimpleNetwork.Fair (.messageF e) st tr := by
  rw [ABCLemmas.fair_iff]
  intro h
  exact hd (h he)

def Progress {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (st : Network.State Node) (tr : Network.Transition DissemAPI.Context Nonce)
    (atask : AbstractDissem.Task) : Prop :=
  let st' := Network.nextState crypto addr (handler codec) st tr
  AbstractDissem.Fair atask (interp codec params st)
      ({ base := tr,
         abs := interpretTransition crypto codec params st tr } :
        AbstractDissem.Transition Nonce) ∨
    Orders.NatNat (measure_ crypto codec params atask st').1
      (measure_ crypto codec params atask st).1 ∨
    (¬ SimpleNetwork.Fair (measure_ crypto codec params atask st).2 st tr ∧
      (measure_ crypto codec params atask st).1 =
        (measure_ crypto codec params atask st').1 ∧
      (measure_ crypto codec params atask st).2 =
        (measure_ crypto codec params atask st').2)

theorem task_notify {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition DissemAPI.Context Nonce) (i : NodeID) :
    Progress crypto addr codec params st tr (.notifyF i) := by
  unfold Progress
  simp only [measure_]
  by_cases hen : AbstractDissem.NotifyEnabled (interp codec params st) i
  · obtain ⟨a, ha, hc, hnf⟩ := hen
    obtain ⟨ni, hni, rfl⟩ := honest_interp_inv codec params st i a ha
    simp only [absNode] at hc hnf
    obtain ⟨ni', hni', -⟩ := node_fwd crypto (addr := addr) codec st tr i ni hni
    by_cases hact : ni'.notified = true
    · left
      intro _
      refine ⟨absNode ni, honest_interp codec params st i ni hni, ?_⟩
      rw [act_eq crypto hinv params st hI tr i ni ni' hni hni']
      exact hact
    · right; right
      refine ⟨not_fair st tr _ (hI.pendWake i ni hni hc hnf) ?_, trivial,
        trivial⟩
      intro hdl
      obtain ⟨ctx, l, htr⟩ := ABCLemmas.delivers_local hdl
      simp only [wakeEvent] at htr
      subst htr
      rcases l with _ | ⟨src, msg, presigs⟩
      · exact hdl.elim
      rw [nextState_eq crypto codec st addr i ctx _ ni hni] at hni'
      have hn' := hni'.unique
        ((ABCLemmas.honestNode_set hni.lt).2 (Or.inl ⟨rfl, rfl⟩))
      subst hn'
      apply hact
      simp only [after]
      rw [stepNode_notified]
      simp [inpAt, ABCLemmas.inp, Network.transitionEvent, hc]
  · left; intro h; exact absurd h hen

theorem task_record {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (tr : Network.Transition DissemAPI.Context Nonce) (i : NodeID) :
    Progress crypto addr codec params st tr (.recordF i) := by
  unfold Progress
  by_cases hen : AbstractDissem.RecordEnabled (interp codec params st) i
  · obtain ⟨hl, hp, a, ha, hr⟩ := hen
    obtain ⟨nl, hnl⟩ := (honestLeader_iff codec params st).1 hl
    rw [interp_extra] at hp
    simp only [interpretExtra, proposalOf_honest hnl] at hp
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
    obtain ⟨ni, hni, rfl⟩ := honest_interp_inv codec params st i a ha
    simp only [absNode] at hr
    obtain ⟨ni', hni', -⟩ := node_fwd crypto (addr := addr) codec st tr i ni hni
    obtain ⟨nl', hnl', hmono⟩ :=
        node_fwd crypto (addr := addr) codec st tr _ nl hnl
    by_cases hact : ni'.recorded.isSome = true
    · left
      intro _
      refine ⟨absNode ni, honest_interp codec params st i ni hni, ?_⟩
      rw [act_eq crypto hinv params st hI tr i ni ni' hni hni']
      exact hact
    · right; right
      simp only [measure_, proposalOf_honest hnl, hv,
        proposalOf_honest hnl', hmono.proposed v hv]
      refine ⟨not_fair st tr _ (hI.pendPropose _ _ _ _ _ hnl hv hni hr) ?_,
        trivial, trivial⟩
      intro hdl
      obtain ⟨ctx, l, htr⟩ := ABCLemmas.delivers_local hdl
      simp only [proposeEvent] at htr
      subst htr
      rcases l with _ | ⟨src, msg, presigs⟩
      · exact hdl.elim
      obtain ⟨-, hsrc, hmsg, hsigs⟩ := hdl
      simp only [proposeEvent] at hsrc hmsg hsigs
      obtain ⟨nc, rfl⟩ := presigs_one presigs _ hsigs
      subst hsrc hmsg
      have hpar := hI.params_eq i ni hni
      have hll := hI.proposed _ _ _ hnl hv
      rw [nextState_eq crypto codec st addr i ctx _ ni hni] at hni'
      have hn' := hni'.unique
        ((ABCLemmas.honestNode_set hni.lt).2 (Or.inl ⟨rfl, rfl⟩))
      subst hn'
      apply hact
      simp only [after]
      rw [event_one]
      have hrec := deliver_propose crypto hinv st hI ctx ni hni v nc hr
        (by rw [hpar.1, hpar.2.2.1, ← hI.length]; exact hnl.lt)
        (by rw [hpar.1]; exact hll.2)
      rw [hpar.1] at hrec
      rw [hrec]; rfl
  · left; intro h; exact absurd h hen

theorem task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (hinv : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTask crypto addr codec params Orders.NatNat
      interpretExtra interpretNode interpretTransition measure_
      (fun codec params st => Invar crypto addr codec params st)
      (ProofBuilder.networkProgram DissemImplementation.leaf)
      (fun task st tr => AbstractDissem.Fair task st tr) (fun _ _ => True) := by
  intro atask st tr
  rintro ⟨hI, -⟩
  cases atask with
  | recordF i => exact task_record crypto hinv params st hI tr i
  | notifyF i => exact task_notify crypto hinv params st hI tr i

end Async.DissemRemoveNetwork
