import ABC.Consensus.Edge.Steps

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ConsensusRestriction

theorem extra_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    interpretExtra codec (cnext crypto codec pc st tr qy) =
      AbstractConsensus.nextExtra (interp codec st)
        { base := tr.base,
          abs := interpretTransition crypto codec st tr qy } := by
  unfold interpretExtra
  rw [cnext_extra1]
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    rfl
  · by_cases hp : ∃ x, st.nodes[d]! = some x
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨q, hq, -, -⟩ := query_at crypto codec pc st ⟨.local_ d ctx l, abs⟩
        qy d ctx l x hqv rfl hx
      obtain ⟨l', hcb, -⟩ := child1_present crypto codec st
        ⟨.local_ d ctx l, abs⟩ qy d ctx l q rfl ⟨x, hx⟩ hq
      unfold AbstractDissem.nextExtra AbstractConsensus.nextExtra
      rw [hcb]
      simp only
      cases ctx.propose () with
      | none => rfl
      | some v =>
        simp only
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨h1.1, (honestLeader_iff codec st).2 h1.2.1, h1.2.2⟩ h2
        · exact absurd ⟨h2.1, (honestLeader_iff codec st).1 h2.2.1, h2.2.2⟩ h1
        · rfl
    · obtain ⟨c, l', hcb, -⟩ := child1_base crypto codec st
        ⟨.local_ d ctx l, abs⟩ qy d ctx l rfl
      have hno : ¬(d = st.extra.first.leader ∧
          AbstractDissem.HonestLeader (state1 st)) := by
        rintro ⟨hd, s, hs⟩
        have hs' : HonestNode (state1 st).nodes d s := by
          rw [hd]
          exact hs
        exact hp (present_of_state1 hs')
      have hD : AbstractDissem.nextExtra (state1 st)
          (child1 crypto codec st ⟨.local_ d ctx l, abs⟩ qy) =
            (state1 st).extra := by
        unfold AbstractDissem.nextExtra
        rw [hcb]
        simp only
        split
        · exact ite_eq_right (fun h => hno ⟨h.1, h.2.1⟩)
        · rfl
      have hC : AbstractConsensus.nextExtra (interp codec st)
          { base := Network.Transition.local_ d ctx l,
            abs := interpretTransition crypto codec st
              ⟨.local_ d ctx l, abs⟩ qy } = (interp codec st).extra := by
        unfold AbstractConsensus.nextExtra
        simp only
        split
        · exact ite_eq_right (fun h =>
            hno ⟨h.1, (honestLeader_iff codec st).1 h.2.1⟩)
        · rfl
      rw [hD, hC]
      rfl

theorem decidable_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (d : NodeID) (ctx : ConsensusAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l)
    (n : CSig.Node) (hn : HonestNode st.nodes d n)
    (hc : n.second.confirmed = none) (v : ByteArray)
    (h : (postAC crypto codec st tr qy d n.second).confirmed = some v) :
    AbstractConsensus.Decidable_ (interp codec st) v := by
  unfold postAC at h
  obtain ⟨s, hs, -, hconf, hsub⟩ := stepNode_confirmed_new _ _ _ _ _ v hc h
  have hx : st.nodes[d]! = some n := honestNode_iff_getElem!.1 hn
  obtain ⟨q, hq, hrec, -⟩ := query_at crypto codec pc st tr qy d ctx l n hqv hb
    hx
  obtain ⟨s', hs', -, hoff, -⟩ :=
    acStep_present crypto codec st tr qy d ctx l q hb ⟨n, hx⟩ hq
  rw [hs] at hs'
  cases hs'
  have hrecv : n.first.recorded = some v := by
    cases hns : n.second.submitted with
    | some w =>
      rw [AbstractAC.submitStep_submitted _ _ w hns] at hsub
      cases hsub
      exact hI.submitted_recorded d n hn _ hns
    | none =>
      unfold AbstractAC.submitStep at hsub
      rw [hns] at hsub
      split at hsub
      · rename_i w _ ho
        rw [← hrec, ← hoff, ho]
        exact hsub
      · rw [hns] at hsub
        cases hsub
  constructor
  · intro hl
    exact hI.dissem d n.first (honestNode_first hn) v hrecv
      ((honestLeader_iff codec st).1 hl)
  · intro hq' j nj v' hj hv'
    obtain ⟨x, hx', rfl⟩ := honestNode_of_abs hj
    have hc' := hI.ac.confirmed_confirmable j x.second (honestNode_second hx')
      v' hv'
    rw [interp_length, ← dishonest_eq codec st] at hq'
    refine AbstractAC.confirmable_unique (nodes2 st) v' v ?_ hc' hconf
    rw [nodes2_length]
    exact hq'

theorem nextNode_of_ac (ast : AbstractConsensus.State)
    (node x' : AbstractAC.Node)
    (hc : ∀ w, node.confirmed = some w → x'.confirmed = some w)
    (hn : node.notified = true → x'.notified = true)
    (hnew : node.notified = false → x'.notified = true →
      node.confirmed.isSome = true)
    (hdec : node.confirmed = none → ∀ v, x'.confirmed = some v →
      AbstractConsensus.Decidable_ ast v) :
    ({ decided := x'.confirmed, notified := x'.notified } :
        AbstractConsensus.Node) =
      AbstractConsensus.notifyStep
        { decide := x'.confirmed, notify := x'.notified }
        { decided := node.confirmed, notified := node.notified }
        (AbstractConsensus.decideStep ast
          { decide := x'.confirmed, notify := x'.notified }
          { decided := node.confirmed, notified := node.notified }) := by
  have hnot0 : node.confirmed = none → x'.notified = node.notified := by
    intro h0
    cases hnn : node.notified with
    | true => exact hn hnn
    | false =>
      cases hxn : x'.notified with
      | false => rfl
      | true =>
        have := hnew hnn hxn
        rw [h0] at this
        cases this
  unfold AbstractConsensus.notifyStep AbstractConsensus.decideStep
  cases hx' : x'.confirmed with
  | none =>
    have h0 : node.confirmed = none := by
      cases h : node.confirmed with
      | none => rfl
      | some w =>
        have := hc w h
        rw [hx'] at this
        cases this
    simp only [h0, Option.isSome_none, Bool.false_eq_true, and_false,
      ↓reduceIte, hnot0 h0]
  | some v =>
    cases h0 : node.confirmed with
    | none =>
      have hd := hdec h0 v hx'
      simp only [hd, and_self, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, and_false, hnot0 h0]
    | some w =>
      have hw := hc w h0
      rw [hx'] at hw
      cases hw
      simp only [reduceCtorEq, false_and, ↓reduceIte, Option.isSome_some,
        and_true]
      cases hxn : x'.notified with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hnn : node.notified with
        | false => rfl
        | true =>
          have := hn hnn
          rw [hxn] at this
          cases this

theorem node_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (id : NodeID) (n : CSig.Node) (hn : HonestNode st.nodes id n)
    (d : NodeID) (ctx : ConsensusAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    absNode (stepNode crypto codec st tr qy id n) =
      AbstractConsensus.nextNode (interp codec st)
        { base := tr.base, abs := interpretTransition crypto codec st tr qy }
        id (absNode n) := by
  by_cases hd : d = id
  · subst hd
    have hlbl : interpretTransition crypto codec st tr qy =
        { decide := (postAC crypto codec st tr qy d n.second).confirmed,
          notify := (postAC crypto codec st tr qy d n.second).notified } := by
      unfold interpretTransition
      rw [hb]
      simp only
      rw [show st.nodes[d]? = some (some n) from hn]
    rw [hlbl]
    unfold AbstractConsensus.nextNode
    simp only [hb, ↓reduceIte]
    unfold absNode stepNode
    exact nextNode_of_ac _ n.second _
      (fun w h => AbstractAC.stepNode_confirmed_mono _ _ _ _ _ w h)
      (fun h => stepNode_notified_mono _ _ _ _ _ h)
      (fun h1 h2 => stepNode_notified_new _ _ _ _ _ h1 h2)
      (fun h0 v hv =>
        decidable_at crypto codec pc st tr qy hI hqv d ctx l hb n hn h0 v hv)
  · unfold AbstractConsensus.nextNode
    simp only [hb, hd, ↓reduceIte]
    unfold absNode stepNode
    simp only
    rw [postAC_other crypto codec st tr qy d ctx l hb id hd]

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    Invar crypto codec (cnext crypto codec pc st tr qy) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cnext_nodes2]
    exact AbstractAC.inv_step _ _ _ hI.ac
  · rw [cnext_state1]
    exact AbstractDissem.inv_next _ _ hI.dissem
  · intro i x' hx' v hv
    obtain ⟨x0, hx0, rfl⟩ := cnext_honestNode crypto codec pc st tr qy i x' hx'
    show (AbstractDissem.nextNode (state1 st) (child1 crypto codec st tr qy) i
      x0.first).recorded = some v
    apply dissem_recorded_mono
    have hv' : (AbstractAC.stepNode crypto.threshold (nodes2 st)
        (acStep crypto codec st tr qy) i x0.second).submitted = some v := hv
    rcases stepNode_submitted_cases _ _ _ _ _ v hv' with h | ⟨s, hs, hsd, hso⟩
    · exact hI.submitted_recorded i x0 hx0 v h
    · obtain ⟨ctx, l, hb⟩ := acStep_some crypto codec st tr qy s hs
      rw [hsd] at hb
      have hx := honestNode_iff_getElem!.1 hx0
      obtain ⟨q, hq, hrec, -⟩ := query_at crypto codec pc st tr qy i ctx l x0
        hqv hb hx
      obtain ⟨s', hs', -, hoff, -⟩ :=
        acStep_present crypto codec st tr qy i ctx l q hb ⟨x0, hx⟩ hq
      rw [hs] at hs'
      cases hs'
      rw [← hrec, ← hoff, hso]
  · intro i x' hx' hnot
    obtain ⟨x0, hx0, rfl⟩ := cnext_honestNode crypto codec pc st tr qy i x' hx'
    show (AbstractAC.stepNode crypto.threshold (nodes2 st)
        (acStep crypto codec st tr qy) i x0.second).submitted.isSome = true
    have hnot' : (AbstractDissem.nextNode (state1 st)
        (child1 crypto codec st tr qy) i x0.first).notified = true := hnot
    rcases dissem_notified_cases _ _ _ _ hnot' with h | ⟨hrec, c, l', hb1⟩
    · have hs := hI.notified_submitted i x0 hx0 h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
      rw [AbstractAC.stepNode_submitted_mono _ _ _ _ _ w hw]
      rfl
    · obtain ⟨ctx, l, hb⟩ := child1_local crypto codec st tr qy i c l' hb1
      have hx := honestNode_iff_getElem!.1 hx0
      obtain ⟨q, hq, hrq, -⟩ := query_at crypto codec pc st tr qy i ctx l x0
        hqv hb hx
      obtain ⟨s, hs, hsd, hoff, -⟩ :=
        acStep_present crypto codec st tr qy i ctx l q hb ⟨x0, hx⟩ hq
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrec
      rw [hs]
      have := stepNode_submitted_isSome crypto.threshold (nodes2 st) s x0.second
        r (by rw [hoff, hrq, hr])
      rw [hsd] at this
      exact this

end Async.ConsensusRestriction
