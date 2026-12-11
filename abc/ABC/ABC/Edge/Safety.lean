import ABC.ABC.Edge.Steps

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ABCRestriction

theorem extra_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    interpretExtra codec (cnext crypto codec pc st tr qy) =
      AbstractABC.nextExtra (interp codec st)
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
      unfold AbstractConsensus.nextExtra AbstractABC.nextExtra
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
          AbstractConsensus.HonestLeader (state1 st)) := by
        rintro ⟨hd, s, hs⟩
        have hs' : HonestNode (state1 st).nodes d s := by
          rw [hd]
          exact hs
        exact hp (present_of_state1 hs')
      have hD : AbstractConsensus.nextExtra (state1 st)
          (child1 crypto codec st ⟨.local_ d ctx l, abs⟩ qy) =
            (state1 st).extra := by
        unfold AbstractConsensus.nextExtra
        rw [hcb]
        simp only
        split
        · exact ite_eq_right (fun h => hno ⟨h.1, h.2.1⟩)
        · rfl
      have hC : AbstractABC.nextExtra (interp codec st)
          { base := Network.Transition.local_ d ctx l,
            abs := interpretTransition crypto codec st
              ⟨.local_ d ctx l, abs⟩ qy } = (interp codec st).extra := by
        unfold AbstractABC.nextExtra
        simp only
        split
        · exact ite_eq_right (fun h =>
            hno ⟨h.1, (honestLeader_iff codec st).1 h.2.1⟩)
        · rfl
      rw [hD, hC]
      rfl

theorem decided_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (id : NodeID) (n : CSig.Node)
    (hn : HonestNode st.nodes id n) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    (postBC crypto codec st tr qy id n.first).decided =
      AbstractABC.nextDecided (interp codec st)
        { base := tr.base, abs := interpretTransition crypto codec st tr qy }
        id n.first.decided := by
  obtain ⟨c, l', hcb, -⟩ := child1_base crypto codec st tr qy d ctx l hb
  by_cases hd : d = id
  · subst hd
    have hlbl : interpretTransition crypto codec st tr qy =
        { bc := (postBC crypto codec st tr qy d n.first).decided,
          ac := acLabel crypto codec st tr qy } := by
      unfold interpretTransition
      rw [hb]
      simp only
      rw [show st.nodes[d]? = some (some n) from hn]
    rw [hlbl]
    unfold AbstractABC.nextDecided
    simp only [hb]
    cases h0 : n.first.decided with
    | some w =>
      have hw : (postBC crypto codec st tr qy d n.first).decided = some w :=
        bc_decided_mono _ _ _ _ w h0
      rw [hw]
      simp
    | none =>
      cases hp : (postBC crypto codec st tr qy d n.first).decided with
      | none => rfl
      | some v =>
        rcases AbstractConsensus.nextNode_decided _ _ _ _ v
            hp with h | ⟨-, hdv, -⟩
        · rw [h0] at h
          cases h
        · have hl : AbstractABC.HonestLeader (interp codec st) →
              (interp codec st).extra.proposal = some v := by
            intro hl
            exact hdv.1 ((honestLeader_iff codec st).1 hl)
          simp only [true_and]
          split_ifs
          rfl
  · have hpost : postBC crypto codec st tr qy id n.first = n.first := by
      unfold postBC AbstractConsensus.nextNode
      rw [hcb]
      simp [hd]
    rw [hpost]
    unfold AbstractABC.nextDecided
    simp only [hb]
    split <;> simp_all

theorem node_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (id : NodeID) (n : CSig.Node) (hn : HonestNode st.nodes id n)
    (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    absNode (stepNode crypto codec st tr qy id n) =
      AbstractABC.nextNode crypto.threshold (interp codec st)
        { base := tr.base, abs := interpretTransition crypto codec st tr qy }
        id (absNode n) := by
  unfold AbstractABC.nextNode
  rw [acNodes_interp]
  have h1 := stepNode_abc crypto codec pc st tr qy hqv id n hn
  have h2 := decided_step crypto codec st tr qy id n hn d ctx l hb
  unfold absNode stepNode
  simp only
  rw [h1, ← h2]

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    Invar crypto codec (cnext crypto codec pc st tr qy) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cnext_state1]
    exact AbstractConsensus.inv_next _ _ hI.bc
  · intro i x' hx' v hv
    obtain ⟨x0, hx0, rfl⟩ := cnext_honestNode crypto codec pc st tr qy i x' hx'
    show (postBC crypto codec st tr qy i x0.first).decided = some v
    apply bc_decided_mono
    have hv' : (AbstractAC.stepNode crypto.threshold (nodes2 st)
        (acStep crypto codec st tr qy) i x0.second).submitted = some v := hv
    rcases stepNode_submitted_cases _ _ _ _ _ v hv' with h | ⟨s, hs, hsd, hso⟩
    · exact hI.submitted_decided i x0 hx0 v h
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
    have hnot' : (postBC crypto codec st tr qy i x0.first).notified = true :=
      hnot
    rcases bc_notified_cases _ _ _ _ hnot' with h | ⟨hrec, c, l', hb1⟩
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

end Async.ABCRestriction
