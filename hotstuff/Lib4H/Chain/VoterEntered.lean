import Lib4H.Chain.JoinStep
import Lib4H.Chain.VotedAbove

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace VoterEntered
open AbstractHotStuffView
variable {P M Nonce : Type}

theorem nextNodeLocal_vcsent_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw) :
    ((nextNodeLocal pcall crypto codec st tr).vcsent = st.node.vcsent ∧
      (nextNodeLocal pcall crypto codec st tr).payload = st.node.payload) ∨
    (st.node.vcsent = false ∧
      (nextNodeLocal pcall crypto codec st tr).vcsent = true ∧
      (nextNodeLocal pcall crypto codec st tr).payload =
        kc.getPrepareCertificate () ∧
      (nextNodeEntryProof pcall crypto st tr).isSome = true ∧
      lw ≠ .interrupt) := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x
  unfold nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx
  all_goals try (left; subst hx; (try split) <;> exact ⟨rfl, rfl⟩)
  all_goals try (left; subst hx; exact ⟨rfl, rfl⟩)
  all_goals first
    | (
        have hF2 : NodeFirstSendOk st tr := (by assumption)
        have hF3 := hF2
        unfold NodeFirstSendOk at hF3
        rw [hb] at hF3
        have hT2 : TimeoutOk st.node st.time tr := (by assumption)
        unfold TimeoutOk at hT2
        rw [hb] at hT2
        cases lw with
        | timeout t =>
          simp only at hF3
          right
          subst hx
          refine ⟨by simpa using hF3.2.2.1, rfl, rfl, ?_, by simp⟩
          unfold nextNodeEntryProof
          simp [hF3.2.2.2.2]
        | _ => exact absurd hT2 (by simp))
    | (
        rename_i hE
        have hE' := of_decide_eq_true hE
        obtain ⟨hes, hep⟩ := hE'
        have hes2 := hes
        unfold NodeEarlySendOk at hes2
        rw [hb] at hes2
        cases lw with
        | message cr src msg ps =>
          right
          subst hx
          refine ⟨by simpa using hes2.1, by simp [hE], by simp [hE], hep,
            by simp⟩
        | timeout t => exact absurd hes2 (by simp)
        | interrupt => exact absurd hes2 (by simp))
    | (
        rename_i hE
        rw [Bool.not_eq_true] at hE
        left
        subst hx
        simp [hE]
        done)
    | (left; subst hx; (repeat' split) <;> exact ⟨rfl, rfl⟩)

theorem nextNodeLocal_eproof_local (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw) :
    (nextNodeLocal pcall crypto codec st tr).eproof =
      nextNodeEntryProof pcall crypto st tr := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x
  unfold nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx
  all_goals (subst hx; (repeat' split) <;> rfl)

theorem nextNodeLocal_eproof (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).eproof =
      match tr.base with
      | .global _ => st.node.eproof
      | .local_ .. => nextNodeEntryProof pcall crypto st tr := by
  unfold nextNodeLocal
  cases tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem messageViewProof_false (pcall : PrivateCall P) (unseal_ : PreprepareAPI.UnsealQ)
    (b : Bool) (priv : P) (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (p : ViewProof) (h : messageViewProof pcall unseal_ b priv id msg sigs = some p) :
    messageViewProof pcall unseal_ false priv id msg sigs = some p := by
  cases b
  · exact h
  revert h
  unfold messageViewProof
  cases hv : pcall.vproof unseal_ priv id msg sigs <;>
    cases hp : pcall.pproof unseal_ priv id msg sigs <;> simp <;> split_ifs <;> simp_all

theorem lock_of_no_vproof (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : (nextNodeLocal pcall crypto codec st tr).vproof.isSome = false) :
    (nextNodeLocal pcall crypto codec st tr).lock = st.node.lock := by
  revert h
  unfold nextNodeLocal
  cases tr.base with
  | global _ => intro _; rfl
  | local_ dest ctx l =>
    simp only
    split_ifs with h1 h2 h3 <;> (try split) <;> (try split_ifs) <;> intro h <;> simp_all

theorem eproof_keep (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.eproof.isSome = true) :
    (nextNodeLocal pcall crypto codec st tr).eproof = st.node.eproof := by
  rw [VoterEntered.nextNodeLocal_eproof]
  cases tr.base with
  | global _ => rfl
  | local_ _ _ _ => unfold nextNodeEntryProof; simp [h]

theorem vproof_entered (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (hold : st.node.vproof.isSome = true → st.node.eproof.isSome = true)
    (hdec : ProofDecodes (nextNodeLocal pcall crypto codec st tr)) :
    (nextNodeLocal pcall crypto codec st tr).vproof.isSome = true →
      (nextNodeLocal pcall crypto codec st tr).eproof.isSome = true := by
  intro hv
  by_cases he : st.node.eproof.isSome = true
  · rw [eproof_keep pcall crypto codec st tr he]; exact he
  have hvo : st.node.vproof = none := by
    cases h : st.node.vproof with
    | none => rfl
    | some _ => exact absurd (hold (by simp [h])) he
  have heo : st.node.eproof = none := by simpa using he
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hv
  have hd := hdec q hq
  rw [ViewStep.nextNodeLocal_vproof] at hq
  cases hb : tr.base with
  | global _ => rw [hb] at hq; simp [hvo] at hq
  | local_ d c l =>
    rw [hb] at hq
    rw [VoterEntered.nextNodeLocal_eproof_local pcall crypto codec st tr hb]
    simp only at hq
    unfold nextNodeViewProof at hq
    unfold nextNodeEntryProof
    simp only [hvo, heo, hb, Option.isSome_none, Bool.false_eq_true, ite_false] at hq ⊢
    cases l with
    | timeout t => simp at hq
    | interrupt =>
      unfold InterruptWakeTransitionOk at hq
      simp only [hb] at hq
      simp only
      cases hi : c.interrupt () with
      | wake p => simp
      | noop => simp [hi] at hq
      | propose val pay oc =>
        simp [hi] at hq
        obtain ⟨-, rfl⟩ := hq
        simpa [proposalEntry, AbstractChain.proposalBlock] using hd
    | message cr src msg ps =>
      by_cases hiw : InterruptWakeTransitionOk pcall crypto st tr
      ·
        have hve := hiw
        unfold InterruptWakeTransitionOk VoteEntersOnStep at hve
        simp only [hb, EnumeratedNetwork.transitionEvent] at hve
        obtain ⟨-, -, ⟨-, p, hp, hc⟩, -⟩ := hve
        simp only [EnumeratedNetwork.transitionEvent]
        split <;> simp [hp, hc]
      simp only [hiw, ite_false, EnumeratedNetwork.transitionEvent] at hq ⊢
      generalize decide (¬NotStopped st.node c) = bb at hq
      cases hm : messageViewProof pcall c.unseal_ bb
          st.extra.priv d msg (EnumeratedNetwork.signMessages crypto ps src) with
      | none => simp [hm] at hq
      | some p =>
        simp only [hm, Option.some.injEq] at hq
        subst hq
        have hpe : (proposalEntry p).isSome = true := by
          simpa [proposalEntry, AbstractChain.proposalBlock] using hd
        obtain ⟨e, hpe'⟩ := Option.isSome_iff_exists.mp hpe
        simp [messageViewProof_false _ _ _ _ _ _ _ _ hm, hpe']

def VoterEnteredNode (x : AbstractHotStuffView.Node) : Prop :=
  (x.vproof.isSome = true → x.eproof.isSome = true) ∧
  (x.lock.isSome = true → x.vproof.isSome = true) ∧
  (x.vcsent = true → x.eproof.isSome = true)

theorem voterEnteredNode_init : VoterEnteredNode initNode := by
  simp [VoterEnteredNode, initNode]

theorem nextNodeLocal_voterEntered (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (hold : VoterEnteredNode st.node)
    (hdec : ProofDecodes (nextNodeLocal pcall crypto codec st tr)) :
    VoterEnteredNode (nextNodeLocal pcall crypto codec st tr) := by
  refine ⟨vproof_entered pcall crypto codec st tr hold.1 hdec, fun hl => ?_, fun hvc => ?_⟩
  · by_contra hv
    have hv' : (nextNodeLocal pcall crypto codec st tr).vproof.isSome = false := by
      simpa using hv
    rw [lock_of_no_vproof pcall crypto codec st tr hv'] at hl
    have ho := hold.2.1 hl
    rw [ViewStep.nextNodeLocal_vproof_keep pcall crypto codec st tr ho] at hv
    exact hv ho
  · by_cases ho : st.node.vcsent = true
    · have he := hold.2.2 ho
      rw [eproof_keep pcall crypto codec st tr he]; exact he
    cases hb : tr.base with
    | global g =>
      have : nextNodeLocal pcall crypto codec st tr = st.node := by
        unfold nextNodeLocal; rw [hb]
      rw [this] at hvc; exact absurd hvc ho
    | local_ d c l =>
      rcases VoterEntered.nextNodeLocal_vcsent_cases pcall crypto codec st tr hb with h | h
      · rw [h.1] at hvc; exact absurd hvc ho
      · rw [VoterEntered.nextNodeLocal_eproof_local pcall crypto codec st tr hb]; exact h.2.2.2.1

theorem joinNode_voterEntered (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View)
    (hold : VoterEnteredNode (viewNode n w))
    (hdec' : ProofDecodes (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) w)) :
    VoterEnteredNode (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) w) := by
  simp only [viewNode] at hold hdec' ⊢
  cases hx' : (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) w with
  | none => exact voterEnteredNode_init
  | some x' =>
    rw [hx'] at hdec'
    obtain ⟨x, e, hx, -, hc⟩ := joinNode_cases pcall0 crypto codec st tr id n w
      x' hx'
    rw [hx] at hold
    simp only [Option.getD_some] at hold hdec' ⊢
    rcases hc with hc | ⟨sp, trk, hsp, -, hc⟩
    · subst hc; exact hold
    · subst hc
      exact nextNodeLocal_voterEntered _ _ _ sp trk (hsp ▸ hold) hdec'

theorem joinNodes_voterEntered (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node)
    (hold : ∀ u, VoterEnteredNode (viewNode n u))
    (hdec' : ∀ u, ProofDecodes (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) u)) :
    ∀ u, VoterEnteredNode (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) u) :=
  fun u => joinNode_voterEntered pcall0 crypto codec st tr id n u (hold u) (hdec' u)

end VoterEntered
end ChainRestriction
