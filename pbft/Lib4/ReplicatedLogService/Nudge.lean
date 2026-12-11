import Lib4.ReplicatedLogService.WinRound4

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreKept

namespace ReplicatedLogServiceRestriction

def wmOf {P1 P2 P4 : Type} (st : State P1 P2 P4) (x : NodeID) : SeqNum :=
  st.nodes[x]!.get!.first.second.second.wm

def wmCertOf {P1 P2 P4 : Type} (st : State P1 P2 P4) (x : NodeID) : Runtime.Message :=
  st.nodes[x]!.get!.first.second.second.wmcert

def WmLags {P1 P2 P4 : Type} (st : State P1 P2 P4) (x : NodeID) : Prop :=
  st.nodes[x]!.get!.first.second.first.ledger.low < wmOf st x

noncomputable def nudgeDestsR {P1 P2 P4 : Type} (st : State P1 P2 P4) (x : NodeID) :
    Finset NodeID :=
  AbstractLogManager.nudgeDests x st.nodes[x]!.get!.first.second.first (wmOf st x)
    (wmCertOf st x)

theorem nudge_sends {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (x : NodeID)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest = x ∧ x < st.nodes.length ∧
          st.nodes[x]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) (h4 : WmLags st x)
    (h5 : st.stable = true ∧ AbstractCore.TicksDue (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) (mSt st).nodes[x]!.get!)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    ∀ d ∈ nudgeDestsR st x, AbstractCore.SendsStable (mpc pcall0 codec) crypto (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) (d, wmOf st x) := by
  intro d hd
  refine Or.inr ?_
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ dest ctx l =>
  obtain ⟨⟨rfl, hxl, hxs⟩, -⟩ := h1
  have hep := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 dest ⟨hxl, hxs⟩
  have hmn := mSt_get! st dest hxs
  have hlow : (mSt st).nodes[dest]!.get!.ledger.low < (mSt st).nodes[dest]!.get!.wm := by
    rw [hmn]; exact h4
  have hck : ((mpc pcall0 codec).ckcheck (mSt st).extra.priv
      (mSt st).nodes[dest]!.get!.wm (mSt st).nodes[dest]!.get!.wmcert).isSome = true := by
    rw [hmn]
    rcases hep with ⟨h0, -⟩ | hc
    · exfalso
      have : st.nodes[dest]!.get!.first.second.first.ledger.low < 0 := by
        have h4' := h4; unfold WmLags wmOf at h4'; rw [h0] at h4'; exact h4'
      exact Nat.not_lt_zero _ this
    · exact hc
  show AbstractCore.TicksDue (mSt st) (mTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ qy) (mSt st).nodes[dest]!.get! ∧
    (mSt st).nodes[dest]!.get!.ledger.low < (mSt st).nodes[dest]!.get!.wm ∧
    ((mpc pcall0 codec).ckcheck (mSt st).extra.priv (mSt st).nodes[dest]!.get!.wm
      (mSt st).nodes[dest]!.get!.wmcert).isSome = true ∧
    d ∈ AbstractCore.nudgeDests dest (mSt st).nodes[dest]!.get!
      (mSt st).nodes[dest]!.get!.wm (mSt st).nodes[dest]!.get!.wmcert ∧
    wmOf st dest = (mSt st).nodes[dest]!.get!.wm
  refine ⟨h5.2, hlow, hck, ?_, by rw [hmn]; rfl⟩
  rw [hmn]
  exact hd

theorem nudge_dest_honest {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (x : NodeID)
    (evt : Event) (q : Query)
    (h2 : (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0 st x evt q)
    (h3 : InvarHelper wf pcall0 codec st)
    (hx : x < st.nodes.length ∧ st.nodes[x]!.isSome = true) (h4 : WmLags st x) :
    ∃ d ∈ nudgeDestsR st x, d < st.nodes.length ∧ st.nodes[d]!.isSome = true := by
  have hqv := (query_parts_m wf pcall0 cparams crypto codec st x _ q h2 hx).2
  obtain ⟨-, -, -, -, -, hqv, -⟩ := hqv
  have hcq := hqv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hheld := hcq.2.2.2.2.2.2.2.2.2.2.2.1
  have hvot := hcq.2.2.2.2.2.2.2.2.2.2.2.2
  have hmn := mSt_get! st x hx.2
  have hep := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x hx
  have hpos : 0 < wmOf st x := Nat.lt_of_le_of_lt (Nat.zero_le _) h4
  obtain ⟨v, hv⟩ : ∃ v, (mpc pcall0 codec).ckcheck (mSt st).extra.priv (wmOf st x)
      (wmCertOf st x) = some v := by
    rcases hep with ⟨h0, -⟩ | hc
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp hpos)
    · exact Option.isSome_iff_exists.1 hc
  obtain ⟨⟨h0, h0v, h0h⟩, hall⟩ := hvot (wmOf st x) (wmCertOf st x) v hpos hv
  have hhon : ∀ i, (∃ node, HonestNode (mSt st).nodes i node) →
      i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
    intro i hh
    rw [honestNode_iff_guard, mSt_length, mSt_getElem!, Option.isSome_map] at hh
    exact hh
  unfold nudgeDestsR AbstractLogManager.nudgeDests
  by_cases hne : h0 = x
  ·
    subst hne
    obtain ⟨hm, hmem⟩ := hall h0 h0v h0h
    have hsn : wmOf st h0 ∈ st.nodes[h0]!.get!.first.second.first.snaps :=
      hheld.2.1 (wmOf st h0) h4 ⟨hm, hmem⟩
    refine ⟨h0, ?_, hx⟩
    rw [Finset.mem_union]
    right
    rw [ite_eq_left hsn]
    exact Finset.mem_singleton_self _
  · refine ⟨h0, ?_, hhon h0 h0h⟩
    rw [Finset.mem_union]
    left
    exact Finset.mem_filter.2 ⟨h0v, hne⟩

theorem nudge_delivered {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (x : Nat)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (h3 : match tr.base with
      | .local_ dest _ _ =>
        DeliversStable (mpc pcall0 codec) crypto (mSt st)
          (mTr wf pcall0 cparams crypto codec st tr qy) (dest, x)
      | .global _ => False)
    (h4 : CastsAgreeR st ∧ CastsCanon st)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.first.second.first.ledger.low ≥ x
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  have hdv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h1.1
  by_cases hx : x > st.nodes[d]!.get!.first.second.first.ledger.low
  · exact l_stable_delivery wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) x h1 h2 ⟨hx, h3⟩ h4
  ·
    intro st'
    have hvx :=
        stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
        (some q) hdv rfl
    obtain ⟨hlen, hsome, hled, -⟩ := hvx
    refine ⟨hlen, by rw [hsome d hdv.1]; exact hdv.2, ?_⟩
    show (nextState wf pcall0 cparams crypto codec st _
        (some q)).nodes[d]!.get!.first.second.first.ledger.low ≥ x
    rw [hled]
    have e1 := (rls_c_ledgerAfter_grows_aux (lpc pcall0 codec)
      st.extra.first.second.first.priv
      (stepLedger0 wf codec st d
          (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx.checkRequest)
      (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
          q ctx.checkRequest)).2.1
    have e2 : (stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx.checkRequest).low =
        st.nodes[d]!.get!.first.second.first.ledger.low :=
          LeafStep.step_low _ _ _ _ _ _
    rw [e2] at e1
    have hle := Nat.le_of_not_lt hx
    split_ifs
    · exact le_trans hle e1
    · exact hle

end ReplicatedLogServiceRestriction
