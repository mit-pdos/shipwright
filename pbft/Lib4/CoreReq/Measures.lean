import Lib4.CoreReq.OneStep

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum View Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreReqRemoveNetwork

theorem min_le (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    Set_.min_ xs ∈ xs ∧ Set_.min_ xs ≤ y := by
  have hs := Set_.min_spec xs
  have hc : xs.card ≠ 0 := Finset.card_ne_zero.mpr ⟨y, h⟩
  simp only [hc, ↓reduceIte] at hs
  refine ⟨hs.1, ?_⟩
  have := hs.2
  simp only [Set_.boundedLess, decide_eq_true_eq] at this
  exact this y h

theorem min_eq (xs : Finset Nat) (m : Nat) (h1 : m ∈ xs)
    (h2 : ∀ y, y ∈ xs → m ≤ y) : Set_.min_ xs = m := by
  have := min_le xs m h1
  exact Nat.le_antisymm this.2 (h2 _ this.1)

macro "mcomega" : tactic =>
  `(tactic| first | omega | ((try unfold Time at *) <;> (try unfold NodeID at *) <;>
    (try unfold CoreReqImplementation.Counter at *) <;>
    (try unfold CoreAPI.Counter at *) <;> (try unfold Counter at *) <;>
    (try unfold SeqNum at *) <;> (try unfold View at *) <;>
    omega))

theorem timer_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (src : NodeID) (base : Nat) (h1 : Invar crypto addr codec cparams st)
    (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h3 : let st' := nextSt crypto addr codec st tr
      let n := st.nodes[src]!.get!
      src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true ∧
      (let n' := st'.nodes[src]!.get!
       n'.params = n.params ∧
       n'.sent = n.sent ∧
       (match tr with
        | .local_ dest _ (.timeout ltime) =>
          dest = src ∧ ltime ≤ st.sched.time ∧
            (src ∈ st.sched.donet → ltime > st.sched.donet.get! src) →
            ltime ≤ n.params.duration + n.sent
        | _ => True))) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := timerMeasure st src st.nodes[src]!.get! base
    let (amu', ctask') := timerMeasure st' src st'.nodes[src]!.get! base
    Orders.NatNat amu' amu ∨
        (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  obtain ⟨-, -, hp, hsent, hto⟩ := h3
  obtain ⟨-, htime', -, -, hdon, hdonT⟩ := net_step crypto (addr := addr) codec st tr
    h1.dir
  rcases tr with _ | ⟨_, _, l⟩ <;> (try cases l) <;>
    exact CoreTimer.timer_step st _ _ src _ _ base h2.1 (h1.net.donet src) htime' hdon hdonT
      (by rw [hp, hsent]) hto

theorem mc_fair_removed {Nonce : Type} (st : State)
    (tr : Transition Nonce) (e : EnumeratedNetwork.MessageEvent)
    (h : (match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
        e = stepRemoved tr) :
    SimpleNetwork.Fair (.messageF e) st tr := by
  obtain ⟨hm, rfl⟩ := h
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hm.elim
  · cases l with
    | message created src msg presigs =>
      intro _
      simp [stepRemoved]
    | _ => exact hm.elim

end CoreReqRemoveNetwork
