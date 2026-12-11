import Lib4H.HotStuffLogService.IndepFacts
open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace IndepFacts3

open LiveRef LiveGlue
open Measure MeasureV3
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts IndepFacts

variable {M CS P1 P2 Nonce : Type}

theorem missingFrom_chain_top (cert : View → Option Block) (store : Dafny.Map View Block)
    (t : Nat) (hst : ∀ v b, store.get? v = some b → cert v = some b)
    (hwf : AbstractChain.ChainWellFormed cert) :
    ∀ k (blk : Block) (w pv : View), blk.height = k → cert w = some blk →
      AbstractChainState.missingFrom store blk t = some pv →
      ∃ pb, cert pv = some pb ∧ store.get? pv = none ∧ t ≤ pb.height ∧
        pb.height < blk.height ∧ AbstractChain.Extends cert w blk pv ∧
        ∀ m, pb.height < m → m < blk.height →
          ∃ u bu, cert u = some bu ∧ bu.height = m ∧ AbstractChain.Extends cert w blk u ∧
            (store.get? u).isSome = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro blk w pv hk hc hm
  rw [AbstractChainState.missingFrom] at hm
  by_cases h1 : blk.height ≤ t
  · rw [if_pos h1] at hm; cases hm
  rw [if_neg h1] at hm
  have hpo := hwf w blk hc
  unfold AbstractChain.ParentOk at hpo
  cases hp : blk.parentView with
  | none => simp only [hp] at hm; cases hm
  | some p =>
    simp only [hp] at hm hpo
    obtain ⟨-, pb, hcp, hhp⟩ := hpo
    cases hs : store.get? p with
    | none =>
      simp only [hs, Option.some.injEq] at hm
      subst hm
      exact ⟨pb, hcp, hs, by omega, by omega, .parent w blk p pb p hp hcp (.refl p pb),
        fun m h1 h2 => by omega⟩
    | some pb' =>
      have h2 := hst p pb' hs
      rw [hcp] at h2
      obtain rfl := Option.some.inj h2
      simp only [hs] at hm
      rw [dif_pos (by omega)] at hm
      obtain ⟨pb2, e1, e2, e3, e4, e5, e6⟩ := ih pb.height (by omega) pb p pv rfl hcp hm
      refine ⟨pb2, e1, e2, e3, by omega, .parent w blk p pb pv hp hcp e5, ?_⟩
      intro m hm1 hm2
      by_cases hmp : m = pb.height
      · subst hmp
        exact ⟨p, pb, hcp, rfl, .parent w blk p pb p hp hcp (.refl p pb), by simp [hs]⟩
      · obtain ⟨u, bu, f1, f2, f3, f4⟩ := e6 m hm1 (by omega)
        exact ⟨u, bu, f1, f2, .parent w blk p pb u hp hcp f3, f4⟩

end IndepFacts3

end HotStuffLogServiceRestriction
