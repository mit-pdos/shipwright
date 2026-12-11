import Lib4H.HotStuffLogService.IndepFacts3

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace StoredInv

open LiveRef LiveGlue
open Measure MeasureV3
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts IndepFacts IndepFacts3

variable {M CS P1 P2 Nonce : Type}

def CertParentStored (st : State P1 P2) : Prop :=
  ∀ u (b : AbstractChain.Block) p, st.extra.first.first.certified u = some b →
    b.parentView = some p →
    ∃ holder hnode b' cv, HonestNode (csSt st).nodes holder hnode ∧
      hnode.store.get? p = some b' ∧ hnode.certs.get? p = some cv ∧
      HotStuffBlock.blockOfValue cv.2 = some b'

theorem extends_parent (c : View → Option AbstractChain.Block) {u : View}
    {b : AbstractChain.Block} {v : View} (h : AbstractChain.Extends c u b v) :
    c u = some b → u = v ∨ ∃ u' b', c u' = some b' ∧ b'.parentView = some v := by
  induction h with
  | refl u b => intro _; exact Or.inl rfl
  | parent u b p pb v hp hcp _ ih =>
    intro hc
    rcases ih hcp with h | h
    · subst h; exact Or.inr ⟨u, b, hc, hp⟩
    · exact Or.inr h

theorem stored_of_missing {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hinv : Invar wf pcall0 crypto codec st)
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node) (v : View)
    (hm : AbstractChainState.missing node.first.second = some v)
    (hc : CertParentStored st) :
    ∃ holder hnode b' cv, HonestNode (csSt st).nodes holder hnode ∧
      hnode.store.get? v = some b' ∧ hnode.certs.get? v = some cv ∧
      HotStuffBlock.blockOfValue cv.2 = some b' := by
  have hI := hinv.2.2.2 id node hn
  unfold AbstractChainState.missing at hm
  cases hq : node.first.second.target with
  | none => simp [hq] at hm
  | some q =>
    obtain ⟨c, val⟩ := q
    cases hb : HotStuffBlock.blockOfValue val with
    | none => simp [hq, hb] at hm
    | some b0 =>
      simp only [hq, hb] at hm
      obtain ⟨hP, -, -⟩ := hI.1.2.decided.1 (c, val) hq
      have hcert : st.extra.first.first.certified c.view = some b0 := hP.2.2.trans hb
      obtain ⟨pb, hcp, -, -, hlt, hext, -⟩ :=
        missingFrom_chain_top st.extra.first.first.certified node.first.second.store
          node.first.second.frontier (fun _ _ h => storeCert hI h) hinv.1.1 _ b0 c.view v
          rfl hcert hm
      rcases extends_parent _ hext hcert with h | ⟨u', b', hu', hp'⟩
      · rw [h, hcp] at hcert
        obtain rfl := Option.some.inj hcert
        exact absurd hlt (Nat.lt_irrefl _)
      · exact hc u' b' v hu' hp'

end StoredInv

end HotStuffLogServiceRestriction
