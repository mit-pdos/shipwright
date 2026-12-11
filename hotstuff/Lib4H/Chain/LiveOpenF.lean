import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenF

variable {M P Nonce : Type}

open LiveRegion LivePending

theorem nextNodeLocal_vcsent (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).vcsent = true →
    sp.node.vcsent = true ∨ AbstractHotStuffView.NodeEarlySendOk sp trk ∨
      AbstractHotStuffView.NodeFirstSendOk sp trk := by
  intro h
  unfold AbstractHotStuffView.nextNodeLocal at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | exact .inl h
    | exact .inr (.inr ‹_›)
    | (simp only [Bool.or_eq_true, decide_eq_true_eq] at h
       rcases h with h | ⟨h, -⟩
       · exact .inl h
       · exact .inr (.inl h))
    | skip

theorem firstSend_not_timely (sp : AbstractHotStuffView.StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (hfs : AbstractHotStuffView.NodeFirstSendOk sp trk)
    (htl : AbstractHotStuffView.TimelyStep sp trk)
    (hclk : sp.node.time ≤ sp.time)
    (hts : sp.node.eproof.isSome = true →
      sp.time ≤ sp.node.start + AbstractHotStuffView.committingTimer sp.delay) : False := by
  unfold AbstractHotStuffView.NodeFirstSendOk AbstractHotStuffView.TimeoutOk at hfs
  unfold AbstractHotStuffView.TimelyStep at htl
  obtain ⟨h1, h2⟩ := hfs
  split at h1
  · rename_i d c lt hb
    rw [hb] at h2 htl
    simp only [AbstractHotStuffView.stepFailures, hb] at h2
    obtain ⟨hl, -, hlt, he⟩ := h2
    rcases htl with ⟨-, hl'⟩ | ⟨hd, -, -⟩
    · exact hl hl'
    · have hts' := hts he
      replace hd := hd he
      have hnone : ¬ sp.node.eproof.isNone = true := by
        cases h : sp.node.eproof <;> simp_all
      simp only [hnone] at hlt
      unfold AbstractHotStuffView.DelayOk at hd
      unfold AbstractHotStuffView.committingTimer at hts'
      have hb' := Nat.le_trans hts' (Nat.le_of_lt (Nat.add_lt_add_left hd sp.node.start))
      repeat' split at hlt
      all_goals first
        | (exfalso; exact hnone ‹_›)
        | exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (Nat.le_trans h1 hb'))
        | exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (Nat.le_trans hclk hb'))
        | (rename_i hc; exfalso; revert hc; cases h : sp.node.eproof <;> simp_all; done)
  · exact h1

theorem quiet_local (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (s : AbstractHotStuffView.State P) (x : AbstractHotStuffView.Node)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (hq : ¬ AbstractHotStuffView.ExistsSent s.nodes) (hx : ¬ x.vcsent = true)
    (hclk : x.time ≤ s.time)
    (hts : x.eproof.isSome = true →
      s.time ≤ x.start + AbstractHotStuffView.committingTimer s.delay)
    (htl : AbstractHotStuffView.TimelyStep (AbstractHotStuffView.proxy s x) trk) :
    ¬ (AbstractHotStuffView.nextNodeLocal pcall crypto codec
      (AbstractHotStuffView.proxy s x) trk).vcsent = true := by
  intro h
  rcases nextNodeLocal_vcsent pcall crypto codec _ trk h with h | h | h
  · exact hx h
  · unfold AbstractHotStuffView.NodeEarlySendOk at h
    split at h
    · obtain ⟨-, he, -⟩ := h
      simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        decide_eq_true_eq] at he
      exact hq he
    · exact h
  · exact firstSend_not_timely _ trk h htl hclk hts

theorem existsSent_of' {nodes : List (Option AbstractHotStuffView.Node)} {d : NodeID}
    {x : AbstractHotStuffView.Node} (hx : HonestNode nodes d x) (hv : x.vcsent = true) :
    AbstractHotStuffView.ExistsSent nodes := by
  have hlt : d < nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  have hget : nodes[d] = some x := (List.getElem?_eq_some_iff.mp hx).2
  unfold AbstractHotStuffView.ExistsSent AbstractHotStuffView.nodesSent
  simp only [Partition.count, Dafny.Seq.gen, gt_iff_lt, List.count_pos_iff, List.mem_ofFn]
  exact ⟨⟨d, hlt⟩, by simp [hget, hv]⟩

def QuietStepCase (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
    AbstractHotStuffView.ExistsSent
      (viewNodes (nextState pcall0 crypto codec st tr qy).nodes (frontier st)) →
    AbstractHotStuffView.ExistsSent (viewNodes st.nodes (frontier st)) ∨
    ∃ id n e trk, HonestNode st.nodes id n ∧ st.extra (frontier st) = some e ∧
      AbstractHotStuffView.TimelyStep
        (AbstractHotStuffView.proxy (stAt st (frontier st) e) (viewNode n (frontier st))) trk ∧
      (AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec (frontier st)) crypto
        (JoinProgram.codecAt codec (frontier st))
        (AbstractHotStuffView.proxy (stAt st (frontier st) e) (viewNode n (frontier st)))
        trk).vcsent = true

def QuietStepCases (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    QuietStepCase pcall0 crypto codec st tr qy

theorem quietKept_step (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) (hok : StepOk pcall0 crypto codec st tr qy)
    (hqs : QuietStepCase pcall0 crypto codec st tr qy) :
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  intro hpost
  obtain ⟨-, -, -, hR⟩ := htier
  have hq : ¬ AbstractHotStuffView.ExistsSent (viewNodes st.nodes (frontier st)) := hR.2.1
  rcases hqs hpost with h | ⟨id, n, e, trk, hn, he, htl, hv⟩
  · exact hq h
  · have hvn : HonestNode (viewNodes st.nodes (frontier st)) id (viewNode n (frontier st)) := by
      have h0 : st.nodes[id]? = some (some n) := hn
      show (viewNodes st.nodes (frontier st))[id]? = some (some (viewNode n (frontier st)))
      simp [viewNodes, h0, viewNode]
    have hclk : (viewNode n (frontier st)).time ≤ st.time := by
      rw [hok.1.2.2.2.2.clocks id n hn (frontier st)]
      exact hok.1.2.2.2.2.clocksBehind id n hn
    have hq' : ¬ AbstractHotStuffView.ExistsSent (stAt st (frontier st) e).nodes := by
      show ¬ AbstractHotStuffView.ExistsSent (ProofBuilder.nodesOverNat st.nodes (frontier st))
      rw [← viewNodes_eq_nodesOverNat st.nodes (frontier st) (hok.1.2.2.2.1 (frontier st)).2]; exact hq
    refine quiet_local _ crypto _ (stAt st (frontier st) e) _ trk hq'
      (fun h => hq (existsSent_of' hvn h)) hclk (hR.2.2 id n hn) htl hv

theorem quietKept_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hqs : QuietStepCases pcall0 crypto codec) : QuietKept pcall0 crypto codec :=
  fun st tr qy w hNF => quietKept_step pcall0 crypto codec st tr qy hNF.1 hNF.2.1
    (hqs st tr qy w hNF)

end LiveOpenF

end ChainRestriction
