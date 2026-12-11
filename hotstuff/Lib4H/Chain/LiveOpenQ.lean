import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.StaticLaws
import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.LiveOpenL
import Lib4H.Chain.LiveOpenM
import Lib4H.Chain.LiveOpenN
import Lib4H.Chain.LiveOpenO
import Lib4H.Chain.LiveOpenP

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenQ

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenE

theorem startBound_acquire (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (hI : ChainEdgeInvar pcall0 codec st) (hs : st.stable = true)
    (hsy : SyncOk st) (hF : FrontierBounded st) (u : View) (hu : frontier st ≤ u)
    (T : Nat) (hT : T ≤ st.time + (st.delay + 1) + (st.delay + 1)) :
    StartBound st (u + 1) T := by
  intro id node hn
  have hne : (viewNode node (u + 1)).eproof.isSome = false := by
    cases h : (viewNode node (u + 1)).eproof.isSome with
    | false => rfl
    | true =>
      exact absurd (Nat.le_trans (frontier_greatest st hF (u + 1) ⟨id, node, hn, h⟩) hu)
        (Nat.not_succ_le_self u)
  rw [if_neg (by simp [hne])]
  have hc := hI.2.2.2.2.clocks id node hn (u + 1)
  have hy := hsy hs id node hn
  have h1 : (st.time : Nat) ≤ ((viewNode node (u + 1)).time : Nat) + st.delay + 1 := by
    rw [hc]; exact hy
  show T ≤ (viewNode node (u + 1)).time + (3 * st.delay + 3)
  exact Nat.le_trans hT (Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) (Nat.le_of_eq (by omega)))

theorem joinExtra_local (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (u : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (d : NodeID) c l (node : AbstractHotStuffView.Node)
    (hb : (KeptInvar.vtrK crypto codec st ctr u).base = .local_ d c l)
    (hn : HonestNode (stAt st u e).nodes d node) :
    joinExtra pcall0 crypto codec st ctr u = some
      (AbstractHotStuffView.nextExtra (pcallAt pcall0 codec u) crypto
        (AbstractHotStuffView.proxy (stAt st u e) node) (KeptInvar.vtrK crypto codec st ctr u)
        (AbstractHotStuffView.summarize st.time st.delay
          (AbstractHotStuffView.nextNodes (pcallAt pcall0 codec u) crypto
            (JoinProgram.codecAt codec u) (AbstractHotStuffView.proxy (stAt st u e) node)
            (stAt st u e).nodes (KeptInvar.vtrK crypto codec st ctr u)))) := by
  have hm : Dafny.IMap.Mem st.extra u := by simp [Dafny.IMap.Mem, he]
  have hge : Dafny.IMap.get st.extra u hm = e := by simp [Dafny.IMap.get, he]
  have hd : (stAt st u e).nodes[d]? = some (some node) := hn
  simp only [KeptInvar.vtrK] at hb ⊢
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true, Option.some.injEq]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge, JoinNetwork.transitionAt]
  revert hb hd
  generalize JoinNetwork.baseTransitionAt codec _ u = b
  intro hb hd
  subst hb
  simp only [AbstractHotStuffView.spec, AbstractHotStuffView.nextBase, ifHonest]
  simp only [stAt] at hd
  rw [hd]
  rfl

theorem majority_old (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (hlive : LiveViews st)
    (ctr : RefStep.ChildTr M P Nonce)
    (u : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (hnl : ∀ d c l node, (KeptInvar.vtrK crypto codec st ctr u).base = .local_ d c l →
      ¬ HonestNode (stAt st u e).nodes d node)
    (h : AbstractHotStuffView.MajoritySent (viewNodes (joinNodes pcall0 crypto codec st ctr) u)) :
    AbstractHotStuffView.MajoritySent (viewNodes st.nodes u) := by
  refine KeptInvar.majoritySent_mono _ _ (by simp [viewNodes, joinNodes_length]) ?_ ?_ h
  · intro i ha hb
    have hi : i < st.nodes.length := by simpa [viewNodes] using hb
    simp only [viewNodes, List.getElem_map]
    rcases ho : st.nodes[i] with _ | m
    · rw [joinNodes_getElem pcall0 crypto codec st ctr i hi, ho]; rfl
    · rw [RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st ctr i hi m ho]; simp
  · intro i ha hb hs hv
    have hi : i < st.nodes.length := by simpa [viewNodes] using hb
    simp only [viewNodes, List.getElem_map] at hs hv ⊢
    rcases ho : st.nodes[i] with _ | m
    · rw [joinNodes_getElem pcall0 crypto codec st ctr i hi, ho] at hs; simp at hs
    · rw [RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st ctr i hi m ho] at hv
      have hmh : HonestNode st.nodes i m := by
        simp [HonestNode, List.getElem?_eq_getElem hi, ho]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (EdgeStepAll.live_record hlive hmh u)
      have hj := KeptInvar.viewNode_joinNode' pcall0 crypto codec st ctr i m u x e hx he
      simp only [joinNode, viewNode] at hj
      simp only [Option.map_some, Option.get!_some, hj] at hv
      simp only [Option.map_some, Option.get!_some, hx, Option.getD_some]
      have hxs : HonestNode (stAt st u e).nodes i x := by
        show (stAt st u e).nodes[i]? = some (some x)
        simp only [stAt]
        rw [← viewNodes_eq_nodesOverNat st.nodes u (hlive u).2]
        simp [viewNodes, List.getElem?_eq_getElem hi, ho, hx]
      unfold AbstractHotStuffView.nextNode at hv
      split at hv
      · rename_i dest c0 l0 hbase
        split_ifs at hv with hc
        · exact absurd (hc.1 ▸ hxs) (hnl dest c0 l0 x hbase)
        · exact hv
      · exact hv

theorem acquire_le {Nonce' : Type}
    (sp : AbstractHotStuffView.StateProxy P) (xz' : AbstractHotStuffView.Summary)
    (tr : AbstractHotStuffView.Transition P Nonce') (p : Bool)
    (hnv : xz'.nvdelivered = false) (hs : sp.stable = true) (hp : p = true)
    (hm : sp.xz.msent = false) (hm' : xz'.msent = true) :
    ∃ T, AbstractHotStuffView.nextViewDeadline sp xz' tr p = some T ∧
      T ≤ sp.time + (sp.delay + 1) + (sp.delay + 1) := by
  unfold AbstractHotStuffView.nextViewDeadline
  rw [if_neg (by simp [hnv]), if_neg (by simp [hm]), if_pos ⟨hs, hp, by simp [hm], hm'⟩]
  split
  · rename_i h; exact ⟨_, rfl, h.2.2⟩
  · exact ⟨_, rfl, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

theorem deadlineAcquire_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) :
    LiveOpenO.DeadlineAcquire pcall0 params crypto codec := by
  intro st tr q hP hs hsy hF hng hF' u hu hfu hvs hms hms' hnd
  have hI : ChainEdgeInvar pcall0 codec st := hP.1
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨ex, hex, hvx⟩ := hvs
  rcases LiveOpenO.next_join_or_same pcall0 crypto codec st tr q hlive with he | ⟨ctr, hx, hn⟩
  · rw [he] at hms'; exact absurd hms' hms
  rw [hn] at hms' hnd
  by_cases hloc : ∃ d c l node, (KeptInvar.vtrK crypto codec st ctr u).base = .local_ d c l ∧
      HonestNode (stAt st u ex).nodes d node
  swap
  · exact absurd (majority_old pcall0 crypto codec st hlive ctr u ex hex
      (fun d c l node hb h => hloc ⟨d, c, l, node, hb, h⟩) hms') hms
  obtain ⟨d, c, l, node, hb, hnd'⟩ := hloc
  have hj := joinExtra_local pcall0 crypto codec st ctr u ex hex d c l node hb hnd'
  rw [KeptInvar.nextNodes_join pcall0 crypto codec st hlive ctr u ex hex d c l node hb hnd']
    at hj
  have hpm : (AbstractHotStuffView.proxy (stAt st u ex) node).xz.msent = false := by
    have hms0 : ¬ AbstractHotStuffView.MajoritySent (stAt st u ex).nodes := by
      show ¬ AbstractHotStuffView.MajoritySent (ProofBuilder.nodesOverNat st.nodes u)
      rw [← viewNodes_eq_nodesOverNat st.nodes u (hlive u).2]
      exact hms
    simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize]
    exact decide_eq_false hms0
  have hp : decide (AbstractHotStuffView.NextViewProtocolStable
      (AbstractHotStuffView.proxy (stAt st u ex) node) (KeptInvar.vtrK crypto codec st ctr u))
      = true := decide_eq_true (by
    unfold AbstractHotStuffView.NextViewProtocolStable
    exact Or.inl ⟨hvx, Or.inl hs⟩)
  obtain ⟨T, hT1, hT2⟩ := acquire_le (AbstractHotStuffView.proxy (stAt st u ex) node)
    (AbstractHotStuffView.summarize st.time st.delay
      (viewNodes (joinNodes pcall0 crypto codec st ctr) u))
    (KeptInvar.vtrK crypto codec st ctr u) _
    (by simp [AbstractHotStuffView.summarize, hnd]) hs hp hpm
    (by simp [AbstractHotStuffView.summarize, hms'])
  refine ⟨T, ?_, LiveOpenH.startBound_step pcall0 crypto codec st tr q hlive (u + 1) T
    (startBound_acquire pcall0 codec st hI hs hsy hF u hu T hT2)⟩
  rw [hx, hj]
  simp only [Option.bind_some, AbstractHotStuffView.nextExtra, hb]
  exact hT1

end LiveOpenQ

end ChainRestriction
