import Lib4H.Chain.LiveRelayKept
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayStep

open LiveRelay LiveRegion LivePending LiveOpenE LiveOpenA LiveOpenH

variable {M P Nonce : Type}

theorem joinExtra_local (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    {d : NodeID} {c : HotStuffViewAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hvb : (vtrAt crypto codec (ctx0 M P Nonce) st ctr.base ctr.abs w).base = .local_ d c l)
    (x : AbstractHotStuffView.Node) (hx : HonestNode (stAt st w e).nodes d x) :
    ∃ xz, joinExtra pcall0 crypto codec st ctr w =
      some (AbstractHotStuffView.nextExtra (pcallAt pcall0 codec w) crypto
        (AbstractHotStuffView.proxy (stAt st w e) x)
        (vtrAt crypto codec (ctx0 M P Nonce) st ctr.base ctr.abs w) xz) := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true, Option.some.injEq]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge]
  simp only [vtrAt, JoinNetwork.transitionAt] at hvb ⊢
  generalize hb : JoinNetwork.baseTransitionAt codec _ w = b at hvb ⊢
  subst hvb
  simp only [AbstractHotStuffView.spec, AbstractHotStuffView.nextBase, ifHonest]
  split
  · rename_i node hn
    have h1 : (stAt st w e).nodes[d]? = some (some node) := hn
    have h2 : (stAt st w e).nodes[d]? = some (some x) := hx
    rw [h1] at h2
    simp only [Option.some.injEq] at h2
    subst h2
    exact ⟨_, rfl⟩
  · rename_i hno
    exact absurd hx (hno x)

theorem relay_arm (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hst : st.stable = true) (w : View)
    (exc exc' : AbstractHotStuffView.ExtraState P) (hex : st.extra w = some exc)
    (hex' : (nextState pcall0 crypto codec st tr qy).extra w = some exc')
    (hnobody : ∀ id n, HonestNode st.nodes id n → (viewNode n w).eproof = none)
    (ide : NodeID) (ne' : Node)
    (hne' : HonestNode (nextState pcall0 crypto codec st tr qy).nodes ide ne')
    (hsome : (viewNode ne' w).eproof.isSome = true)
    (lid : NodeID) (ln : Node) (hln : HonestNode st.nodes lid ln) :
    ∃ R, exc'.entryreach lid = some R ∧ R ≤ st.time + st.delay := by
  have hne'' := hne'
  rw [nextState_nodes_join pcall0 crypto codec st tr qy hlive] at hne''
  obtain ⟨n, hn, -⟩ := joinNodes_honest_pre pcall0 crypto codec st _ ide ne' hne''
  obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
    viewNode_next pcall0 crypto codec st tr qy hlive w exc hex ide n hn
  have hnn : n' = ne' := honest_unique hn' hne'
  subst hnn
  rw [hnext] at hsome
  have hxnone : x.eproof = none := by rw [← hvx]; exact hnobody ide n hn
  obtain ⟨lx, -, hlx, -, -, -⟩ :=
    viewNode_next pcall0 crypto codec st tr qy hlive w exc hex lid ln hln
  have hlxh : HonestNode (stAt st w exc).nodes lid lx :=
    honestNode_nodesOverNat st.nodes lid ln w lx hln hlx
  have hxh : HonestNode (stAt st w exc).nodes ide x :=
    honestNode_nodesOverNat st.nodes ide n w x hn hx
  cases hvb : (LiveRegion.vtrAt crypto codec (LiveOpenA.ctx0 M P Nonce) st
      (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs w).base with
  | global g =>
    simp only [AbstractHotStuffView.nextNode, hvb, hxnone] at hsome
    simp at hsome
  | local_ d c l =>
    by_cases hid : ide = d ∧ ide < (stAt st w exc).nodes.length
    · have hsome2 := hsome
      simp only [AbstractHotStuffView.nextNode, hvb, if_pos hid] at hsome2
      obtain ⟨rfl, -⟩ := hid
      cases htb : tr.base with
      | global g =>
        exfalso
        rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy htb] at hne'
        have hnn := honest_unique hne' hn
        subst hnn
        rw [← hnext, hvx, hxnone] at hsome
        simp at hsome
      | local_ d0 c0 l0 =>
        rw [Bridge.nextState_extra_local pcall0 crypto codec st qy htb] at hex'
        obtain ⟨xz, hj⟩ := joinExtra_local pcall0 crypto codec st (rTr crypto codec tr qy) w exc
          hex hvb x hxh
        rw [hj] at hex'
        cases hex'
        have harm := AbstractHotStuffView.entryreach_arm_view (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) (stAt st w exc) _ ide c l hvb x hxh hst
          (by simp [hxnone]) hsome2 lid lx hlxh
        have hle := AbstractHotStuffView.entryreach_arm_view_le (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) (stAt st w exc) _ ide c l hvb x hxh hst
          (by simp [hxnone]) hsome2 lid lx hlxh
        obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp harm
        have hRle := hle R hR
        rw [AbstractHotStuffView.nextBase_entryreach _ _ _ _ _ ide c l hvb x hxh lid] at hR
        exact ⟨R, by simpa only [AbstractHotStuffView.nextExtra, hvb] using hR,
          by simpa [stAt] using hRle⟩
    · simp only [AbstractHotStuffView.nextNode, hvb, if_neg hid, hxnone] at hsome
      simp at hsome

theorem startBound_pre (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (hI : ChainEdgeInvar pcall0 codec st) (hs : st.stable = true)
    (hsy : SyncOk st) (hF : FrontierBounded st) (T : Nat)
    (hT : T ≤ st.time + st.delay + 1) : StartBound st (frontier st + 1) T := by
  intro id node hn
  have hne : (viewNode node (frontier st + 1)).eproof.isSome = false := by
    cases h : (viewNode node (frontier st + 1)).eproof.isSome with
    | false => rfl
    | true =>
      exact absurd (frontier_greatest st hF (frontier st + 1) ⟨id, node, hn, h⟩)
        (Nat.not_succ_le_self _)
  rw [if_neg (by simp [hne])]
  have hc := hI.2.2.2.2.clocks id node hn (frontier st + 1)
  have hy := hsy hs id node hn
  have h1 : (st.time : Nat) ≤ ((viewNode node (frontier st + 1)).time : Nat) + st.delay + 1 := by
    rw [hc]; exact hy
  show T ≤ (viewNode node (frontier st + 1)).time + (3 * st.delay + 3)
  exact Nat.le_trans hT (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
    (by omega))

def ArriveFresh (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    ∀ exc', (nextState pcall0 crypto codec st tr qy).extra (frontier st + 1) = some exc' →
      exc'.send = none ∧ exc'.cstable = true

theorem arrive_pendingR (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hX : ArriveFresh pcall0 params crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : ArrNF pcall0 params crypto codec atask st tr qy)
    (hLE : ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1)) :
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st + 1) := by
  have hN0 := hN
  obtain ⟨hpre, -, hs, hsy, hF, -, -, hF', hfr, -⟩ := hN
  have hlive : LiveViews st := hpre.1.2.2.2.1
  have hI : ChainEdgeInvar pcall0 codec st := hpre.1
  have hLE0 := hLE
  simp only [LeaderEntered, not_forall] at hLE
  obtain ⟨lid, lnode', hlead', hln', hnent⟩ := hLE
  have hlnone : (viewNode lnode' (frontier st + 1)).eproof.isNone = true := by
    cases h : (viewNode lnode' (frontier st + 1)).eproof <;> simp_all
  have hln'' := hln'
  rw [nextState_nodes_join pcall0 crypto codec st tr qy hlive] at hln''
  obtain ⟨ln, hln, -⟩ := joinNodes_honest_pre pcall0 crypto codec st _ lid lnode' hln''
  obtain ⟨exc, hex⟩ := Option.isSome_iff_exists.mp (hlive (frontier st + 1)).1
  have hexx : ∃ exc', (nextState pcall0 crypto codec st tr qy).extra (frontier st + 1) =
      some exc' := by
    cases htb : tr.base with
    | global g =>
      exact ⟨exc, by rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy htb, hex]⟩
    | local_ d c l =>
      rw [Bridge.nextState_extra_local pcall0 crypto codec st qy htb]
      obtain ⟨e', he', -⟩ := LiveOpenD.joinExtra_at pcall0 crypto codec st
        (rTr crypto codec tr qy) _ exc hex
      exact ⟨e', he'⟩
  obtain ⟨exc', hex'⟩ := hexx
  have hSE := frontier_spec _ hF'
  rw [hfr] at hSE
  obtain ⟨ide, ne', hne', hsome⟩ := hSE
  have hnobody : ∀ id n, HonestNode st.nodes id n →
      (viewNode n (frontier st + 1)).eproof = none := fun id n hn =>
    LiveInvar.nobody_beyond_frontier st hF id n hn _ (Nat.lt_succ_self _)
  obtain ⟨R, hR, hRle⟩ := relay_arm pcall0 crypto codec st tr qy hlive hs _ exc exc' hex hex'
    hnobody ide ne' hne' hsome lid ln hln
  obtain ⟨hsn, hcs⟩ := hX atask st tr qy hN0 hLE0 exc' hex'
  have htime' : (nextState pcall0 crypto codec st tr qy).time ≤ st.time + st.delay + 1 := by
    by_cases hv : LivePending.ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)
    · rw [(LivePending.time_nextState pcall0 crypto codec st tr qy).1 hv]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    · rw [(LivePending.time_nextState pcall0 crypto codec st tr qy).2 hv]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  refine ⟨⟨exc', lid, lnode', R, st.time + st.delay + 1, hex', hlead', hln', hlnone, hR,
    hsn, hcs, Nat.succ_le_succ hRle, ?_, htime'⟩, ?_⟩
  · exact startBound_step pcall0 crypto codec st tr qy hlive _ _
      (startBound_pre pcall0 codec st hI hs hsy hF _ (Nat.le_refl _))
  · exact LiveOpenG.arriveQuiet_holds pcall0 params crypto codec atask st tr qy hN0

def RelayEntryProposes (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ∀ e, st.extra (frontier st) = some e →
    LatchStep pcall0 crypto codec st tr qy (frontier st) e

def RelayEntryQuiet (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st)

theorem pendingR_exit (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hL : RelayEntryProposes pcall0 params crypto codec)
    (hQ : RelayEntryQuiet pcall0 params crypto codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hps : PendStep pcall0 params crypto codec st tr qy w) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hP : PendingR st (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  have hlive : LiveViews st := hps.1.1.2.2.2.1
  have hP0 := hP
  obtain ⟨⟨exc, -, -, -, T, hexc, -, -, -, -, hsn, hcs, -, hSB, ht⟩, hq⟩ := hP
  exact region_of pcall0 crypto codec st tr qy hlive hs _ T hSB ht hq
    (hQ st tr qy w hps hs hy hF hP0 hfr hE) exc hcs hsn
    (hL st tr qy w hps hs hy hF hP0 hfr hE exc hexc)

end LiveRelayStep

end ChainRestriction
