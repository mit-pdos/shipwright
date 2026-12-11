import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.EdgeStepAll
import Lib4H.HotStuffView.RelaySpec

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelay

variable {M P Nonce : Type}

noncomputable def relayTask (st : State P) : ProofBuilder.AbstractTask Task :=
  .extraF (frontier st, .relayF (leaderId st (frontier st)))

theorem nextState_nodes_join (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) :
    (nextState pcall0 crypto codec st tr qy).nodes =
      joinNodes pcall0 crypto codec st (rTr crypto codec tr qy) := by
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
    exact (EdgeStepAll.joinNodes_global pcall0 crypto codec st _ hlive g
      (Bridge.rTr_base_global crypto codec qy hb)).symm
  | local_ d ctx l =>
    exact Bridge.nextState_nodes_local pcall0 crypto codec st qy hb

theorem viewNode_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (w : View)
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) :
    ∃ x n', n w = some x ∧ viewNode n w = x ∧
      HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' ∧
      viewNode n' w = AbstractHotStuffView.nextNode (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) (stAt st w e)
          (LiveRegion.vtrAt crypto codec (LiveOpenA.ctx0 M P Nonce) st
            (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs w) id x := by
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : st.nodes[id] = some n := by
    have h0 : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at h0; simpa using h0
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hlive w).2 id hid n hget)
  have hv : viewNode n w = x := by simp [viewNode, hx]
  obtain ⟨n', hn'⟩ := LiveOpenA.joinNodes_honest_post pcall0 crypto codec st
    (rTr crypto codec tr qy) id n hn
  obtain ⟨m, hm, hm'⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
  have hmn : m = n := LiveOpenA.honest_unique hm hn
  subst hmn
  refine ⟨x, n', hx, hv, ?_, ?_⟩
  · rw [nextState_nodes_join pcall0 crypto codec st tr qy hlive]; exact hn'
  · rw [hm']
    exact LiveOpenA.viewNode_joinNode pcall0 crypto codec st _ id m w x e hx he

theorem relayFair_unfold (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) {e : AbstractHotStuffView.ExtraState P}
    (he : st.extra (frontier st) = some e)
    (h : ProofBuilder.Fair (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Fair crypto codec pcall0) (relayTask st) st
      (rTr crypto codec tr qy)) :
    AbstractHotStuffView.Fair (pcallAt pcall0 codec (frontier st)) crypto
      (JoinProgram.codecAt codec (frontier st))
      (.relayF (leaderId st (frontier st))) (stAt st (frontier st) e)
      (LiveRegion.vtrAt crypto codec (LiveOpenA.ctx0 M P Nonce) st
        (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs (frontier st)) := by
  have hm : Dafny.IMap.Mem st.extra (frontier st) := by
    simp [Dafny.IMap.Mem, he]
  have h' := h hm
  simp only [Dafny.IMap.get, he] at h'
  exact h'

theorem pendingR_unfair (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hst : st.stable = true)
    (hF : FrontierBounded st) (hP : PendingR st (frontier st))
    (hno : ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    ¬ ProofBuilder.Fair (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Fair crypto codec pcall0) (relayTask st) st
      (rTr crypto codec tr qy) := by
  intro hfair
  obtain ⟨⟨exc, id, node, R, T, hex, hlead, hhon, hnone, hR, -, -, -, -, -⟩, -⟩ := hP
  have hv := relayFair_unfold pcall0 crypto codec st tr qy hex hfair
  have hlid : leaderId st (frontier st) = id := by simp [leaderId, hlead]
  rw [hlid] at hv
  obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
    viewNode_next pcall0 crypto codec st tr qy hlive (frontier st) exc hex id node hhon
  apply hno
  intro id2 node2 hlead2 hhon2
  have hL : leaderAt (nextState pcall0 crypto codec st tr qy) (frontier st) =
      leaderAt st (frontier st) := by
    have h1 := LiveOpenA.extra_params_next pcall0 crypto codec st tr qy hlive (frontier st)
    have h2 := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
    unfold leaderAt
    rw [h2]
    cases h3 : (nextState pcall0 crypto codec st tr qy).extra (frontier st) <;>
      cases h4 : st.extra (frontier st) <;> simp_all
  rw [hL, hlead] at hlead2
  cases hlead2
  have h22 : node2 = n' := LiveOpenA.honest_unique hhon2 hn'
  subst h22
  rw [hnext]
  have hxh : HonestNode (stAt st (frontier st) exc).nodes id x :=
    honestNode_nodesOverNat st.nodes id node (frontier st) x hhon hx
  apply hv x hxh
  refine ⟨by rw [← hvx]; exact hnone, by simp [stAt, hR], ?_, hst⟩
  obtain ⟨id1, n1, hn1, he1⟩ := frontier_spec st hF
  obtain ⟨x1, -, hx1, hvx1, -, -⟩ :=
    viewNode_next pcall0 crypto codec st tr qy hlive (frontier st) exc hex id1 n1 hn1
  exact ⟨id1, x1, honestNode_nodesOverNat st.nodes id1 n1 (frontier st) x1 hn1 hx1,
    by rw [← hvx1]; exact he1⟩

def PendRNF (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) : Prop :=
  LivePending.PendStep pcall0 params crypto codec st tr qy w ∧ st.stable = true ∧
    SyncOk st ∧ FrontierBounded st ∧ PendingR st (frontier st) ∧
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st ∧
    ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)

def PendRSendKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy w, PendRNF pcall0 params crypto codec st tr qy w →
    ∃ exc, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some exc ∧
      exc.send = none ∧ exc.cstable = true

def PendRStartKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy w T, PendRNF pcall0 params crypto codec st tr qy w →
    StartBound st (frontier st) T → st.time ≤ T →
    StartBound (nextState pcall0 crypto codec st tr qy) (frontier st) T

def PendRQuietKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy w, PendRNF pcall0 params crypto codec st tr qy w →
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st)

theorem leaderAt_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (w : View) :
    leaderAt (nextState pcall0 crypto codec st tr qy) w = leaderAt st w := by
  have h1 := LiveOpenA.extra_params_next pcall0 crypto codec st tr qy hlive w
  have h2 := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
  unfold leaderAt
  rw [h2]
  cases h3 : (nextState pcall0 crypto codec st tr qy).extra w <;>
    cases h4 : st.extra w <;> simp_all

theorem relay_kept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hst : st.stable = true) (w : View)
    (exc exc' : AbstractHotStuffView.ExtraState P) (hex : st.extra w = some exc)
    (hex' : (nextState pcall0 crypto codec st tr qy).extra w = some exc')
    (id : NodeID) (node : Node) (hhon : HonestNode st.nodes id node)
    (hnone : (viewNode node w).eproof.isNone = true) {R : Nat}
    (hR : exc.entryreach id = some R)
    (hnone' : ∀ n', HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' →
      (viewNode n' w).eproof.isNone = true) :
    ∃ R', exc'.entryreach id = some R' ∧ R' ≤ R := by
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb, hex] at hex'
    cases hex'
    exact ⟨R, hR, le_refl R⟩
  | local_ d0 ctx0' l0 =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb] at hex'
    obtain ⟨e', he', hcase⟩ :=
      LiveOpenD.joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) w exc hex
    rw [hex'] at he'
    cases he'
    rcases hcase with rfl | ⟨d, c, l, nd, xz, hvb, hnd, rfl⟩
    · exact ⟨R, hR, le_refl R⟩
    obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
      viewNode_next pcall0 crypto codec st tr qy hlive w exc hex id node hhon
    have hxh : HonestNode (stAt st w exc).nodes id x :=
      honestNode_nodesOverNat st.nodes id node w x hhon hx
    have hne := hnone' n' hn'
    rw [hnext] at hne
    have hc : if id = d then
        (AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) (AbstractHotStuffView.proxy (stAt st w exc) nd)
          (LiveRegion.vtrAt crypto codec (LiveOpenA.ctx0 M P Nonce) st
            (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs w)).eproof.isNone = true
        else x.eproof.isNone = true := by
      split_ifs with hid
      · subst hid
        have hxn : x = nd := by
          have h1 : (stAt st w exc).nodes[id]? = some (some x) := hxh
          have h2 : (stAt st w exc).nodes[id]? = some (some nd) := hnd
          rw [h1] at h2; simpa using h2
        subst hxn
        have hlt : id < (stAt st w exc).nodes.length := (List.getElem?_eq_some_iff.mp hxh).1
        simpa [AbstractHotStuffView.nextNode, hvb, hlt] using hne
      · rw [← hvx]; exact hnone
    obtain ⟨t', hle, ht'⟩ := AbstractHotStuffView.entryreach_kept_view_le
      (pcallAt pcall0 codec w) crypto (JoinProgram.codecAt codec w) (stAt st w exc) _
      d c l hvb nd hnd hst id x hxh (by simp [stAt, hR]) hc (t := R) (by simpa [stAt] using hR)
    rw [AbstractHotStuffView.nextBase_entryreach _ _ _ _ _ d c l hvb nd hnd id] at ht'
    refine ⟨t', ?_, hle⟩
    simpa only [AbstractHotStuffView.nextExtra, hvb] using ht'

theorem pendingR_kept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hSK : PendRSendKept pcall0 params crypto codec)
    (hST : PendRStartKept pcall0 params crypto codec)
    (hQK : PendRQuietKept pcall0 params crypto codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (h : PendRNF pcall0 params crypto codec st tr qy w) :
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  have h0 := h
  obtain ⟨hPS, hst, -, -, hP, -, hno⟩ := h
  have hlive : LiveViews st := hPS.1.1.2.2.2.1
  obtain ⟨⟨exc, id, node, R, T, hex, hlead, hhon, hnone, hR, -, -, hRT, hSB, htime⟩, -⟩ := hP
  obtain ⟨exc', hex', hsend', hcs'⟩ := hSK st tr qy w h0
  obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
    viewNode_next pcall0 crypto codec st tr qy hlive (frontier st) exc hex id node hhon
  have hL := leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st)
  have hnone' : ∀ m, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id m →
      (viewNode m (frontier st)).eproof.isNone = true := by
    intro m hm
    cases hc : (viewNode m (frontier st)).eproof with
    | none => rfl
    | some p =>
      exfalso; apply hno
      intro id2 node2 hl2 hh2
      rw [hL, hlead] at hl2
      cases hl2
      rw [LiveOpenA.honest_unique hh2 hm, hc]; rfl
  obtain ⟨R', hR', hle⟩ := relay_kept pcall0 crypto codec st tr qy hlive hst (frontier st)
    exc exc' hex hex' id node hhon hnone hR hnone'
  have htime' : (nextState pcall0 crypto codec st tr qy).time ≤ T := by
    by_cases hv : LivePending.ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)
    · rw [(LivePending.time_nextState pcall0 crypto codec st tr qy).1 hv]
      have hok := LiveOpenA.tickpAt_holds (M := M) (Nonce := Nonce) st (frontier st) exc hv.2 hex
      have h3 := hok.2.2 id R (by simpa [stAt] using hR)
      simp only [stAt] at h3
      exact Nat.le_trans (Nat.succ_le_succ h3) hRT
    · rw [(LivePending.time_nextState pcall0 crypto codec st tr qy).2 hv]; exact htime
  refine ⟨⟨exc', id, n', R', T, hex', by rw [hL]; exact hlead, hn', hnone' n' hn', hR',
    hsend', hcs', Nat.le_trans (Nat.succ_le_succ hle) hRT, hST st tr qy w T h0 hSB htime, htime'⟩, hQK st tr qy w h0⟩

end LiveRelay

end ChainRestriction
