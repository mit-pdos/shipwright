import Lib4H.HotStuffRound.Task
import Lib4H.HotStuffRound.Query

open Runtime (NodeID Time)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem vproof_kept_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q)
    (hnr : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr)
    (i : Nat) (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome) :
    let n := st.nodes[i]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!
    (n.second.pp.vproof.isSome → n'.second.pp.vproof.isSome) ∧
    (n.second.p.vproof.isSome → n'.second.p.vproof.isSome) ∧
    (n.second.c.vproof.isSome → n'.second.c.vproof.isSome) := by
  intro n n'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have he : n' = n := by
      show (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get! = _
      rw [nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy i
        (by rw [hb]; trivial)]
    rw [he]; exact ⟨id, id, id⟩
  by_cases hdi : d = i
  · subst hdi
    obtain ⟨q, rfl⟩ := hq d c l hb hi
    obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hl hb hi
    have hnr0 : ¬ RetiringStep st tr := by
      exact hnr d c l hb hi
    have hr2 := mt (transition2_retiring crypto codec tr ctx0 q d c l st hb).1 hnr0
    have hr3 := mt (transition3_retiring crypto codec tr ctx0 q d c l st hb).1 hnr0
    have hr4 := mt (transition4_retiring crypto codec tr ctx0 q d c l st hb).1 hnr0
    show (n.second.pp.vproof.isSome → ((nextNodes crypto codec ctx0 pcall st tr
      (some q))[d]!.get!).second.pp.vproof.isSome) ∧
      (n.second.p.vproof.isSome → ((nextNodes crypto codec ctx0 pcall st tr
      (some q))[d]!.get!).second.p.vproof.isSome) ∧
      (n.second.c.vproof.isSome → ((nextNodes crypto codec ctx0 pcall st tr
      (some q))[d]!.get!).second.c.vproof.isSome)
    rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hi,
        getElem!_def, List.getElem?_set_self hi.1]
    simp only [Option.getD_some, Option.get!_some]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk2 hr2 h]; exact h
    · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk3 hr3 h]; exact h
    · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk4 hr4 h]; exact h
  · have he : n' = n := by
      show (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get! = _
      rw [nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy i
        (by rw [hb]; exact hdi)]
    rw [he]; exact ⟨id, id, id⟩

theorem leaderHolds_transport (params : AbstractRelayedVote.Parameters)
    (ns ns' : List (Option AbstractRelayedVote.Node))
    (hlen : ns'.length = ns.length)
    (hsome : ∀ i, i < ns.length → ns'[i]!.isSome = ns[i]!.isSome)
    (hrecv : ∀ i, i < ns.length → ns[i]!.isSome →
      ns[i]!.get!.recv.isSome → ns'[i]!.get!.recv.isSome)
    (hvp : ∀ i, i < ns.length → ns[i]!.isSome →
      ns[i]!.get!.vproof.isSome → ns'[i]!.get!.vproof.isSome)
    (h : AbstractRelayedVote.LeaderHolds params ns) :
    AbstractRelayedVote.LeaderHolds params ns' := by
  obtain ⟨⟨ln, hln, hr⟩, hall⟩ := h
  obtain ⟨hl1, hs1, rfl⟩ := honestNode_iff_get!.1 hln
  refine ⟨⟨ns'[AbstractRelayedVote.leaderOf params ns'.length]!.get!, ?_, ?_⟩, ?_⟩
  · rw [hlen]
    refine honestNode_iff_get!.2 ⟨by rw [hlen]; exact hl1, ?_, rfl⟩
    rw [hsome _ hl1]; exact hs1
  · rw [hlen]; exact hrecv _ hl1 hs1 hr
  · intro id node hn
    obtain ⟨hl', hs', rfl⟩ := honestNode_iff_get!.1 hn
    rw [hlen] at hl'
    have hs0 : ns[id]!.isSome := by rw [← hsome _ hl']; exact hs'
    exact hvp _ hl' hs0 (hall _ _ (honestNode_iff_get!.2 ⟨hl', hs0, rfl⟩))

theorem leaf_pp_get (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))[i]!.isSome
      = nodes[i]!.isSome ∧
    (nodes[i]!.isSome →
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))[i]!.get!
      = nodes[i]!.get!.second.pp) := by
  rw [getElem!_nodes1, getElem!_sumNodes2]
  cases nodes[i]! <;> simp

theorem leaf_p_get (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))[i]!.isSome
      = nodes[i]!.isSome ∧
    (nodes[i]!.isSome →
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))[i]!.get!
      = nodes[i]!.get!.second.p) := by
  rw [getElem!_nodes2, getElem!_sumNodes2]
  cases nodes[i]! <;> simp

theorem leaf_c_get (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))[i]!.isSome
      = nodes[i]!.isSome ∧
    (nodes[i]!.isSome →
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))[i]!.get!
      = nodes[i]!.get!.second.c) := by
  rw [getElem!_nodes3, getElem!_sumNodes2]
  cases nodes[i]! <;> simp

theorem leaf_len1 (nodes : List (Option Node)) :
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)).length =
      nodes.length := by
  rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]

theorem leaf_len2 (nodes : List (Option Node)) :
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)).length =
      nodes.length := by
  rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]

theorem leaf_len3 (nodes : List (Option Node)) :
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)).length =
      nodes.length := by
  rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]

theorem readyPrepare_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q)
    (hnr : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr)
    (hrk : RecvKeptNext pcall crypto codec ctx0 st tr qy)
    (h : ReadyPrepare st.extra.second.pp.params st.nodes) :
    ReadyPrepare (next pcall crypto codec ctx0 st tr qy).extra.second.pp.params
      (next pcall crypto codec ctx0 st tr qy).nodes := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  have hcs := computePrepareSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).1 hs) h.1
  have LN := leader_next pcall crypto codec ctx0 st tr qy
  have hnn := (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  unfold ReadyPrepare
  rw [hcs, LN.2.1]
  refine ⟨h.1, ?_⟩
  rcases h.2 with hu | hlh
  · left
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.1
    rw [hv] at hu ⊢
    have hu' := (sn_unanimous2 st.nodes v).1 hu
    have := unanimousPrepare_next_latch pcall crypto codec ctx0 st tr qy hs hl
      hq ⟨by rw [hv]; rfl, by rw [hv, Option.get!_some]; exact hu'⟩
    rw [hcs, hv, Option.get!_some] at this
    exact (sn_unanimous2 _ v).2 this.2
  · right
    apply leaderHolds_transport _ _ _ ?_ ?_ ?_ ?_ hlh
    · rw [leaf_len1, leaf_len1]; exact LN.2.2.2.2.1
    · intro i hi
      rw [(leaf_pp_get _ i).1, (leaf_pp_get _ i).1, hnn, nextNodes_isSome]
    · intro i hi hsi hr
      rw [leaf_len1] at hi
      rw [(leaf_pp_get _ i).1] at hsi
      rw [(leaf_pp_get _ i).2 hsi] at hr
      rw [(leaf_pp_get _ i).2 (by rw [hnn, nextNodes_isSome]; exact hsi)]
      exact (hrk i hi hsi).2.1 hr
    · intro i hi hsi hr
      rw [leaf_len1] at hi
      rw [(leaf_pp_get _ i).1] at hsi
      rw [(leaf_pp_get _ i).2 hsi] at hr
      rw [(leaf_pp_get _ i).2 (by rw [hnn, nextNodes_isSome]; exact hsi), hnn]
      exact (vproof_kept_next pcall crypto codec ctx0 st tr qy hs hl hq hnr i
        ⟨hi, hsi⟩).1 hr

theorem readyPrecommit_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q)
    (hnr : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr)
    (hrk : RecvKeptNext pcall crypto codec ctx0 st tr qy)
    (h : ReadyPrecommit st.extra.second.p.params st.nodes) :
    ReadyPrecommit (next pcall crypto codec ctx0 st tr qy).extra.second.p.params
      (next pcall crypto codec ctx0 st tr qy).nodes := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  have hcs := computePrecommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).2.1 hs) h.1
  have LN := leader_next pcall crypto codec ctx0 st tr qy
  have hnn := (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  unfold ReadyPrecommit
  rw [hcs, LN.2.2.1]
  refine ⟨h.1, ?_⟩
  rcases h.2 with hu | hlh
  · left
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.1
    rw [hv] at hu ⊢
    have hu' := (sn_unanimous3 st.nodes v).1 hu
    have := unanimousPrecommit_next_latch pcall crypto codec ctx0 st tr qy hs hl
      hq ⟨by rw [hv]; rfl, by rw [hv, Option.get!_some]; exact hu'⟩
    rw [hcs, hv, Option.get!_some] at this
    exact (sn_unanimous3 _ v).2 this.2
  · right
    apply leaderHolds_transport _ _ _ ?_ ?_ ?_ ?_ hlh
    · rw [leaf_len2, leaf_len2]; exact LN.2.2.2.2.1
    · intro i hi
      rw [(leaf_p_get _ i).1, (leaf_p_get _ i).1, hnn, nextNodes_isSome]
    · intro i hi hsi hr
      rw [leaf_len2] at hi
      rw [(leaf_p_get _ i).1] at hsi
      rw [(leaf_p_get _ i).2 hsi] at hr
      rw [(leaf_p_get _ i).2 (by rw [hnn, nextNodes_isSome]; exact hsi)]
      exact (hrk i hi hsi).2.2.1 hr
    · intro i hi hsi hr
      rw [leaf_len2] at hi
      rw [(leaf_p_get _ i).1] at hsi
      rw [(leaf_p_get _ i).2 hsi] at hr
      rw [(leaf_p_get _ i).2 (by rw [hnn, nextNodes_isSome]; exact hsi), hnn]
      exact (vproof_kept_next pcall crypto codec ctx0 st tr qy hs hl hq hnr i
        ⟨hi, hsi⟩).2.1 hr

theorem readyCommit_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q)
    (hnr : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr)
    (hrk : RecvKeptNext pcall crypto codec ctx0 st tr qy)
    (h : ReadyCommit st.extra.second.c.params st.nodes) :
    ReadyCommit (next pcall crypto codec ctx0 st tr qy).extra.second.c.params
      (next pcall crypto codec ctx0 st tr qy).nodes := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  have hcs := computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).2.2.1 hs) h.1
  have LN := leader_next pcall crypto codec ctx0 st tr qy
  have hnn := (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  unfold ReadyCommit
  rw [hcs, LN.2.2.2.1]
  refine ⟨h.1, ?_⟩
  rcases h.2 with hu | hlh
  · left
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.1
    rw [hv] at hu ⊢
    have hu' := (sn_unanimous4 st.nodes v).1 hu
    have := unanimousCommit_next_latch pcall crypto codec ctx0 st tr qy hs hl
      hq ⟨by rw [hv]; rfl, by rw [hv, Option.get!_some]; exact hu'⟩
    rw [hcs, hv, Option.get!_some] at this
    exact (sn_unanimous4 _ v).2 this.2
  · right
    apply leaderHolds_transport _ _ _ ?_ ?_ ?_ ?_ hlh
    · rw [leaf_len3, leaf_len3]; exact LN.2.2.2.2.1
    · intro i hi
      rw [(leaf_c_get _ i).1, (leaf_c_get _ i).1, hnn, nextNodes_isSome]
    · intro i hi hsi hr
      rw [leaf_len3] at hi
      rw [(leaf_c_get _ i).1] at hsi
      rw [(leaf_c_get _ i).2 hsi] at hr
      rw [(leaf_c_get _ i).2 (by rw [hnn, nextNodes_isSome]; exact hsi)]
      exact (hrk i hi hsi).2.2.2 hr
    · intro i hi hsi hr
      rw [leaf_len3] at hi
      rw [(leaf_c_get _ i).1] at hsi
      rw [(leaf_c_get _ i).2 hsi] at hr
      rw [(leaf_c_get _ i).2 (by rw [hnn, nextNodes_isSome]; exact hsi), hnn]
      exact (vproof_kept_next pcall crypto codec ctx0 st tr qy hs hl hq hnr i
        ⟨hi, hsi⟩).2.2 hr

theorem readyNext_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    ReadyNext pcall0 crypto codec st tr qy := by
  intro hs hl hq hnr hrk _
  exact ⟨fun h => readyPrepare_next _ _ _ _ _ _ _ hs hl hq hnr hrk h,
    fun h => readyPrecommit_next _ _ _ _ _ _ _ hs hl hq hnr hrk h,
    fun h => readyCommit_next _ _ _ _ _ _ _ hs hl hq hnr hrk h⟩

theorem fresh_no_vote_pre {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st) (hf : st.extra.first.send = none) (ha : LeaderOkA st)
    (k : Nat) (hk : k < st.nodes.length) (hsk : st.nodes[k]!.isSome) :
    st.nodes[k]!.get!.second.pp.send = none ∧
      st.nodes[k]!.get!.second.p.send = none := by
  have hpp : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      st.nodes[j]!.get!.second.pp.send = none := by
    intro j hj hsj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hs.1 j ⟨hj, hsj⟩
    cases hx : st.nodes[j]!.get!.second.pp.send with
    | none => rfl
    | some _ =>
      have := h11 ⟨by rw [hx]; rfl, leaderOkA_to_c st ha⟩
      rw [hf] at this; exact absurd this (by simp)
  refine ⟨hpp k hk hsk, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hs.1 k ⟨hk, hsk⟩
  cases hx : st.nodes[k]!.get!.second.p.send with
  | none => rfl
  | some _ =>
    have hc := (h10 (by rw [hx]; rfl)).1
    obtain ⟨j, hj, hsj, he⟩ := computePrepareSend_isSome_node _ hc
    rw [hpp j hj hsj] at he
    rw [← he] at hc; exact absurd hc (by simp)

def FreshStepNoVote {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
  let pcall := applyCodec pcall0 codec
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
    (Message := M1) (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)
  let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
  let st' := next pcall crypto codec ctx0 st tr qy
  st.extra.first.send = none → LeaderOkA st →
  ∀ k, k < st'.nodes.length → st'.nodes[k]!.isSome →
    st'.nodes[k]!.get!.second.pp.send = none ∧
    st'.nodes[k]!.get!.second.p.send = none ∧
    st'.nodes[k]!.get!.second.c.send = none

theorem freshSendNotReady_of {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (h : FreshStepNoVote pcall0 crypto codec st tr qy) :
    FreshSendNotReady pcall0 crypto codec st tr qy := by
  intro _ _ _ _ hf ha
  have H := h hf ha
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨k, hk, hsk, he⟩ := computePrepareSend_isSome_node _ hr.1
    have := hr.1; rw [← he, (H k hk hsk).1] at this; exact absurd this (by simp)
  · obtain ⟨k, hk, hsk, he⟩ := computePrecommitSend_isSome_node _ hr.1
    have := hr.1; rw [← he, (H k hk hsk).2.1] at this; exact absurd this (by simp)
  · obtain ⟨k, hk, hsk, he⟩ := computeCommitSend_isSome_node _ hr.1
    have := hr.1; rw [← he, (H k hk hsk).2.2] at this; exact absurd this (by simp)

def FreshStepNoPrepareVote {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
  let pcall := applyCodec pcall0 codec
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
    (Message := M1) (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)
  let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
  let st' := next pcall crypto codec ctx0 st tr qy
  st.extra.first.send = none → LeaderOkA st →
  ∀ k, k < st.nodes.length → st.nodes[k]!.isSome →
    st.nodes[k]!.get!.second.pp.send = none →
    st'.nodes[k]!.get!.second.pp.send = none

theorem freshSendNotReady_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (hico' :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      InterpretContextOkNode
        (next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy))
    (hstep : FreshStepNoPrepareVote pcall0 crypto codec st tr qy) :
    FreshSendNotReady pcall0 crypto codec st tr qy := by
  intro _ _ _ _ hf ha
  have h1' := reachable_invar_next pcall0 crypto cparams codec st tr qy h1
    hlatch h2
  have hN := (next_nodes_extra (applyCodec pcall0 codec) crypto codec
    ⟨(_root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)).ctx0, ⟨(AbstractRelayedVote.spec (Private := P2)
      (Message := M2) (Nonce := Nonce)).ctx0, (AbstractRelayedVote.spec
      (Private := P3) (Message := M3) (Nonce := Nonce)).ctx0,
      (AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)).ctx0⟩⟩ st tr qy).1
  have hnp : ¬ (computePrepareSend (next (applyCodec pcall0 codec) crypto
      codec _ st tr qy).nodes).isSome := fun hp => by
    obtain ⟨k, hk, hsk, he⟩ := computePrepareSend_isSome_node _ hp
    have hk0 : k < st.nodes.length := by
      have := hk; rw [hN, nextNodes_length] at this; exact this
    have hsk0 : st.nodes[k]!.isSome := by
      have := hsk; rw [hN, nextNodes_isSome] at this; exact this
    have h0 := hstep hf ha k hk0 hsk0 (fresh_no_vote_pre st h1 hf ha k hk0 hsk0).1
    rw [← he, h0] at hp; exact absurd hp (by simp)
  have hc := sends_causal crypto codec _ h1' hico'
  exact ⟨fun hr => hnp hr.1, fun hr => hnp (hc.2.1 hr.1),
    fun hr => hnp (hc.1 hr.1)⟩

theorem freshStepNoPrepareVote_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :
    FreshStepNoPrepareVote pcall0 crypto codec st tr qy := by
  unfold FreshStepNoPrepareVote
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' hf ha k hk hsk h0
  have hs : Sane st := h1
  have hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy :=
    (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy k
      (by rw [hb]; trivial)]
    exact h0
  by_cases hdk : d = k
  swap
  · rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy k
      (by rw [hb]; exact hdk)]
    exact h0
  subst hdk
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome := ⟨hk, hsk⟩
  obtain ⟨q, hq, hq1, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  cases hv : st'.nodes[d]!.get!.second.pp.send with
  | none => rfl
  | some v =>
    exfalso
    have hrs : ¬ RetiringStep st tr := by
      intro hr
      obtain ⟨-, -, hp', -, -⟩ :=
        (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs
        hlatch hb hd).1 hr
      have : st'.nodes[d]!.get!.second.pp.send =
          st.nodes[d]!.get!.second.pp.send := by rw [hN, hp']
      rw [this, h0] at hv; cases hv
    have hRp : st'.nodes[d]!.get!.second.pp =
        AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
        (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time
          (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp := by
      rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
          (some q) d c l hb hd]
      simp [hd.1]
    rw [hRp] at hv
    obtain ⟨-, hns, -, -⟩ :=
      fresh_prepare_send_dest pcall0 crypto codec ctx0 st tr q d c l hb
      v h0 (not_broken_children crypto codec st tr ctx0 q d c l hs
          hlatch hb hd).1
      (fun h => hrs
          ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h))
        hv
    rw [pp_now_sendable_none pcall0 crypto codec st tr q d c hq1
      (leaderOkA_to_c st ha) (Or.inr hf)] at hns
    exact absurd hns (by simp)

end HotStuffRoundRestriction
