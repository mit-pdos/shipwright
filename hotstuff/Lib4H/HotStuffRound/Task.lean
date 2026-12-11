import Lib4H.HotStuffRound.Extra

open Runtime (NodeID Time)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem measure_commit {P1 P2 P3 P4 Message : Type}
    (codec : Codec.Bytes Message)
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (h : ReadyCommit st.extra.second.c.params st.nodes) :
    measure_ codec atask st =
      (0, .extraF (.second (.commit { dest := atask.dest }))) := by
  unfold measure_
  simp only [h, ↓reduceIte]

theorem measure_precommit {P1 P2 P3 P4 Message : Type}
    (codec : Codec.Bytes Message)
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (hc : ¬ ReadyCommit st.extra.second.c.params st.nodes)
    (h : ReadyPrecommit st.extra.second.p.params st.nodes) :
    measure_ codec atask st = (1 +
          (if SeqUtil.find (nodesPrecommitRecvNone st.nodes) <
          st.nodes.length then
        st.nodes.length - SeqUtil.find (nodesPrecommitRecvNone st.nodes) else 0),
       .extraF (.second (.prepare
           { dest := SeqUtil.find (nodesPrecommitRecvNone st.nodes) }))) := by
  unfold measure_
  simp only [hc, h, ↓reduceIte]

theorem measure_prepare {P1 P2 P3 P4 Message : Type}
    (codec : Codec.Bytes Message)
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (hc : ¬ ReadyCommit st.extra.second.c.params st.nodes)
    (hpc : ¬ ReadyPrecommit st.extra.second.p.params st.nodes)
    (h : ReadyPrepare st.extra.second.pp.params st.nodes) :
    measure_ codec atask st = (2 + st.nodes.length +
          (if SeqUtil.find (nodesPrepareRecvNone st.nodes) <
          st.nodes.length then
        st.nodes.length - SeqUtil.find (nodesPrepareRecvNone st.nodes)
        else 0),
       .extraF (.second (.preprepare
           { dest := SeqUtil.find (nodesPrepareRecvNone st.nodes) }))) := by
  unfold measure_
  simp only [hc, hpc, h, ↓reduceIte]

theorem measure_else {P1 P2 P3 P4 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (hc : ¬ ReadyCommit st.extra.second.c.params st.nodes)
    (hpc : ¬ ReadyPrecommit st.extra.second.p.params st.nodes)
    (h : ¬ ReadyPrepare st.extra.second.pp.params st.nodes) :
    measure_ codec atask st = (3 + 2 * st.nodes.length +
        (if SeqUtil.find (nodesPreprepareRecvNone st.nodes) < st.nodes.length
        then st.nodes.length - SeqUtil.find
              (nodesPreprepareRecvNone st.nodes) else 0), .extraF (.first
           { dest := SeqUtil.find (nodesPreprepareRecvNone st.nodes) })) := by
  unfold measure_
  simp only [hc, hpc, h, ↓reduceIte]

theorem not_fair_cond {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : AbstractHotStuffRound.Task)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (h : ¬ AbstractHotStuffRound.FairHelper pcall crypto codec task st tr) :
    task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome ∧
    st.nodes[task.dest]!.get!.ccert.isNone ∧
      ¬ st.nodes[task.dest]!.get!.retired ∧ st.extra.send.isSome ∧
    st.extra.send.get!.2.isSome ∧ st.extra.deadline.isSome ∧ st.extra.pstable ∧
    st.extra.ctxok ∧ st.stable ∧
    (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      AbstractHotStuffRound.ValidContextExtra st.extra c.unseal_ ∧
      AbstractHotStuffRound.ValidContextNodes st.nodes c.unseal_ ∧
      AbstractHotStuffRound.StopOk st.nodes[d]!.get! c ∧
      AbstractHotStuffRound.MayVoteSend st.extra st.nodes[d]!.get! c ∧
      ¬ c.retire () ∧ ¬ st.nodes[d]!.get!.retired) := by
  rw [AbstractHotStuffRound.fairHelper_old] at h
  unfold AbstractHotStuffRound.FairProxy at h
  split_ifs at h with hd
  · simp only [not_imp] at h
    obtain ⟨⟨h1, h2, h2', h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := h
    refine ⟨hd.1, hd.2, h2, h2', h3, h4, h5, h6, h7, h8, ?_⟩
    intro d c l hb hdd
    have h9' := of_decide_eq_true h9
    simp only [hb] at h9'
    exact h9' hdd
  · exact absurd trivial h

theorem interpretNodes_get {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (i : Nat) (h : st.nodes[i]!.isSome) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.get! =
      interpretNodeHelper st.nodes[i]!.get! := by
  rw [getElem!_interpretNodes]
  cases hn : st.nodes[i]! with
  | none => rw [hn] at h; cases h
  | some n => rfl

theorem interpretNodes_isSome {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome =
      st.nodes[i]!.isSome := by
  rw [getElem!_interpretNodes]
  cases st.nodes[i]! <;> rfl

theorem wrap2_lockstep2 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 ctx : Context)
    (st : State P1 P2 P3 P4) (d : Nat)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∨ ctx = ctx0) :
    AbstractProtocol3.wrapTransition ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
      AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l) := by
  obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx l
  rw [hl']
  unfold AbstractProtocol3.wrapTransition
  rcases h with hd | rfl
  · have hd2 : d < (AbstractProtocol2Sum.state2 st).nodes.length ∧
        (AbstractProtocol2Sum.state2 st).nodes[d]!.isSome = true := by
      refine ⟨by simpa [AbstractProtocol2Sum.state2] using hd.1, ?_⟩
      show (AbstractProtocol2Sum.nodes2 st.nodes)[d]!.isSome = true
      rw [getElem!_sumNodes2]; simpa using hd.2
    dsimp only
    split_ifs; rfl
  · dsimp only
    split_ifs <;> rfl

theorem restrict4_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol3.transition3
        (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4)))).base =
        AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp
        only [AbstractProtocol3.transition3, AbstractProtocol2Sum.transition2,
        AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition,
        hb, hd, and_self, ↓reduceIte]
      rw [wrap2_lockstep2 codec ctx0 _ st d l (Or.inl hd)]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol3.transition3, AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd),
      wrap2_lockstep2 codec ctx0 ctx0 st d l (Or.inr rfl)]

theorem restrict4_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol3.transition3 (AbstractProtocol2Sum.codec2 codec)
        ctx0.second (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4)))).base = .global g := by
  simp only [AbstractProtocol3.transition3, AbstractProtocol3.wrapTransition,
    AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition,
    ProofBuilder.restrictTransition, hb, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol3.lockstep3]

theorem unanimousCommit_next_latch {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hS : Sane st) (hL : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    (computeCommitSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousCommit (next pcall crypto codec ctx0 st tr qy).nodes
        (computeCommitSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hS hL hq
  have hcs := computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).2.2.1 hs) h.1
  rw [hcs]
  refine ⟨h.1, fun i hi => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi ⊢
  have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome := by
    rw [nextNodes_length, nextNodes_isSome] at hi; exact hi
  obtain ⟨u1, u2⟩ := h.2 i hi'
  rw [(F i hi').2.2.1 u1]; exact ⟨u1, u2⟩

theorem unanimousPrecommit_next_latch {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hS : Sane st) (hL : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computePrecommitSend st.nodes).isSome ∧
      UnanimousPrecommit st.nodes (computePrecommitSend st.nodes).get!) :
    (computePrecommitSend
        (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousPrecommit (next pcall crypto codec ctx0 st tr qy).nodes
        (computePrecommitSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hS hL hq
  have hcs := computePrecommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).2.1 hs) h.1
  rw [hcs]
  refine ⟨h.1, fun i hi => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi ⊢
  have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome := by
    rw [nextNodes_length, nextNodes_isSome] at hi; exact hi
  obtain ⟨u1, u2⟩ := h.2 i hi'
  rw [(F i hi').2.1 u1]; exact ⟨u1, u2⟩

theorem unanimousPrepare_next_latch {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hS : Sane st) (hL : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    (computePrepareSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousPrepare (next pcall crypto codec ctx0 st tr qy).nodes
        (computePrepareSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hS hL hq
  have hcs := computePrepareSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).1 hs) h.1
  rw [hcs]
  refine ⟨h.1, fun i hi => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi ⊢
  have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome := by
    rw [nextNodes_length, nextNodes_isSome] at hi; exact hi
  obtain ⟨u1, u2⟩ := h.2 i hi'
  rw [(F i hi').1 u1]; exact ⟨u1, u2⟩

theorem leaderHonest_of_send {P1 P2 P3 P4 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3 P4) (h1 : Invar crypto codec st)
    (hsnd : (interpretSend st).isSome ∧ (interpretSend st).get!.2.isSome) :
    AbstractRelayedVote.LeaderHonest
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) ∧
      AbstractRelayedVote.LeaderHonest
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) ∧
      AbstractRelayedVote.LeaderHonest
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) := by
  obtain ⟨-, -, -, -, -, hv1, hv2, hv3, hl1, hl2, hl3, hppl, -⟩ := h1
  have hs := (interpretSend_proof st).1 hsnd
  obtain ⟨hl, hn, -⟩ := hppl hs
  have hL : ∀ prm : AbstractRelayedVote.Parameters,
      prm.leader0 = st.extra.first.params.leader0 →
      st.extra.first.params.view = prm.view →
      AbstractRelayedVote.leaderOf prm st.nodes.length = leader st := by
    intro prm h0 hv
    unfold AbstractRelayedVote.leaderOf leader
    rw [h0, ← hv]
  refine ⟨⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩,
    ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩,
    ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩⟩
  all_goals
    simp only [AbstractProtocol3.state1, AbstractProtocol3.state2,
      AbstractProtocol3.state3, AbstractProtocol2Sum.state2,
      ← AbstractProtocol3.nodes1_spec, ← AbstractProtocol3.nodes2_spec,
      ← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec,
      getElem!_nodes1, getElem!_nodes2, getElem!_nodes3, getElem!_sumNodes2,
      hL _ hl1.symm hv1, hL _ hl2.symm hv2, hL _ hl3.symm hv3]
    first | exact hl | simpa using hn

theorem reachable_task_readyCommit {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hnr : ¬ SomeRetired st.nodes)
    (hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ¬ ctx.retire () = true
      | .global _ => True)
    (hnr' :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      ¬ SomeRetired
        (next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy).nodes)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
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
    (h4 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      let st' := next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy
      Invar crypto codec st' ∧
      InterpretProtocolStableNodes st'.extra.second.p.ctxok st'.nodes)
    (hrn : ReadyNext pcall0 crypto codec st tr qy)
    (hrk :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      RecvKeptNext (applyCodec pcall0 codec) crypto codec ctx0 st tr qy)
    (h5 : ReadyCommit st.extra.second.c.params st.nodes) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition HotStuffRoundImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let fair := AbstractProtocol2Sum.Fair codec ctx0
      (spec1.Fair crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.Fair (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (spec2.Fair crypto (codecP codec) pcall0.second.pp)
        (spec3.Fair crypto (codecPC codec) pcall0.second.p)
        (spec4.Fair crypto (codecC codec) pcall0.second.c))

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have h5' := (hrn h1 hlatch (queryValidity_some crypto codec _ st tr.base qy h3)
    (notRetiringStep_of_match st tr hnret) hrk hnr').2.2 h5
  rw [measure_commit codec atask st h5,
      measure_commit codec atask st' h5']
  dsimp only
  by_cases hF :
      AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  refine Or.inr (Or.inr ⟨fun hC => hF ?_, rfl, rfl⟩)
  change AbstractRelayedVote.FairHelper
    (pcall0.second.c (codecC codec)) crypto (codecC codec) ⟨atask.dest⟩
    (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st))
    (AbstractProtocol3.transition3 (AbstractProtocol2Sum.codec2 codec)
      ctx0.second (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)) at hC
  have hlenA : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  show AbstractHotStuffRound.FairHelper (avv codec) crypto codec atask ast atr
  rw [AbstractHotStuffRound.fairHelper_old]
  intro validLocal
  split
  swap
  · trivial
  rename_i hdv
  unfold AbstractHotStuffRound.FairProxy
  intro node csend evt
  rintro ⟨-, hcc, -, hsnd, hsnd2, hdl, hps, hctx, -, -⟩
  have hok : InterpretContextOk st := of_decide_eq_true hctx
  have hd : atask.dest < st.nodes.length ∧ st.nodes[atask.dest]!.isSome := by
    refine ⟨hlenA ▸ hdv.1, ?_⟩
    have h' : (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[atask.dest]!.isSome := hdv.2
    rwa [interpretNodes_isSome] at h'
  have hnA : ast.nodes[atask.dest]!.get! =
      interpretNodeHelper st.nodes[atask.dest]!.get! :=
    interpretNodes_get codec st atask.dest hd.2
  have hcc' : st.nodes[atask.dest]!.get!.second.c.recv.isNone := by
    have h' : (ast.nodes[atask.dest]!.get!).ccert.isNone := hcc
    rw [hnA] at h'; exact h'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
  obtain ⟨-, hlead, hdcase⟩ := interpretDeadline_some_cases _ _ _ w hw
  have hcdl : st.extra.second.c.deadline.isSome := by
    rcases hdcase with h3' | ⟨-, hn, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
    · rw [h3']; rfl
    · exact absurd h5 hn
    · exact absurd h5 hn
    · exact absurd h5 hn
  have hlA : LeaderOkA st :=
    ⟨hlead.1, hlead.2, fun hr => hnr ⟨leader st, hlead.1, hlead.2, hr⟩⟩
  have hpst : InterpretProtocolStableLive st :=
    ((of_decide_eq_true hps : InterpretProtocolStable st).resolve_left
      hnr).resolve_left (not_not.2 hlA)
  have hm4 : match (AbstractProtocol3.transition3
      (AbstractProtocol2Sum.codec2 codec) ctx0.second
      (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base with
      | .local_ dest ctx _ => dest = atask.dest → ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · have hrb : (AbstractProtocol3.transition3
          (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractProtocol2Sum.state2 st)
          (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base =
          .global g := restrict4_global crypto codec ctx0 st tr qy g hb
      rw [hrb]; trivial
    · obtain ⟨ctx, hrb, hctx⟩ :=
          restrict4_local crypto codec ctx0 st tr qy d c l hb
      replace hrb : (AbstractProtocol3.transition3
          (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractProtocol2Sum.state2 st)
          (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base = _ :=
        hrb
      obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d ctx l
      obtain ⟨l', hl', -⟩ :=
          lockstep3_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
      rw [hrb, hl1, hl']
      intro hdd
      subst hdd
      obtain ⟨q, hq, -⟩ :=
          queryOk_dest pcall0 crypto cparams codec st tr qy _ c l h3 hb hd
      rw [hctx q hq hd]
      have := hnret; rw [hb] at this; exact this hd
  have hC' := AbstractRelayedVote.fairHelper_old hC
      ⟨show atask.dest < (AbstractProtocol3.nodes3
          (AbstractProtocol2Sum.nodes2 st.nodes)).length by
        rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]
        exact hd.1,
    show (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 st.nodes))[atask.dest]!.isSome by
      rw [getElem!_nodes3, getElem!_sumNodes2]; simpa using hd.2,
    show (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 st.nodes))[atask.dest]!.get!.recv.isNone by
      rw [nodes4_get]; exact hcc',
    show (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 st.nodes))[atask.dest]!.get!.retired =
        false by
      rw [nodes4_get]
      cases hr : st.nodes[atask.dest]!.get!.second.c.retired
      · rfl
      · exact absurd ⟨atask.dest, hd.1, hd.2, Or.inr (Or.inr (Or.inr hr))⟩ hnr,
    show (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 st.nodes))).isSome by
      rw [computeSend_nodes4]; exact h5.1,
    show AbstractRelayedVote.Ready st.extra.second.c.params
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))
        (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes3
          (AbstractProtocol2Sum.nodes2 st.nodes))) by
      rw [computeSend_nodes4]; exact h5.2,
    hcdl, hpst.2.2.2.1,
    (leaderHonest_of_send crypto codec st h1 ⟨hsnd, hsnd2⟩).2.2, hm4⟩
  have hcs_eq : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb : (AbstractProtocol3.transition3
        (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base =
        .global g := restrict4_global crypto codec ctx0 st tr qy g hb
    rw [hrb] at hC'
    exact hC'.elim
  obtain ⟨ctx, hrb, hctx⟩ := restrict4_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol3.transition3
      (AbstractProtocol2Sum.codec2 codec) ctx0.second
      (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base = _ := hrb
  obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l', hl', -⟩ :=
      lockstep3_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  have hl2 : AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
      .local_ d ctx.second.c l' := by rw [hl1]; exact hl'
  rw [hrb, hl2] at hC'
  cases l' with
  | interrupt => exact False.elim hC'.1
  | timeout t => exact False.elim hC'.1
  | message cr src m ps =>
  obtain ⟨-, hdd, hcase⟩ := hC'
  replace hdd : d = atask.dest := hdd
  have hdA : atask.dest = d := hdd.symm
  rw [hdA] at hd hnA hcc'
  obtain ⟨-, -, hll⟩ :=
      lockstep4_message_inv codec d ctx l d ctx.second.c cr src m ps hl2
  obtain ⟨q, hq, -, -, -, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  have hacc : AbstractRelayedVote.AcceptCertificateHelper (codecC codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.c
        st.extra.second.c.params st.extra.second.c.priv
        (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d m
            (EnumeratedNetwork.signMessages crypto ps src) ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecC codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.c
        st.extra.second.c.params st.extra.second.c.priv
        (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d m
          (EnumeratedNetwork.signMessages crypto ps src) := by
    rcases hcase with ⟨-, hmv⟩ | hmc
    · unfold AbstractRelayedVote.MessageVoteReceiveOk at hmv
      rw [hrb, hl2] at hmv
      have hacc0 : AbstractRelayedVote.AcceptCertificateHelper (codecC codec)
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          pcall.second.c st.extra.second.c.params st.extra.second.c.priv
          (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes3
            (AbstractProtocol2Sum.nodes2 st.nodes)))
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
            st.nodes)).length
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
            st.nodes))[atask.dest]!.get!
          d m (EnumeratedNetwork.signMessages crypto ps src) := hmv
      rw [computeSend_nodes4, ← AbstractProtocol3.nodes3_spec,
        ← AbstractProtocol2Sum.nodes2_spec, nodes4_get, hdA] at hacc0
      exact Or.inl hacc0
    · unfold AbstractRelayedVote.MessageCertificateReceiveOk at hmc
      rw [hrb, hl2] at hmc
      have hacc0 : AbstractRelayedVote.AcceptRelayedCertificateHelper
          (codecC codec) (HotStuffRoundAPI.checkViewProof c.unseal_)
          pcall.second.c st.extra.second.c.params st.extra.second.c.priv
          (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes3
            (AbstractProtocol2Sum.nodes2 st.nodes)))
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
            st.nodes)).length
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
            st.nodes))[atask.dest]!.get!
          d m (EnumeratedNetwork.signMessages crypto ps src) := hmc
      rw [computeSend_nodes4, ← AbstractProtocol3.nodes3_spec,
        ← AbstractProtocol2Sum.nodes2_spec, nodes4_get, hdA] at hacc0
      exact Or.inr hacc0
  have hatrb :
      atr.base = .local_ d c (.message cr src m ps) := by rw [← hll]; exact hb
  have he : evt = .message m
      (EnumeratedNetwork.signMessages crypto ps src) := by
    show EnumeratedNetwork.transitionEvent crypto atr.base = _
    rw [hatrb]; rfl
  rw [hll]
  refine ⟨trivial, hdd, ?_⟩
  unfold AbstractHotStuffRound.CommitReceiveTransitionOk
  rw [he]
  have hph_eq : ∀ msg sigs,
      (avv codec).phase (HotStuffRoundAPI.checkViewProof c.unseal_)
      ast.extra.priv d msg sigs = interpretPhaseHelper codec pcall
        (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d msg sigs :=
    fun _ _ => rfl
  have hcsend : csend = computeCommitSend st.nodes := hcs_eq
  have hnv : node.vproof = st.nodes[d]!.get!.second.p.vproof := by
    show (ast.nodes[atask.dest]!.get!).vproof = _
    rw [hdA, hnA]; rfl
  have hpc : st.nodes[d]!.get!.second.p.vproof =
      st.nodes[d]!.get!.second.c.vproof :=
    (hok.2.2.2.2.1 d hd).2.2.2.2.2.2.2.1
  by_cases hv : AbstractRelayedVote.AcceptCertificateHelper (codecC codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.c
        st.extra.second.c.params st.extra.second.c.priv
        (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d m
            (EnumeratedNetwork.signMessages crypto ps src)
  · obtain ⟨mm, hm⟩ := decode4_commit codec m hv.2.1.2.1
    have hph := interpretPhase_commit codec pcall
      (HotStuffRoundAPI.checkViewProof c.unseal_) st d m _ hd hv
    refine ⟨by simp [hm], by rw [hcsend]; exact hv.1, ?_, ?_, ?_, ?_⟩
    · rw [hph_eq, hph]; trivial
    · rw [hph_eq, hph, hcsend]; exact hv.2.2.2.2.2
    · intro hvn
      exfalso
      have hpv : st.nodes[d]!.get!.second.p.vproof.isSome := by
        rw [hpc]; exact hv.2.2.1
      rw [hnv] at hvn
      cases hx : st.nodes[d]!.get!.second.p.vproof
      · rw [hx] at hpv; exact absurd hpv (by simp)
      · rw [hx] at hvn; exact absurd hvn (by simp)
    · show (ast.nodes[atask.dest]!.get!).ccert.isNone
      rw [hdA, hnA]; exact hcc'
  · have hr := hacc.resolve_left hv
    obtain ⟨mm, hm⟩ := decode4_commit codec m hr.2.1.1
    have hph := interpretPhase_commit_relayed codec pcall
      (HotStuffRoundAPI.checkViewProof c.unseal_) st d m _ hd hv hr
    refine ⟨by simp [hm], by rw [hcsend]; exact hr.1, ?_, ?_, ?_, ?_⟩
    · rw [hph_eq, hph]; trivial
    · rw [hph_eq, hph, hcsend]
    · intro hvn
      have hpn : st.nodes[d]!.get!.second.p.vproof = none := by
        rw [hnv] at hvn; simpa using hvn
      have hcn : st.nodes[d]!.get!.second.c.vproof = none := by
        rw [← hpc]; exact hpn
      obtain ⟨-, ⟨hdec, hdc, hfl, hlv, hpf, hcx⟩, -, -⟩ := hr
      have hpf' := hpf.resolve_left (by rw [hcn]; simp)
      have hex : AbstractRelayedVote.DecodeExclusive pcall.second.c :=
        hq4.2.2.2.2.2.2.2.2.2.2.2.1
      have hdn : (pcall.second.c.decode m
          (EnumeratedNetwork.signMessages crypto ps src)).isSome = false := by
        cases h : (pcall.second.c.decode m
            (EnumeratedNetwork.signMessages crypto ps src)).isSome
        · rfl
        · have := hex m _ h
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hdc; exact absurd hdc (by simp)
      have hmp : AbstractRelayedVote.messageProof pcall.second.c m
          (EnumeratedNetwork.signMessages crypto ps src) =
          (pcall.second.c.decodeCert m
            (EnumeratedNetwork.signMessages crypto ps src)).get!.2.2.get! := by
        unfold AbstractRelayedVote.messageProof; simp [hdn]
      have hvp : (avv codec).vproof c.unseal_ ast.extra.priv d m
          (EnumeratedNetwork.signMessages crypto ps src) =
          some (AbstractRelayedVote.messageProof pcall.second.c m
            (EnumeratedNetwork.signMessages crypto ps src)) := by
        show interpretViewProofHelper codec pcall c.unseal_
          (interpretPrivate st) d m
              (EnumeratedNetwork.signMessages crypto ps src) = _
        unfold interpretViewProofHelper interpretPrivate
        have hen : EntersView (codecC codec)
            (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.c
            st.extra.second.c.params st.extra.second.c.priv st.nodes.length
            st.nodes[d]!.get!.second.c d m
            (EnumeratedNetwork.signMessages crypto ps src) :=
          ⟨by rw [hcn]; rfl, Or.inr ⟨hdec, hdc, hfl, hlv, Or.inr hpf', hcx⟩⟩
        simp [hm, hd]
        rw [← getElem!_pos st.nodes d hd.1]
        exact ⟨hd.2, hpn, hen⟩
      refine ⟨by rw [hvp]; rfl, ?_⟩
      rw [hvp, Option.get!_some, hmp]
      exact hpf'.2
    · show (ast.nodes[atask.dest]!.get!).ccert.isNone
      rw [hdA, hnA]; exact hcc'

theorem restrict2_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol3.transition1
        (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4)))).base =
        AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp
        only [AbstractProtocol3.transition1, AbstractProtocol2Sum.transition2,
        AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition,
        hb, hd, and_self, ↓reduceIte]
      rw [wrap2_lockstep2 codec ctx0 _ st d l (Or.inl hd)]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol3.transition1, AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd),
      wrap2_lockstep2 codec ctx0 ctx0 st d l (Or.inr rfl)]

theorem restrict2_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol3.transition1 (AbstractProtocol2Sum.codec2 codec)
        ctx0.second (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4)))).base = .global g := by
  simp only [AbstractProtocol3.transition1, AbstractProtocol3.wrapTransition,
    AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition,
    ProofBuilder.restrictTransition, hb, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol3.lockstep1]

theorem restrict3_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol3.transition2
        (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4)))).base =
        AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp
        only [AbstractProtocol3.transition2, AbstractProtocol2Sum.transition2,
        AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition,
        hb, hd, and_self, ↓reduceIte]
      rw [wrap2_lockstep2 codec ctx0 _ st d l (Or.inl hd)]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol3.transition2, AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd),
      wrap2_lockstep2 codec ctx0 ctx0 st d l (Or.inr rfl)]

theorem restrict3_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol3.transition2 (AbstractProtocol2Sum.codec2 codec)
        ctx0.second (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4)))).base = .global g := by
  simp only [AbstractProtocol3.transition2, AbstractProtocol3.wrapTransition,
    AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition,
    ProofBuilder.restrictTransition, hb, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol3.lockstep2]

theorem nodesCommitSendsNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesCommitSendsNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.c.send.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesCommitSendsNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesCommitSendsNone, Dafny.Seq.getElem_gen]

theorem nodesPrecommitSendsNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesPrecommitSendsNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.p.send.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesPrecommitSendsNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesPrecommitSendsNone, Dafny.Seq.getElem_gen]

theorem nodesPrepareSendsNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesPrepareSendsNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.pp.send.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesPrepareSendsNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesPrepareSendsNone, Dafny.Seq.getElem_gen]

theorem find_mono (p p' : List Bool) (hl : p'.length = p.length)
    (h : ∀ i, i < p.length → p'[i]! = true → p[i]! = true) :
    SeqUtil.find p ≤ SeqUtil.find p' := by
  have h1 := SeqUtil.find_spec p
  have h2 := SeqUtil.find_spec p'
  by_cases hlt : SeqUtil.find p' < p'.length
  · have ht : p'[SeqUtil.find p']! = true := by
      rw [getElem!_pos p' _ hlt]; exact h2.2 hlt
    exact SeqUtil.find_le_of_getElem! p _ (by omega) (h _ (by omega) ht)
  · omega

theorem find_at (p : List Bool) (h : SeqUtil.find p < p.length) :
    p[SeqUtil.find p]! = true := by
  rw [getElem!_pos p _ h]; exact (SeqUtil.find_spec p).2 h

theorem nodesPreprepareRecvNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesPreprepareRecvNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.first.recv.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesPreprepareRecvNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesPreprepareRecvNone, Dafny.Seq.getElem_gen]

theorem preprepare_recvNone_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length)
    (hk : RecvKeptNext pcall crypto codec ctx0 st tr qy)
    (h : (nodesPreprepareRecvNone (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesPreprepareRecvNone st.nodes)[i]! = true := by
  have hk' := hk i hi
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h hk'
  rw [nodesPreprepareRecvNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesPreprepareRecvNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hk2 := (hk' h.1).1
  have h2 := h.2
  cases hx : st.nodes[i]!.get!.first.recv with
  | none => rfl
  | some v =>
    exfalso
    have h3 := hk2 (by rw [hx]; rfl)
    rw [Option.isNone_iff_eq_none] at h2
    rw [h2] at h3; exact absurd h3 (by simp)

theorem nodesPrepareRecvNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesPrepareRecvNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.pp.recv.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesPrepareRecvNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesPrepareRecvNone, Dafny.Seq.getElem_gen]

theorem prepare_recvNone_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length)
    (hk : RecvKeptNext pcall crypto codec ctx0 st tr qy)
    (h : (nodesPrepareRecvNone (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesPrepareRecvNone st.nodes)[i]! = true := by
  have hk' := hk i hi
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h hk'
  rw [nodesPrepareRecvNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesPrepareRecvNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hk2 := (hk' h.1).2.1
  have h2 := h.2
  cases hx : st.nodes[i]!.get!.second.pp.recv with
  | none => rfl
  | some v =>
    exfalso
    have h3 := hk2 (by rw [hx]; rfl)
    rw [Option.isNone_iff_eq_none] at h2
    rw [h2] at h3; exact absurd h3 (by simp)

theorem nodesPrecommitRecvNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesPrecommitRecvNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.p.recv.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesPrecommitRecvNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesPrecommitRecvNone, Dafny.Seq.getElem_gen]

theorem precommit_recvNone_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length)
    (hk : RecvKeptNext pcall crypto codec ctx0 st tr qy)
    (h : (nodesPrecommitRecvNone (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesPrecommitRecvNone st.nodes)[i]! = true := by
  have hk' := hk i hi
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h hk'
  rw [nodesPrecommitRecvNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesPrecommitRecvNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hk2 := (hk' h.1).2.2.1
  have h2 := h.2
  cases hx : st.nodes[i]!.get!.second.p.recv with
  | none => rfl
  | some v =>
    exfalso
    have h3 := hk2 (by rw [hx]; rfl)
    rw [Option.isNone_iff_eq_none] at h2
    rw [h2] at h3; exact absurd h3 (by simp)

theorem commit_sends_none_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length) (hS : Sane st) (hL : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) (h : (nodesCommitSendsNone
        (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesCommitSendsNone st.nodes)[i]! = true := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h
  rw [nodesCommitSendsNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesCommitSendsNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  by_contra hc
  have hs : st.nodes[i]!.get!.second.c.send.isSome := by
    cases hx : st.nodes[i]!.get!.second.c.send
    · rw [hx] at hc; exact absurd rfl hc
    · rfl
  have := h.2
  rw [(nextNodes_node_facts pcall crypto codec ctx0 st tr qy hS hL hq i
      ⟨hi, h.1⟩).2.2.1 hs] at this
  exact hc this

theorem precommit_sends_none_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length) (hS : Sane st) (hL : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) (h : (nodesPrecommitSendsNone
        (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesPrecommitSendsNone st.nodes)[i]! = true := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h
  rw [nodesPrecommitSendsNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesPrecommitSendsNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  by_contra hc
  have hs : st.nodes[i]!.get!.second.p.send.isSome := by
    cases hx : st.nodes[i]!.get!.second.p.send
    · rw [hx] at hc; exact absurd rfl hc
    · rfl
  have := h.2
  rw [(nextNodes_node_facts pcall crypto codec ctx0 st tr qy hS hL hq i
      ⟨hi, h.1⟩).2.1 hs] at this
  exact hc this

theorem prepare_sends_none_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length) (hS : Sane st) (hL : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) (h : (nodesPrepareSendsNone
        (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesPrepareSendsNone st.nodes)[i]! = true := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h
  rw [nodesPrepareSendsNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesPrepareSendsNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  by_contra hc
  have hs : st.nodes[i]!.get!.second.pp.send.isSome := by
    cases hx : st.nodes[i]!.get!.second.pp.send
    · rw [hx] at hc; exact absurd rfl hc
    · rfl
  have := h.2
  rw [(nextNodes_node_facts pcall crypto codec ctx0 st tr qy hS hL hq i
      ⟨hi, h.1⟩).1 hs] at this
  exact hc this

theorem find_before (p : List Bool) (i : Nat) (h : i < SeqUtil.find p) :
    p[i]! = false := by
  have hl := (SeqUtil.find_spec p).1
  rw [getElem!_pos p i (by omega)]
  exact SeqUtil.find_at p i h

theorem reachable_task_readyPrecommit {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hnr : ¬ SomeRetired st.nodes)
    (hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ¬ ctx.retire () = true
      | .global _ => True)
    (hnr' :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      ¬ SomeRetired
        (next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy).nodes)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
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
    (h4 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      let st' := next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy
      Invar crypto codec st' ∧
      InterpretProtocolStableNodes st'.extra.second.p.ctxok st'.nodes)
    (hrn : ReadyNext pcall0 crypto codec st tr qy)
    (hrv : RecvVproof st)
    (hrk :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      RecvKeptNext (applyCodec pcall0 codec) crypto codec ctx0 st tr qy)
    (h5 : ¬ ReadyCommit st.extra.second.c.params st.nodes)
    (h6 : ReadyPrecommit st.extra.second.p.params st.nodes) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition HotStuffRoundImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let fair := AbstractProtocol2Sum.Fair codec ctx0
      (spec1.Fair crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.Fair (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (spec2.Fair crypto (codecP codec) pcall0.second.pp)
        (spec3.Fair crypto (codecPC codec) pcall0.second.p)
        (spec4.Fair crypto (codecC codec) pcall0.second.c))

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  by_cases hF :
      AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  obtain ⟨-, -, -, -, hsnd, hsnd2, hdl, hps, hctx, -, hvl⟩ :=
      not_fair_cond _ _ _ _ _ _ hF
  have hok : InterpretContextOk st := of_decide_eq_true hctx
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
  obtain ⟨-, hlead, hdcase⟩ := interpretDeadline_some_cases _ _ _ w hw
  have hlA : LeaderOkA st :=
    ⟨hlead.1, hlead.2, fun hr => hnr ⟨leader st, hlead.1, hlead.2, hr⟩⟩
  have hpst : InterpretProtocolStableLive st :=
    ((of_decide_eq_true hps : InterpretProtocolStable st).resolve_left
      hnr).resolve_left (not_not.2 hlA)
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (next pcall crypto codec ctx0 st tr qy).nodes.length = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_length]
  by_cases hc' : ReadyCommit st'.extra.second.c.params st'.nodes
  · rw [measure_precommit codec atask st h5 h6,
        measure_commit codec atask st' hc']
    dsimp only
    right; left; omega
  have hp' := (hrn h1 hlatch (queryValidity_some crypto codec _ st tr.base qy h3)
    (notRetiringStep_of_match st tr hnret) hrk hnr').2.1 h6
  rw [measure_precommit codec atask st h5 h6, measure_precommit codec
      atask st' hc' hp']
  dsimp only
  right
  rw [hlen']
  have hlc : (nodesPrecommitRecvNone st.nodes).length = st.nodes.length :=
    (nodesPrecommitRecvNone_spec _).symm
  have hlc' : (nodesPrecommitRecvNone st'.nodes).length = st.nodes.length := by
    rw [← nodesPrecommitRecvNone_spec, hlen']
  have hc0 : SeqUtil.find (nodesPrecommitRecvNone st.nodes) <
      st.nodes.length := by
    by_contra hge
    apply h5
    refine readyCommit_of_all crypto codec st h1 hok hpst hnr hrv
      (fun i hh => ?_)
    have hi := hh.1
    have hs := hh.2
    have hf := find_before (nodesPrecommitRecvNone st.nodes) i
      (by
        have h1' : i < st.nodes.length := hh.1
        have h2' : ¬ SeqUtil.find (nodesPrecommitRecvNone st.nodes) <
            st.nodes.length := hge
        exact Nat.lt_of_lt_of_le h1' (Nat.le_of_not_lt h2'))
    rw [nodesPrecommitRecvNone_at _ i hi, hs] at hf
    simpa using hf
  have hmono : SeqUtil.find (nodesPrecommitRecvNone st.nodes) ≤
      SeqUtil.find (nodesPrecommitRecvNone st'.nodes) :=
    find_mono _ _ (by rw [hlc, hlc'])
      (fun i hi h => precommit_recvNone_next pcall crypto codec ctx0 st tr qy i
        (by omega) hrk h)
  by_cases heq : SeqUtil.find (nodesPrecommitRecvNone st'.nodes) =
      SeqUtil.find (nodesPrecommitRecvNone st.nodes)
  swap
  · left
    have : SeqUtil.find (nodesPrecommitRecvNone st.nodes) <
        SeqUtil.find (nodesPrecommitRecvNone st'.nodes) :=
          lt_of_le_of_ne hmono (Ne.symm heq)
    split_ifs <;> omega
  right
  refine ⟨?_, by rw [heq], by rw [heq]⟩
  intro hC
  set cid0 := SeqUtil.find (nodesPrecommitRecvNone st.nodes) with hcid0
  change AbstractRelayedVote.FairHelper
    (pcall0.second.p (codecPC codec)) crypto (codecPC codec) ⟨cid0⟩
    (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st))
    (AbstractProtocol3.transition2 (AbstractProtocol2Sum.codec2 codec)
      ctx0.second (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)) at hC
  have hct : (nodesPrecommitRecvNone st.nodes)[cid0]! = true :=
      find_at _ (by omega)
  rw [nodesPrecommitRecvNone_at _ _ hc0] at hct
  simp only [Bool.and_eq_true] at hct
  obtain ⟨hcs0, hcn0⟩ := hct
  have hd : cid0 < st.nodes.length ∧ st.nodes[cid0]!.isSome := ⟨hc0, hcs0⟩
  have hpr0 : st.nodes[cid0]!.get!.second.p.recv.isNone := hcn0
  have hpcdl : st.extra.second.p.deadline.isSome := by
    rcases hdcase with h3' | ⟨-, -, p, hp, -⟩ | ⟨-, -, -, hn6, -⟩ |
        ⟨-, -, -, hn6, -⟩
    · exfalso; apply h5
      have := hok.2.2.2.2.2.2 (by rw [h3']; rfl)
      exact this.2.2.resolve_right hnr
    · rw [hp]; rfl
    · exact absurd h6 hn6
    · exact absurd h6 hn6
  have hm3 : match (AbstractProtocol3.transition2
      (AbstractProtocol2Sum.codec2 codec) ctx0.second
      (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base with
      | .local_ dest ctx _ => dest = cid0 → ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · have hrb : (AbstractProtocol3.transition2
          (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractProtocol2Sum.state2 st)
          (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base =
          .global g := restrict3_global crypto codec ctx0 st tr qy g hb
      rw [hrb]; trivial
    · obtain ⟨ctx, hrb, hctx⟩ :=
          restrict3_local crypto codec ctx0 st tr qy d c l hb
      replace hrb : (AbstractProtocol3.transition2
          (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractProtocol2Sum.state2 st)
          (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base = _ :=
        hrb
      obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d ctx l
      obtain ⟨l', hl', -⟩ :=
          lockstep2_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
      rw [hrb, hl1, hl']
      intro hdd
      subst hdd
      obtain ⟨q, hq, -⟩ :=
          queryOk_dest pcall0 crypto cparams codec st tr qy _ c l h3 hb hd
      rw [hctx q hq hd]
      have := hnret; rw [hb] at this; exact this hd
  have hC' := AbstractRelayedVote.fairHelper_old hC
      ⟨show cid0 < (AbstractProtocol3.nodes2
          (AbstractProtocol2Sum.nodes2 st.nodes)).length by
        rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
        exact hd.1,
    show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))[cid0]!.isSome by
      rw [getElem!_nodes2, getElem!_sumNodes2]; simpa using hd.2,
    show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))[cid0]!.get!.recv.isNone by
      rw [nodes3_get]; exact hpr0,
    show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))[cid0]!.get!.retired =
        false by
      rw [nodes3_get]
      cases hr : st.nodes[cid0]!.get!.second.p.retired
      · rfl
      · exact absurd ⟨cid0, hd.1, hd.2, Or.inr (Or.inr (Or.inl hr))⟩ hnr,
    show (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))).isSome by
      rw [computeSend_nodes3]; exact h6.1,
    show AbstractRelayedVote.Ready st.extra.second.p.params
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes))
        (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes2
          (AbstractProtocol2Sum.nodes2 st.nodes))) by
      rw [computeSend_nodes3]; exact h6.2,
    hpcdl, hpst.2.2.1,
    (leaderHonest_of_send crypto codec st h1 ⟨hsnd, hsnd2⟩).2.1, hm3⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb : (AbstractProtocol3.transition2
        (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base =
        .global g := restrict3_global crypto codec ctx0 st tr qy g hb
    rw [hrb] at hC'
    exact hC'.elim
  obtain ⟨ctx, hrb, hctx⟩ := restrict3_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol3.transition2
      (AbstractProtocol2Sum.codec2 codec) ctx0.second
      (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base = _ := hrb
  obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l', hl', -⟩ :=
      lockstep2_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  have hl2 : AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
      .local_ d ctx.second.p l' := by rw [hl1]; exact hl'
  rw [hrb, hl2] at hC'
  cases l' with
  | interrupt => exact False.elim hC'.1
  | timeout t => exact False.elim hC'.1
  | message cr src m ps =>
  obtain ⟨-, hdd, hcase⟩ := hC'
  replace hdd : d = cid0 := hdd
  rw [← hdd] at hd
  obtain ⟨q, hq, -, -, hq3, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  have hb3 : (transition3 crypto codec tr ctx0 (some q)).base =
      .local_ d (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
          (.message cr src m ps) := by
    rw [transition3_local crypto codec tr ctx0 q d c l hb]
    exact hl2
  have hk := (not_broken_children crypto codec st tr ctx0 q d c l h1 hlatch hb
    hd).2.1
  have hnrt : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun hr => by
    have hr' := (transition3_retiring crypto codec tr ctx0 q d c l st hb).1 hr
    unfold RetiringStep at hr'; rw [hb] at hr'
    have := hnret; rw [hb] at this; exact this hd hr'.1
  have hR : st'.nodes[d]!.get!.second.p =
      AbstractRelayedVote.nextNodeLocal pcall.second.p crypto (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p := by
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]!.get!.second.p = _
    rw [hq, (next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
      nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd,
      getElem!_set_same _ _ _ hd.1]
    rfl
  have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
    refine ⟨by rw [hlen']; exact hd.1, ?_⟩
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]!.isSome = true
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_isSome]
    exact hd.2
  have hrs : st'.nodes[d]!.get!.second.p.recv.isSome := by
    rw [hR]
    rcases hcase with ⟨-, hmv⟩ | hmc
    · unfold AbstractRelayedVote.MessageVoteReceiveOk at hmv
      rw [hrb, hl2] at hmv
      have hacc0 : AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
          (RelayedVoteAPI.checkViewProof (HotStuffRoundImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
              c).second.p.unseal_)
          pcall.second.p st.extra.second.p.params st.extra.second.p.priv
          (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes2
            (AbstractProtocol2Sum.nodes2 st.nodes)))
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
            st.nodes)).length
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
            st.nodes))[cid0]!.get!
          d m (EnumeratedNetwork.signMessages crypto ps src) := hmv
      rw [computeSend_nodes3, ← AbstractProtocol3.nodes2_spec,
        ← AbstractProtocol2Sum.nodes2_spec, nodes3_get, ← hdd] at hacc0
      have hcert := hq3.2.2.2.2.2.2.2.2.2.1 d m
        (EnumeratedNetwork.signMessages crypto ps src) hacc0.2.1.2.2.2.1
        hacc0.2.2.2.2.1
      rw [vote_nextNodeLocal_recv_accept pcall.second.p crypto (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p hk hnrt d _ cr src m ps hok.2.2.1 hb3 hacc0
        hcert]
      rfl
    · unfold AbstractRelayedVote.MessageCertificateReceiveOk at hmc
      rw [hrb, hl2] at hmc
      have hacc0 : AbstractRelayedVote.AcceptRelayedCertificateHelper
          (codecPC codec)
          (RelayedVoteAPI.checkViewProof (HotStuffRoundImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
              c).second.p.unseal_)
          pcall.second.p st.extra.second.p.params st.extra.second.p.priv
          (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes2
            (AbstractProtocol2Sum.nodes2 st.nodes)))
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
            st.nodes)).length
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
            st.nodes))[cid0]!.get!
          d m (EnumeratedNetwork.signMessages crypto ps src) := hmc
      rw [computeSend_nodes3, ← AbstractProtocol3.nodes2_spec,
        ← AbstractProtocol2Sum.nodes2_spec, nodes3_get, ← hdd] at hacc0
      have hs : AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.p
          (transition3 crypto codec tr ctx0 (some q)) := by
        unfold AbstractRelayedVote.ContextStepOk AbstractRelayedVote.RetireOk
        rw [hb3]
        exact ⟨fun h => False.elim h.1, fun hr =>
          absurd ⟨d, hd.1, hd.2, Or.inr (Or.inr (Or.inl hr))⟩ hnr⟩
      rw [vote_nextNodeLocal_recv_relayed pcall.second.p crypto
        (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p hk hnrt d _ cr src m ps hok.2.2.1 hs
        hq3.2.2.2.2.2.2.2.2.2.2.2.1 hb3 hacc0]
      rfl
  have hok' : InterpretContextOk st' :=
    reachable_context_ok_next pcall0 crypto cparams codec st tr qy h1 hlatch
      hok h3 (by
        rw [hb]
        intro _ hdv
        exact ⟨(hvl d c _ hb hdv).1, (hvl d c _ hb hdv).2.1⟩)
  have hct' : (nodesPrecommitRecvNone st'.nodes)[SeqUtil.find
      (nodesPrecommitRecvNone st'.nodes)]! =
      true := find_at _ (by rw [hlc']; omega)
  rw [heq, ← hdd, nodesPrecommitRecvNone_at _ _ hd'.1] at hct'
  simp only [Bool.and_eq_true] at hct'
  have hpn := hct'.2
  rw [Option.isNone_iff_eq_none] at hpn
  rw [hpn] at hrs; exact absurd hrs (by simp)

theorem reachable_task_readyPrepare {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hnr : ¬ SomeRetired st.nodes)
    (hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ¬ ctx.retire () = true
      | .global _ => True)
    (hnr' :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      ¬ SomeRetired
        (next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy).nodes)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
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
    (h4 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      let st' := next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy
      Invar crypto codec st' ∧
      InterpretProtocolStableNodes st'.extra.second.p.ctxok st'.nodes)
    (hrn : ReadyNext pcall0 crypto codec st tr qy)
    (hrv : RecvVproof st)
    (hrk :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      RecvKeptNext (applyCodec pcall0 codec) crypto codec ctx0 st tr qy)
    (h5 : ¬ ReadyCommit st.extra.second.c.params st.nodes)
    (h5' : ¬ ReadyPrecommit st.extra.second.p.params st.nodes)
    (h6 : ReadyPrepare st.extra.second.pp.params st.nodes) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition HotStuffRoundImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let fair := AbstractProtocol2Sum.Fair codec ctx0
      (spec1.Fair crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.Fair (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (spec2.Fair crypto (codecP codec) pcall0.second.pp)
        (spec3.Fair crypto (codecPC codec) pcall0.second.p)
        (spec4.Fair crypto (codecC codec) pcall0.second.c))

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  by_cases hF :
      AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  obtain ⟨-, -, -, -, hsnd, hsnd2, hdl, hps, hctx, -, -⟩ :=
      not_fair_cond _ _ _ _ _ _ hF
  have hok : InterpretContextOk st := of_decide_eq_true hctx
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
  obtain ⟨-, hlead, hdcase⟩ := interpretDeadline_some_cases _ _ _ w hw
  have hlA : LeaderOkA st :=
    ⟨hlead.1, hlead.2, fun hr => hnr ⟨leader st, hlead.1, hlead.2, hr⟩⟩
  have hpst : InterpretProtocolStableLive st :=
    ((of_decide_eq_true hps : InterpretProtocolStable st).resolve_left
      hnr).resolve_left (not_not.2 hlA)
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (next pcall crypto codec ctx0 st tr qy).nodes.length = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_length]
  by_cases hc' : ReadyCommit st'.extra.second.c.params st'.nodes
  · rw [measure_prepare codec atask st h5 h5' h6,
        measure_commit codec atask st' hc']
    dsimp only
    right; left; omega
  by_cases hpc' : ReadyPrecommit st'.extra.second.p.params st'.nodes
  · rw [measure_prepare codec atask st h5 h5' h6,
        measure_precommit codec atask st' hc' hpc']
    dsimp only
    right; left
    rw [hlen']
    split_ifs <;> omega
  have hp' := (hrn h1 hlatch (queryValidity_some crypto codec _ st tr.base qy h3)
    (notRetiringStep_of_match st tr hnret) hrk hnr').1 h6
  rw [measure_prepare codec atask st h5 h5' h6, measure_prepare codec
      atask st' hc' hpc' hp']
  dsimp only
  right
  rw [hlen']
  have hlc : (nodesPrepareRecvNone st.nodes).length = st.nodes.length :=
    (nodesPrepareRecvNone_spec _).symm
  have hlc' : (nodesPrepareRecvNone st'.nodes).length = st.nodes.length := by
    rw [← nodesPrepareRecvNone_spec, hlen']
  have hc0 : SeqUtil.find (nodesPrepareRecvNone st.nodes) <
      st.nodes.length := by
    by_contra hge
    apply h5'
    refine readyPrecommit_of_all crypto codec st h1 hok hpst hnr hrv
      (fun i hh => ?_)
    have hi := hh.1
    have hs := hh.2
    have hf := find_before (nodesPrepareRecvNone st.nodes) i
      (by
        have h1' : i < st.nodes.length := hh.1
        have h2' : ¬ SeqUtil.find (nodesPrepareRecvNone st.nodes) <
            st.nodes.length := hge
        exact Nat.lt_of_lt_of_le h1' (Nat.le_of_not_lt h2'))
    rw [nodesPrepareRecvNone_at _ i hi, hs] at hf
    simpa using hf
  have hmono : SeqUtil.find (nodesPrepareRecvNone st.nodes) ≤
      SeqUtil.find (nodesPrepareRecvNone st'.nodes) :=
    find_mono _ _ (by rw [hlc, hlc'])
      (fun i hi h => prepare_recvNone_next pcall crypto codec
        ctx0 st tr qy i (by omega) hrk h)
  by_cases heq : SeqUtil.find (nodesPrepareRecvNone st'.nodes) =
      SeqUtil.find (nodesPrepareRecvNone st.nodes)
  swap
  · left
    have : SeqUtil.find (nodesPrepareRecvNone st.nodes) <
        SeqUtil.find (nodesPrepareRecvNone st'.nodes) :=
          lt_of_le_of_ne hmono (Ne.symm heq)
    split_ifs <;> omega
  right
  refine ⟨?_, by rw [heq], by rw [heq]⟩
  intro hC
  set pcid0 := SeqUtil.find (nodesPrepareRecvNone st.nodes) with hpcid0
  change AbstractRelayedVote.FairHelper
    (pcall0.second.pp (codecP codec)) crypto (codecP codec) ⟨pcid0⟩
    (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st))
    (AbstractProtocol3.transition1 (AbstractProtocol2Sum.codec2 codec)
      ctx0.second (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)) at hC
  have hct : (nodesPrepareRecvNone st.nodes)[pcid0]! = true :=
      find_at _ (by omega)
  rw [nodesPrepareRecvNone_at _ _ hc0] at hct
  simp only [Bool.and_eq_true] at hct
  obtain ⟨hcs0, hcn0⟩ := hct
  have hd : pcid0 < st.nodes.length ∧ st.nodes[pcid0]!.isSome := ⟨hc0, hcs0⟩
  have hpr0 : st.nodes[pcid0]!.get!.second.pp.recv.isNone := hcn0
  have hpcdl : st.extra.second.pp.deadline.isSome := by
    rcases hdcase with h3' | ⟨-, -, p, hp, -⟩ | ⟨-, -, -, -, p, hp, -⟩ |
        ⟨-, -, -, -, -, hn6, -⟩
    · exfalso; apply h5
      have := hok.2.2.2.2.2.2 (by rw [h3']; rfl)
      exact this.2.2.resolve_right hnr
    · exfalso; apply h5'
      have := hok.2.2.2.2.2.1 (by rw [hp]; rfl)
      exact this.2.2.resolve_right hnr
    · rw [hp]; rfl
    · exact absurd h6 hn6
  have hm3 : match (AbstractProtocol3.transition1
      (AbstractProtocol2Sum.codec2 codec) ctx0.second
      (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base with
      | .local_ dest ctx _ => dest = pcid0 → ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · have hrb : (AbstractProtocol3.transition1
          (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractProtocol2Sum.state2 st)
          (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base =
          .global g := restrict2_global crypto codec ctx0 st tr qy g hb
      rw [hrb]; trivial
    · obtain ⟨ctx, hrb, hctx⟩ :=
          restrict2_local crypto codec ctx0 st tr qy d c l hb
      replace hrb : (AbstractProtocol3.transition1
          (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractProtocol2Sum.state2 st)
          (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base = _ :=
        hrb
      obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d ctx l
      obtain ⟨l', hl', -⟩ :=
          lockstep1_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
      rw [hrb, hl1, hl']
      intro hdd
      subst hdd
      obtain ⟨q, hq, -⟩ :=
          queryOk_dest pcall0 crypto cparams codec st tr qy _ c l h3 hb hd
      rw [hctx q hq hd]
      have := hnret; rw [hb] at this; exact this hd
  have hC' := AbstractRelayedVote.fairHelper_old hC
      ⟨show pcid0 < (AbstractProtocol3.nodes1
          (AbstractProtocol2Sum.nodes2 st.nodes)).length by
        rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
        exact hd.1,
    show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))[pcid0]!.isSome by
      rw [getElem!_nodes1, getElem!_sumNodes2]; simpa using hd.2,
    show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))[pcid0]!.get!.recv.isNone by
      rw [nodes2_get]; exact hpr0,
    show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))[pcid0]!.get!.retired =
        false by
      rw [nodes2_get]
      cases hr : st.nodes[pcid0]!.get!.second.pp.retired
      · rfl
      · exact absurd ⟨pcid0, hd.1, hd.2, Or.inr (Or.inl hr)⟩ hnr,
    show (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))).isSome by
      rw [computeSend_nodes2]; exact h6.1,
    show AbstractRelayedVote.Ready st.extra.second.pp.params
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))
        (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes1
          (AbstractProtocol2Sum.nodes2 st.nodes))) by
      rw [computeSend_nodes2]; exact h6.2,
    hpcdl, hpst.2.1,
    (leaderHonest_of_send crypto codec st h1 ⟨hsnd, hsnd2⟩).1, hm3⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb : (AbstractProtocol3.transition1
        (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base =
        .global g := restrict2_global crypto codec ctx0 st tr qy g hb
    rw [hrb] at hC'
    exact hC'.elim
  obtain ⟨ctx, hrb, hctx⟩ := restrict2_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol3.transition1
      (AbstractProtocol2Sum.codec2 codec) ctx0.second
      (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st rtr)).base = _ := hrb
  obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l', hl', -⟩ :=
      lockstep1_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  have hl2 : AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
      .local_ d ctx.second.pp l' := by rw [hl1]; exact hl'
  rw [hrb, hl2] at hC'
  cases l' with
  | interrupt => exact False.elim hC'.1
  | timeout t => exact False.elim hC'.1
  | message cr src m ps =>
  obtain ⟨-, hdd, hcase⟩ := hC'
  replace hdd : d = pcid0 := hdd
  rw [← hdd] at hd
  obtain ⟨q, hq, -, hq3, -, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  have hb3 : (transition2 crypto codec tr ctx0 (some q)).base =
      .local_ d (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.pp
          (.message cr src m ps) := by
    rw [transition2_local crypto codec tr ctx0 q d c l hb]
    exact hl2
  have hk := (not_broken_children crypto codec st tr ctx0 q d c l h1 hlatch hb
    hd).1
  have hnrt : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun hr => by
    have hr' := (transition2_retiring crypto codec tr ctx0 q d c l st hb).1 hr
    unfold RetiringStep at hr'; rw [hb] at hr'
    have := hnret; rw [hb] at this; exact this hd hr'.1
  have hR : st'.nodes[d]!.get!.second.pp =
      AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto (codecP codec)
        (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp := by
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]!.get!.second.pp = _
    rw [hq, (next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
      nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd,
      getElem!_set_same _ _ _ hd.1]
    rfl
  have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
    refine ⟨by rw [hlen']; exact hd.1, ?_⟩
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]!.isSome = true
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_isSome]
    exact hd.2
  have hrs : st'.nodes[d]!.get!.second.pp.recv.isSome := by
    rw [hR]
    rcases hcase with ⟨-, hmv⟩ | hmc
    · unfold AbstractRelayedVote.MessageVoteReceiveOk at hmv
      rw [hrb, hl2] at hmv
      have hacc0 : AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
          (RelayedVoteAPI.checkViewProof (HotStuffRoundImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
              c).second.pp.unseal_)
          pcall.second.pp st.extra.second.pp.params st.extra.second.pp.priv
          (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes1
            (AbstractProtocol2Sum.nodes2 st.nodes)))
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
            st.nodes)).length
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
            st.nodes))[pcid0]!.get!
          d m (EnumeratedNetwork.signMessages crypto ps src) := hmv
      rw [computeSend_nodes2, ← AbstractProtocol3.nodes1_spec,
        ← AbstractProtocol2Sum.nodes2_spec, nodes2_get, ← hdd] at hacc0
      have hcert := hq3.2.2.2.2.2.2.2.2.2.1 d m
        (EnumeratedNetwork.signMessages crypto ps src) hacc0.2.1.2.2.2.1
        hacc0.2.2.2.2.1
      rw [vote_nextNodeLocal_recv_accept pcall.second.pp crypto (codecP codec)
        (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp hk hnrt d _ cr src m ps hok.2.1 hb3 hacc0
        hcert]
      rfl
    · unfold AbstractRelayedVote.MessageCertificateReceiveOk at hmc
      rw [hrb, hl2] at hmc
      have hacc0 : AbstractRelayedVote.AcceptRelayedCertificateHelper
          (codecP codec)
          (RelayedVoteAPI.checkViewProof (HotStuffRoundImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
              c).second.pp.unseal_)
          pcall.second.pp st.extra.second.pp.params st.extra.second.pp.priv
          (AbstractRelayedVote.computeSend (AbstractProtocol3.nodes1
            (AbstractProtocol2Sum.nodes2 st.nodes)))
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
            st.nodes)).length
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
            st.nodes))[pcid0]!.get!
          d m (EnumeratedNetwork.signMessages crypto ps src) := hmc
      rw [computeSend_nodes2, ← AbstractProtocol3.nodes1_spec,
        ← AbstractProtocol2Sum.nodes2_spec, nodes2_get, ← hdd] at hacc0
      have hs : AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.pp
          (transition2 crypto codec tr ctx0 (some q)) := by
        unfold AbstractRelayedVote.ContextStepOk AbstractRelayedVote.RetireOk
        rw [hb3]
        exact ⟨fun h => False.elim h.1, fun hr =>
          absurd ⟨d, hd.1, hd.2, Or.inr (Or.inl hr)⟩ hnr⟩
      rw [vote_nextNodeLocal_recv_relayed pcall.second.pp crypto
        (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp hk hnrt d _ cr src m ps hok.2.1 hs
        hq3.2.2.2.2.2.2.2.2.2.2.2.1 hb3 hacc0]
      rfl
  have hct' : (nodesPrepareRecvNone st'.nodes)[SeqUtil.find
      (nodesPrepareRecvNone st'.nodes)]! =
      true := find_at _ (by rw [hlc']; omega)
  rw [heq, ← hdd, nodesPrepareRecvNone_at _ _ hd'.1] at hct'
  simp only [Bool.and_eq_true] at hct'
  have hpn := hct'.2
  rw [Option.isNone_iff_eq_none] at hpn
  rw [hpn] at hrs; exact absurd hrs (by simp)

theorem restrict1_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol2Sum.transition1 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4))).base =
        AbstractProtocol2Sum.lockstep1 codec (.local_ d ctx l) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp only [AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition,
        hb, hd, and_self, ↓reduceIte]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]

theorem restrict1_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol2Sum.transition1 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3 P4))).base = .global g := by
  simp only [AbstractProtocol2Sum.transition1,
    AbstractProtocol2Sum.wrapTransition, ProofBuilder.restrictTransition, hb,
    AbstractProtocol2Sum.lockstep1]

theorem lockstep1_message_inv {M1 M2 C1 C2 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C1)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol2Sum.lockstep1 codec (.local_ d ctx l) = .local_ d'
        ctx' (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.first ∧ l = .message cr src m ps := by
  unfold AbstractProtocol2Sum.lockstep1 at h
  cases l with
  | message => dsimp only at h; split at h <;> simp_all
  | _ => simp_all

def RoundTaskHyps {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
    (Message := M1) (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)
  let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
  RoundStepHyps pcall0 crypto codec st tr qy

theorem reachable_task {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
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
    (h4 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      let st' := next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy
      Invar crypto codec st')
    (hth : RoundTaskHyps pcall0 crypto codec st tr qy) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition HotStuffRoundImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let fair := AbstractProtocol2Sum.Fair codec ctx0
      (spec1.Fair crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.Fair (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (spec2.Fair crypto (codecP codec) pcall0.second.pp)
        (spec3.Fair crypto (codecPC codec) pcall0.second.p)
        (spec4.Fair crypto (codecC codec) pcall0.second.c))

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  by_cases hF :
      AbstractHotStuffRound.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  obtain ⟨-, hrn, -, -, hrkS⟩ := hth
  obtain ⟨-, -, -, -, hsnd, hsnd2, hdl, hps, hctx, -, hvl⟩ :=
      not_fair_cond _ _ _ _ _ _ hF
  have hok : InterpretContextOk st := of_decide_eq_true hctx
  have hrv := recvVproof_of_ok st hok
  have hlenA : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have hnr : ¬ SomeRetired st.nodes := by
    intro hsr
    have hdl' : (interpretDeadline st.delay st.extra st.nodes).isSome := hdl
    unfold interpretDeadline at hdl'
    simp only [hsr, ↓reduceIte] at hdl'
    split_ifs at hdl' <;> simp at hdl'
  have hvl' : ∀ d c l, tr.base = .local_ d c l →
      d < st.nodes.length ∧ st.nodes[d]!.isSome →
      AbstractHotStuffRound.StopOk (interpretNodeHelper st.nodes[d]!.get!) c ∧
        AbstractHotStuffRound.MayVoteSend ast.extra
          (interpretNodeHelper st.nodes[d]!.get!) c ∧
        ¬ c.retire () := fun d c l hb hd => by
    have hv := hvl d c l hb ⟨by rw [hlenA]; exact hd.1, by
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.isSome
      rw [interpretNodes_isSome]; exact hd.2⟩
    rw [← interpretNodes_get codec st d hd.2]
    exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩
  have hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
                               ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · trivial
    · intro hd
      exact (hvl' d c l hb hd).2.2
  have hnrs : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr := by
    intro d c l hb hd hr
    unfold RetiringStep at hr; rw [hb] at hr
    have := hnret; rw [hb] at this; exact this hd hr.1
  have hrk := hrkS h1 hok hlatch hqs hnrs h3 (fun d c l hb hd => by
    have h8' := hvl d c l hb ⟨by rw [hlenA]; exact hd.1, by
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.isSome
      rw [interpretNodes_isSome]; exact hd.2⟩
    exact ⟨h8'.1, h8'.2.1⟩)
  have hnr' : ¬ SomeRetired st'.nodes := by
    rintro ⟨i, hi1, hi2, hi3⟩
    have hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy :=
      (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
    rw [hN] at hi1 hi2 hi3
    rw [nextNodes_length] at hi1
    rw [nextNodes_isSome] at hi2
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
        i with he | ⟨c, l, hb, -, -, -⟩
    · rw [he] at hi3; exact hnr ⟨i, hi1, hi2, hi3⟩
    · have :=
        ((nextNodes_node_facts pcall crypto codec ctx0 st tr qy h1 hlatch hqs i
        ⟨hi1, hi2⟩).2.2.2.2 (hnrs i c l hb ⟨hi1, hi2⟩)).1 hi3
      exact hnr ⟨i, hi1, hi2, this⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
  obtain ⟨-, hlead, hdcase⟩ := interpretDeadline_some_cases _ _ _ w hw
  have hlead' : HotStuffRoundRestriction.leader st < st.nodes.length ∧
      st.nodes[HotStuffRoundRestriction.leader st]!.isSome := hlead
  have hlA : LeaderOkA st :=
    ⟨hlead'.1, hlead'.2, fun hr => hnr ⟨_, hlead'.1, hlead'.2, hr⟩⟩
  have hpst : InterpretProtocolStableLive st :=
    ((of_decide_eq_true hps : InterpretProtocolStable st).resolve_left
      hnr).resolve_left (not_not.2 hlA)
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (next pcall crypto codec ctx0 st tr qy).nodes.length = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_length]
  have hPS' : InterpretProtocolStableNodes st'.extra.second.p.ctxok
      st'.nodes := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · exact protocolStable_nodes_next pcall0 crypto cparams codec st tr qy h1 h3
        (by intro _; rw [hb]; trivial) (by
          intro hE0; split
          · rename_i heq; rw [hb] at heq; cases heq
          · trivial)
          (by
            dsimp only
            split
            · rename_i heq; rw [hb] at heq; cases heq
            · trivial)
          hpst.2.2.2.2.1 hok hlatch hnr
          (by unfold RetiringStep; rw [hb]; exact fun h => h)
    · by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
      · have hcspF : ∀ q0, qy = some q0 →
            AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
              (transition3 crypto codec tr ctx0 (some q0)) ∧
            AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
              (transition4 crypto codec tr ctx0 (some q0)) := by
          intro q0 hq
          have h3' := h3
          rw [hq] at h3'
          have h8' := hvl d c l hb ⟨by rw [hlenA]; exact hd.1, by
            show (ProofBuilder.semiInterpretNodes interpretNode codec
              st)[d]!.isSome
            rw [interpretNodes_isSome]; exact hd.2⟩
          obtain ⟨-, hvp, hvpc⟩ := concrete_validContext pcall0 crypto
            cparams codec st tr q0
            (EnumeratedNetwork.transitionEvent crypto tr.base)
            (by rw [hb]; trivial) (by rw [hb]; exact ⟨h8'.1, h8'.2.1⟩) h1
          simp only [hb] at hvp hvpc
          have hcs := vote_contextStepOk_local pcall0 crypto cparams codec
            st tr q0 d c l h1.2.2.2.2.1 hlatch h3' hb
          exact ⟨hcs.2.1 hvp, hcs.2.2 hok.2.2.1 hvpc⟩
        exact protocolStable_nodes_next pcall0 crypto cparams
          codec st tr qy h1 h3
          (by intro _; rw [hb]; exact (hvl' d c l hb hd).1)
          (by
            intro hE0; clear hE0; split
            ·
              rename_i q0 heq1 _ heq2
              rw [hb] at heq2
              obtain ⟨rfl, rfl,
                  rfl⟩ := EnumeratedNetwork.Transition.local_.inj heq2
              intro hpv hpcc hccr s hs
              obtain ⟨q', hq', hqv1, -⟩ := queryOk_dest pcall0 crypto cparams
                codec st tr _ _ _ _ heq1 hb hd
              have hq0 : q' = q0 := (Option.some.inj hq').symm
              subst hq0
              have hns := hqv1.1 c.unseal_
              have hsome : (q'.first.nowSendableMessage c.unseal_ ()).isSome :=
                by rw [hs]; rfl
              obtain ⟨node, -, hacc⟩ := hns.1.1 hsome
              have heqs := hns.2 hsome
              rw [hs, Option.get!_some] at heqs
              obtain ⟨msg, sigs, hev⟩ : ∃ msg sigs,
                  EnumeratedNetwork.transitionEvent crypto tr.base =
                    .message msg sigs := by
                cases he : EnumeratedNetwork.transitionEvent crypto tr.base with
                | message msg sigs => exact ⟨_, _, rfl⟩
                | _ => rw [he] at hacc; exact False.elim hacc
              rw [hev] at hacc heqs
              have hl1 : (AbstractProtocol2Sum.state1 st).nodes.length =
                  st.nodes.length :=
                    (AbstractProtocol2Sum.nodes1_spec st.nodes).symm
              have hL1 : _root_.AbstractPreprepare.leader
                  (AbstractProtocol2Sum.state1 st) =
                  HotStuffRoundRestriction.leader st := by
                unfold _root_.AbstractPreprepare.leader
                  HotStuffRoundRestriction.leader
                rw [hl1]; rfl
              have hlk : decide (∃ n, HonestNode
                  (AbstractProtocol2Sum.state1 st).nodes
                  (_root_.AbstractPreprepare.leader
                    (AbstractProtocol2Sum.state1 st)) n ∧
                  n.retired = false) = true := by
                apply decide_eq_true
                rw [hL1]
                refine ⟨_, honestNode_iff_get!.2
                  ⟨by rw [hl1]; exact hlead'.1, ?_, rfl⟩, ?_⟩
                · show (AbstractProtocol2Sum.nodes1 st.nodes)[
                    HotStuffRoundRestriction.leader st]!.isSome = true
                  rw [getElem!_sumNodes1]; simpa using hlead'.2
                · show (AbstractProtocol2Sum.nodes1 st.nodes)[
                    HotStuffRoundRestriction.leader st]!.get!.retired = false
                  rw [nodes1_get]
                  cases hr : st.nodes[
                      HotStuffRoundRestriction.leader st]!.get!.first.retired
                  · rfl
                  · exact absurd ⟨_, hlead'.1, hlead'.2, Or.inl hr⟩ hnr
              rw [hlk] at hacc
              obtain ⟨-, hsend⟩ := hacc.2.2.2.2.2 rfl
              rw [heqs]
              show c.mayVote ((pcall0.first (codecPP codec)).decode msg).get! =
                true
              rw [hsend]
              have hmvs := (hvl' _ c l hb hd).2.1 ⟨hsnd, hsnd2, hpv, by
                unfold interpretNodeHelper; dsimp only
                rw [if_neg (by simpa using hpcc)]; rfl, by
                unfold interpretNodeHelper; exact hccr⟩
              have hpps' : st.extra.first.send.isSome :=
                (interpretSend_proof st).1 ⟨hsnd, hsnd2⟩
              have hIS : interpretSend st = some (st.extra.first.send.get!.1,
                  some st.extra.first.send.get!.2) := by
                unfold interpretSend; simp [hpps']
              rw [show ast.extra.send = interpretSend st from rfl, hIS] at hmvs
              simp only [Option.get!_some] at hmvs
              exact hmvs
            · trivial)
          (by
            dsimp only
            split
            · first | exact hcspF _ rfl | exact hcspF _ (by assumption)
            · trivial)
          hpst.2.2.2.2.1 hok hlatch
          hnr (hnrs d c l hb hd)
      · have : st'.nodes = st.nodes := by
          show (next pcall crypto codec ctx0 st tr qy).nodes = _
          rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
            nextNodes_noop pcall crypto codec ctx0 st tr qy
              (by rw [hb]; exact hd)]
        have hx : st'.extra = st.extra := by
          show (next pcall crypto codec ctx0 st tr qy).extra = _
          rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).2.1,
            nextExtra_noop pcall crypto codec ctx0 st tr qy _
              (by rw [hb]; exact fun h => hd h.1)]
        rw [this, hx]; exact hpst.2.2.2.2.1
  by_cases hcU : ReadyCommit st.extra.second.c.params st.nodes
  · exact reachable_task_readyCommit pcall0 crypto cparams codec atask st tr
      qy id h1 hlatch hnr hnret hnr' h2 h3 ⟨h4, hPS'⟩ hrn hrk hcU
  by_cases hpcU : ReadyPrecommit st.extra.second.p.params st.nodes
  · exact reachable_task_readyPrecommit pcall0 crypto cparams codec atask
      st tr qy id h1 hlatch hnr hnret hnr' h2 h3 ⟨h4, hPS'⟩ hrn hrv hrk hcU
      hpcU
  by_cases hpU : ReadyPrepare st.extra.second.pp.params st.nodes
  · exact reachable_task_readyPrepare pcall0 crypto cparams codec atask st
      tr qy id h1 hlatch hnr hnret hnr' h2 h3 ⟨h4, hPS'⟩ hrn hrv hrk hcU hpcU
      hpU
  have hpps : st.extra.first.send.isSome :=
      (interpretSend_proof st).1 ⟨hsnd, hsnd2⟩
  have hppdl : st.extra.first.deadline.isSome := by
    rcases hdcase with h3' | ⟨-, -, p, hp, -⟩ | ⟨-, -, -, -, p, hp, -⟩ |
        ⟨-, -, -, -, -, -, pp, hpp, -⟩
    · exfalso; apply hcU
      exact ((hok.2.2.2.2.2.2 (by rw [h3']; rfl)).2.2).resolve_right hnr
    · exfalso; apply hpcU
      exact ((hok.2.2.2.2.2.1 (by rw [hp]; rfl)).2.2).resolve_right hnr
    · exfalso; apply hpU
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hppd, -, -⟩ := h1
      exact ((hppd (by rw [hp]; rfl)).2.2).resolve_right hnr
    · rw [hpp]; rfl
  by_cases hc' : ReadyCommit st'.extra.second.c.params st'.nodes
  · rw [measure_else codec atask st hcU hpcU hpU,
      measure_commit codec atask st' hc']
    dsimp only
    right; left; omega
  by_cases hpc' : ReadyPrecommit st'.extra.second.p.params st'.nodes
  · rw [measure_else codec atask st hcU hpcU hpU, measure_precommit codec
        atask st' hc' hpc']
    dsimp only
    right; left
    rw [hlen']
    split_ifs <;> omega
  by_cases hp' : ReadyPrepare st'.extra.second.pp.params st'.nodes
  · rw [measure_else codec atask st hcU hpcU hpU, measure_prepare codec
        atask st' hc' hpc' hp']
    dsimp only
    right; left
    rw [hlen']
    split_ifs <;> omega
  rw [measure_else codec atask st hcU hpcU hpU,
    measure_else codec atask st' hc' hpc' hp']
  dsimp only
  right
  rw [hlen']
  have hlp : (nodesPreprepareRecvNone st.nodes).length = st.nodes.length :=
    (nodesPreprepareRecvNone_spec _).symm
  have hlp' : (nodesPreprepareRecvNone st'.nodes).length = st.nodes.length := by
    rw [← nodesPreprepareRecvNone_spec, hlen']
  have hp0 : SeqUtil.find (nodesPreprepareRecvNone st.nodes) <
      st.nodes.length := by
    by_contra hge
    apply hpU
    refine readyPrepare_of_all crypto codec st h1 hok hpst hnr hlA hrv
      (fun i hh => ?_)
    have hi := hh.1
    have hs := hh.2
    have hf := find_before (nodesPreprepareRecvNone st.nodes) i
      (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt hge))
    rw [nodesPreprepareRecvNone_at _ i hi, hs] at hf
    simpa using hf
  have hmono : SeqUtil.find (nodesPreprepareRecvNone st.nodes) ≤
      SeqUtil.find (nodesPreprepareRecvNone st'.nodes) :=
    find_mono _ _ (by rw [hlp, hlp'])
      (fun i hi h => preprepare_recvNone_next pcall crypto codec ctx0 st tr qy
        i (by omega) hrk h)
  by_cases heq : SeqUtil.find (nodesPreprepareRecvNone st'.nodes) =
      SeqUtil.find (nodesPreprepareRecvNone st.nodes)
  swap
  · left
    have : SeqUtil.find (nodesPreprepareRecvNone st.nodes) <
        SeqUtil.find (nodesPreprepareRecvNone st'.nodes) :=
          lt_of_le_of_ne hmono (Ne.symm heq)
    split_ifs <;> omega
  right
  refine ⟨?_, by rw [heq], by rw [heq]⟩
  intro hC
  set pid0 := SeqUtil.find (nodesPreprepareRecvNone st.nodes) with hpid0
  change _root_.AbstractPreprepare.FairHelper crypto (codecPP codec)
    (pcall0.first (codecPP codec)) ⟨pid0⟩ (AbstractProtocol2Sum.state1 st)
    (AbstractProtocol2Sum.transition1 codec ctx0 st rtr) at hC
  have hpt : (nodesPreprepareRecvNone st.nodes)[pid0]! = true :=
      find_at _ (by omega)
  rw [nodesPreprepareRecvNone_at _ _ hp0] at hpt
  simp only [Bool.and_eq_true] at hpt
  obtain ⟨hps0, hppr0⟩ := hpt
  have hd : pid0 < st.nodes.length ∧ st.nodes[pid0]!.isSome := ⟨hp0, hps0⟩
  have hl1 : (AbstractProtocol2Sum.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol2Sum.nodes1_spec st.nodes).symm
  have hL1 : _root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st) =
      HotStuffRoundRestriction.leader st := by
    unfold _root_.AbstractPreprepare.leader HotStuffRoundRestriction.leader
    rw [hl1]; rfl
  have a1 : pid0 < (AbstractProtocol2Sum.state1 st).nodes.length := by
    rw [hl1]; exact hd.1
  have a2 : (AbstractProtocol2Sum.state1 st).nodes[pid0]!.isSome := by
    show (AbstractProtocol2Sum.nodes1 st.nodes)[pid0]!.isSome
    rw [getElem!_sumNodes1]; simpa using hd.2
  have a3 : (AbstractProtocol2Sum.state1 st).nodes[pid0]!.get!.recv.isNone := by
    show (AbstractProtocol2Sum.nodes1 st.nodes)[pid0]!.get!.recv.isNone
    rw [nodes1_get]; exact hppr0
  have a4 : _root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st) <
      (AbstractProtocol2Sum.state1 st).nodes.length := by
    rw [hL1, hl1]; exact hlead'.1
  have a5 : (AbstractProtocol2Sum.state1 st).nodes[
      _root_.AbstractPreprepare.leader
        (AbstractProtocol2Sum.state1 st)]!.isSome := by
    rw [hL1]
    show (AbstractProtocol2Sum.nodes1 st.nodes)[
      HotStuffRoundRestriction.leader st]!.isSome
    rw [getElem!_sumNodes1]; simpa using hlead'.2
  have a6 : (AbstractProtocol2Sum.state1 st).nodes[
      _root_.AbstractPreprepare.leader
        (AbstractProtocol2Sum.state1 st)]!.get!.retired = false := by
    rw [hL1]
    show (AbstractProtocol2Sum.nodes1 st.nodes)[
      HotStuffRoundRestriction.leader st]!.get!.retired = false
    rw [nodes1_get]
    cases hr : st.nodes[HotStuffRoundRestriction.leader st]!.get!.first.retired
    · rfl
    · exact absurd ⟨HotStuffRoundRestriction.leader st, hlead'.1,
          hlead'.2, Or.inl hr⟩ hnr
  have a3' :
      (AbstractProtocol2Sum.state1 st).nodes[pid0]!.get!.retired = false := by
    show (AbstractProtocol2Sum.nodes1 st.nodes)[pid0]!.get!.retired = false
    rw [nodes1_get]
    cases hr : st.nodes[pid0]!.get!.first.retired
    · rfl
    · exact absurd ⟨pid0, hd.1, hd.2, Or.inl hr⟩ hnr
  have hnd1 : ∃ node, HonestNode (AbstractProtocol2Sum.state1 st).nodes pid0
      node ∧ node.recv.isNone = true ∧ node.retired = false :=
    ⟨_, honestNode_iff_get!.2 ⟨a1, a2, rfl⟩, a3, a3'⟩
  have hlk1 : _root_.AbstractPreprepare.LeaderOk
      (AbstractProtocol2Sum.state1 st) :=
    ⟨_, honestNode_iff_get!.2 ⟨a4, a5, rfl⟩, a6⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb :
        (AbstractProtocol2Sum.transition1 codec ctx0 st rtr).base = .global g :=
      restrict1_global crypto codec ctx0 st tr qy g hb
    have hC' := hC ⟨hnd1, hlk1, hpps, hppdl, by rw [hrb]; trivial⟩
    rw [hrb] at hC'
    exact hC'
  obtain ⟨ctx, hrb, hctx⟩ := restrict1_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol2Sum.transition1 codec ctx0 st rtr).base = _ :=
      hrb
  obtain ⟨l', hl', -⟩ := sumLockstep1_local codec d ctx l
  have hC' := hC ⟨hnd1, hlk1, hpps, hppdl, by
    rw [hrb, hl']
    intro hdv
    replace hdv := honestNode_iff_guard.1 hdv
    have hd1 : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
      refine ⟨by rw [← hl1]; exact hdv.1, ?_⟩
      have h' : (AbstractProtocol2Sum.nodes1 st.nodes)[d]!.isSome := hdv.2
      rw [getElem!_sumNodes1] at h'; simpa using h'
    obtain ⟨q, hq, -, -, -, -⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd1
    rw [hctx q hq hd1]
    have hv := hvl d c l hb ⟨by rw [hlenA]; exact hd1.1, by
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.isSome
      rw [interpretNodes_isSome]; exact hd1.2⟩
    exact hv.2.2.2.2.1⟩
  rw [hrb, hl'] at hC'
  cases l' with
  | interrupt =>
     exact False.elim (hC'.2 _ (honestNode_iff_get!.2 ⟨a1, a2, rfl⟩))
  | timeout t =>
     exact False.elim (hC'.2 _ (honestNode_iff_get!.2 ⟨a1, a2, rfl⟩))
  | message cr src m ps =>
  obtain ⟨hdd, hacc⟩ := hC'
  replace hdd : d = pid0 := hdd
  obtain ⟨-, -, hll⟩ :=
      lockstep1_message_inv codec d ctx l d ctx.first cr src m ps hl'
  rw [← hdd] at hd
  obtain ⟨q, hq, -, -, -, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  have hacc0 : _root_.AbstractPreprepare.AcceptMessage (codecPP codec)
      c.unseal_ pcall.first st.extra.first true
      (AbstractProtocol2Sum.nodes1 st.nodes)[pid0]!.get! d
      (.message m (EnumeratedNetwork.signMessages crypto ps src)) :=
    hacc _ (honestNode_iff_get!.2 ⟨a1, a2, rfl⟩)
  rw [nodes1_get, ← hdd] at hacc0
  have hb1 : (transition1 crypto codec tr ctx0 (some q)).base =
      .local_ d (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).first
          (.message cr src m ps) := by
    rw [transition1_local crypto codec tr ctx0 q d c l hb]
    exact hl'
  have hlok : decide (LeaderOkC st) = true := decide_eq_true
      ⟨hlead'.1, hlead'.2,
        fun hr => hnr ⟨HotStuffRoundRestriction.leader st, hlead'.1,
        hlead'.2, Or.inl hr⟩⟩
  have hrec :=
    preprepare_nextNodeLocal_accept crypto (codecPP codec) pcall.first
    st.extra.first true (HotStuffRoundRestriction.leader st)
    st.time (transition1 crypto codec tr ctx0 (some q))
    st.nodes[d]!.get!.first d _ cr src m ps hb1 hacc0
    (fun hr => hnrs d c l hb hd
        ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 hr))
    (latchStep_children crypto codec st tr ctx0 q d c l hlatch hb hd).1
  have hR : st'.nodes[d]!.get!.first =
      _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
        pcall.first st.extra.first (decide (LeaderOkC st))
        (HotStuffRoundRestriction.leader st) st.time
        (transition1 crypto codec tr ctx0 (some q))
          st.nodes[d]!.get!.first := by
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]!.get!.first = _
    rw [hq, (next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
      nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd,
      getElem!_set_same _ _ _ hd.1]
    rfl
  have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
    refine ⟨by rw [hlen']; exact hd.1, ?_⟩
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]!.isSome = true
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_isSome]
    exact hd.2
  have hrs : st'.nodes[d]!.get!.first.recv.isSome := by rw [hR, hlok, hrec]; rfl
  have hpt' : (nodesPreprepareRecvNone st'.nodes)[SeqUtil.find
      (nodesPreprepareRecvNone st'.nodes)]! =
      true := find_at _ (by rw [hlp']; omega)
  rw [heq, ← hdd, nodesPreprepareRecvNone_at _ _ hd'.1] at hpt'
  simp only [Bool.and_eq_true] at hpt'
  obtain ⟨-, hn⟩ := hpt'
  rw [Option.isNone_iff_eq_none] at hn
  rw [hn] at hrs; exact absurd hrs (by simp)

end HotStuffRoundRestriction
