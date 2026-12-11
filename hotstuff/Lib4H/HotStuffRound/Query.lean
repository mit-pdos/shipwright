import Lib4H.HotStuffRound.Extra
import Lib4H.HotStuffRound.LeaderAuth

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem sn_valid1 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) (d : Nat) :
    (d < (AbstractProtocol3.nodes1 nodes).length ∧
      (AbstractProtocol3.nodes1 nodes)[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) := by
  rw [getElem!_nodes1, Option.isSome_map, ← AbstractProtocol3.nodes1_spec]

theorem sn_valid2 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) (d : Nat) :
    (d < (AbstractProtocol3.nodes2 nodes).length ∧
      (AbstractProtocol3.nodes2 nodes)[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) := by
  rw [getElem!_nodes2, Option.isSome_map, ← AbstractProtocol3.nodes2_spec]

theorem sn_valid3 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) (d : Nat) :
    (d < (AbstractProtocol3.nodes3 nodes).length ∧
      (AbstractProtocol3.nodes3 nodes)[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) := by
  rw [getElem!_nodes3, Option.isSome_map, ← AbstractProtocol3.nodes3_spec]

theorem sn_validSum1 {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) (d : Nat) :
    (d < (AbstractProtocol2Sum.nodes1 nodes).length ∧
      (AbstractProtocol2Sum.nodes1 nodes)[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) := by
  rw [AbstractProtocol2Sum.nodes1_getElem!, Option.isSome_map,
    AbstractProtocol2Sum.nodes1_length]

theorem sn_validSum2 {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) (d : Nat) :
    (d < (AbstractProtocol2Sum.nodes2 nodes).length ∧
      (AbstractProtocol2Sum.nodes2 nodes)[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) := by
  rw [AbstractProtocol2Sum.nodes2_getElem!, Option.isSome_map,
    AbstractProtocol2Sum.nodes2_length]

theorem sn_validP {N1 N2 N3 N4 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 (JoinProgram3.X3 N2 N3 N4))))
    (d : Nat) :
    (d < (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)).length ∧
      (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 nodes))[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) :=
  (sn_valid1 _ d).trans (sn_validSum2 nodes d)

theorem sn_validPC {N1 N2 N3 N4 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 (JoinProgram3.X3 N2 N3 N4))))
    (d : Nat) :
    (d < (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)).length ∧
      (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 nodes))[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) :=
  (sn_valid2 _ d).trans (sn_validSum2 nodes d)

theorem sn_validC {N1 N2 N3 N4 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 (JoinProgram3.X3 N2 N3 N4))))
    (d : Nat) :
    (d < (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)).length ∧
      (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 nodes))[d]!.isSome) ↔
      (d < nodes.length ∧ nodes[d]!.isSome) :=
  (sn_valid3 _ d).trans (sn_validSum2 nodes d)

theorem sn_wrap2_local {C S N Nonce : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N) (d : Nat) (c : C)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∨ c = ctx0) :
    AbstractProtocol2Sum.wrapTransition ctx0 st (.local_ d c l) =
      .local_ d c l := by
  unfold AbstractProtocol2Sum.wrapTransition
  dsimp only
  split_ifs with hd
  · rfl
  · rcases h with h | h
    · exact absurd h hd
    · rw [h]

theorem sn_wrap3_local {C S N Nonce : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N) (d : Nat) (c : C)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∨ c = ctx0) :
    AbstractProtocol3.wrapTransition ctx0 st (.local_ d c l) =
      .local_ d c l := by
  unfold AbstractProtocol3.wrapTransition
  dsimp only
  split_ifs with hd
  · rfl
  · rcases h with h | h
    · exact absurd h hd
    · rw [h]

theorem sn_transition1 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) →
      qy = none) : AbstractProtocol2Sum.transition1 codec ctx0 st
      (⟨ProofBuilder.restrictTransition HotStuffRoundImplementation.context
        crypto codec ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition
          Context Nonce (ExtraTransition P1 P2 P3 P4)) =
      transition1 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.wrapTransition,
        ProofBuilder.restrictTransition, transition1, hd]
      cases qy <;> rfl
    · have := hq d c l rfl hd
      subst this
      simp only [AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.wrapTransition,
        ProofBuilder.restrictTransition, transition1, hd]
      simp

theorem sn_transition2 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none) :
    AbstractProtocol3.transition1 (AbstractProtocol2Sum.codec2 codec)
      ctx0.second (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition HotStuffRoundImplementation.context
          crypto codec ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition
            Context Nonce (ExtraTransition P1 P2 P3 P4))) =
      transition2 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    have hv := sn_validSum2 st.nodes d
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · cases qy with
      | none =>
        simp only [AbstractProtocol3.transition1,
          AbstractProtocol2Sum.transition2, transition2,
          ProofBuilder.restrictTransition]
        rw [sn_wrap2_local _ _ _ _ _ (Or.inl hd)]
        obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx0 l
        rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inr rfl)]
      | some q =>
        simp only [AbstractProtocol3.transition1,
          AbstractProtocol2Sum.transition2, transition2,
          ProofBuilder.restrictTransition]
        rw [sn_wrap2_local _ _ _ _ _ (Or.inl hd)]
        obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d
          (HotStuffRoundImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) q c) l
        rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inl (hv.2 hd))]
    · have := hq d c l rfl hd
      subst this
      simp only [AbstractProtocol3.transition1,
        AbstractProtocol2Sum.transition2, transition2,
        ProofBuilder.restrictTransition]
      rw [sn_wrap2_local _ _ _ _ _ (Or.inr rfl)]
      obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx0 l
      rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inr rfl)]

theorem sn_transition3 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none) :
    AbstractProtocol3.transition2 (AbstractProtocol2Sum.codec2 codec)
      ctx0.second (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition HotStuffRoundImplementation.context
          crypto codec ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition
            Context Nonce (ExtraTransition P1 P2 P3 P4))) =
      transition3 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    have hv := sn_validSum2 st.nodes d
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · cases qy with
      | none =>
        simp only [AbstractProtocol3.transition2,
          AbstractProtocol2Sum.transition2, transition3,
          ProofBuilder.restrictTransition]
        rw [sn_wrap2_local _ _ _ _ _ (Or.inl hd)]
        obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx0 l
        rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inr rfl)]
      | some q =>
        simp only [AbstractProtocol3.transition2,
          AbstractProtocol2Sum.transition2, transition3,
          ProofBuilder.restrictTransition]
        rw [sn_wrap2_local _ _ _ _ _ (Or.inl hd)]
        obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d
          (HotStuffRoundImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) q c) l
        rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inl (hv.2 hd))]
    · have := hq d c l rfl hd
      subst this
      simp only [AbstractProtocol3.transition2,
        AbstractProtocol2Sum.transition2, transition3,
        ProofBuilder.restrictTransition]
      rw [sn_wrap2_local _ _ _ _ _ (Or.inr rfl)]
      obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx0 l
      rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inr rfl)]

theorem sn_transition4 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none) :
    AbstractProtocol3.transition3 (AbstractProtocol2Sum.codec2 codec)
      ctx0.second (AbstractProtocol2Sum.state2 st)
      (AbstractProtocol2Sum.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition HotStuffRoundImplementation.context
          crypto codec ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition
            Context Nonce (ExtraTransition P1 P2 P3 P4))) =
      transition4 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    have hv := sn_validSum2 st.nodes d
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · cases qy with
      | none =>
        simp only [AbstractProtocol3.transition3,
          AbstractProtocol2Sum.transition2, transition4,
          ProofBuilder.restrictTransition]
        rw [sn_wrap2_local _ _ _ _ _ (Or.inl hd)]
        obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx0 l
        rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inr rfl)]
      | some q =>
        simp only [AbstractProtocol3.transition3,
          AbstractProtocol2Sum.transition2, transition4,
          ProofBuilder.restrictTransition]
        rw [sn_wrap2_local _ _ _ _ _ (Or.inl hd)]
        obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d
          (HotStuffRoundImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) q c) l
        rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inl (hv.2 hd))]
    · have := hq d c l rfl hd
      subst this
      simp only [AbstractProtocol3.transition3,
        AbstractProtocol2Sum.transition2, transition4,
        ProofBuilder.restrictTransition]
      rw [sn_wrap2_local _ _ _ _ _ (Or.inr rfl)]
      obtain ⟨l', hl', -⟩ := sumLockstep2_local codec d ctx0 l
      rw [hl', sn_wrap3_local _ _ _ _ _ (Or.inr rfl)]

theorem sn_transition1_base {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition1 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition1, hb]
  obtain ⟨l', h, -⟩ := sumLockstep1_local codec d (match qy with
      | some q => HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ d c l)) q c
      | none => ctx0) l
  exact ⟨_, l', h⟩

theorem sn_transition2_base {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition2 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition2, hb]
  cases qy <;> dsimp only <;>
  · obtain ⟨l', h, -⟩ := sumLockstep2_local codec d _ l
    rw [h]
    obtain ⟨l'', h', -⟩ :=
        lockstep1_local (AbstractProtocol2Sum.codec2 codec) d _ l'
    exact ⟨_, l'', h'⟩

theorem sn_transition3_base {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition3 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition3, hb]
  cases qy <;> dsimp only <;>
  · obtain ⟨l', h, -⟩ := sumLockstep2_local codec d _ l
    rw [h]
    obtain ⟨l'', h', -⟩ :=
        lockstep2_local (AbstractProtocol2Sum.codec2 codec) d _ l'
    exact ⟨_, l'', h'⟩

theorem sn_transition4_base {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition4 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition4, hb]
  cases qy <;> dsimp only <;>
  · obtain ⟨l', h, -⟩ := sumLockstep2_local codec d _ l
    rw [h]
    obtain ⟨l'', h', -⟩ :=
        lockstep3_local (AbstractProtocol2Sum.codec2 codec) d _ l'
    exact ⟨_, l'', h'⟩

theorem sn_lockstep1_msg {M1 M2 C1 C2 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (t : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce)
        (d : Nat) (c : C1)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol2Sum.lockstep1 codec t = .local_ d c
        (.message cr src msg ps)) : ∃ m, codec.dec msg = some (.first m) := by
  unfold AbstractProtocol2Sum.lockstep1 at h
  rcases t with g | ⟨d', c', l⟩
  · simp at h
  · cases l with
    | message cr' src' msg' ps' =>
      dsimp only at h
      split at h
      · simp only [EnumeratedNetwork.Transition.local_.injEq,
            EnumeratedNetwork.LocalTransition.message.injEq] at h
        obtain ⟨-, -, -, -, rfl, -⟩ := h
        exact ⟨_, by assumption⟩
      · simp at h
    | _ => simp at h

theorem sn_pref_node_local_codec {M1 M2 Private Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (lok : Bool) (leader : NodeID) (time : Time)
    (tr1 : _root_.AbstractPreprepare.Transition Private Nonce)
    (n : _root_.AbstractPreprepare.Node)
    (h : ∀ d c cr src msg ps, tr1.base = .local_ d c (.message cr src msg ps) →
      ∃ m, codec.dec msg = some (.first m)) :
    _root_.AbstractPreprepare.nextNodeLocal crypto
        (AbstractProtocol2Sum.codec1 codec) priv ex lok leader time tr1 n =
      _root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex lok leader
        time tr1 n := by
  have hiff : _root_.AbstractPreprepare.MessageTransitionOk crypto
      (AbstractProtocol2Sum.codec1 codec) priv
      ex lok n tr1 ↔ _root_.AbstractPreprepare.MessageTransitionOk crypto codec
        priv ex lok n tr1 := by
    obtain ⟨base, abs⟩ := tr1
    rcases base with g | ⟨d, c, l⟩
    · exact Iff.rfl
    · cases l with
      | message cr src msg ps =>
        obtain ⟨m, hm⟩ := h d c cr src msg ps rfl
        simp only [_root_.AbstractPreprepare.MessageTransitionOk,
          _root_.AbstractPreprepare.AcceptMessage,
              EnumeratedNetwork.transitionEvent]
        have : ((AbstractProtocol2Sum.codec1 codec).dec msg).isSome = true := by
          show (AbstractProtocol2Sum.decode1 codec.dec msg).isSome = true
          simp [AbstractProtocol2Sum.decode1, SumCodec2.decode1, hm]
        simp only [this, hm, Option.isSome_some]
      | _ => exact Iff.rfl
  unfold _root_.AbstractPreprepare.nextNodeLocal
    _root_.AbstractPreprepare.nextNodeRule
  simp only [hiff]

theorem leader_state1 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    _root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st) =
      leader st := by
  unfold _root_.AbstractPreprepare.leader leader
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1_length]

theorem leaderhonest_state1 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    decide (∃ n, HonestNode (AbstractProtocol2Sum.state1 st).nodes
        (_root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st)) n) =
    decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
  rw [decide_eq_decide, honestNode_iff_guard, leader_state1]
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1_length,
    AbstractProtocol2Sum.nodes1_getElem!, Option.isSome_map]

theorem leaderOk_state1 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    decide (_root_.AbstractPreprepare.LeaderOk
        (AbstractProtocol2Sum.state1 st)) = decide (LeaderOkC st) := by
  rw [← leaderok_state1]
  rfl

theorem sn_node_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (id : NodeID) (n : Node) :
    AbstractProtocol2Sum.node (Nonce := Nonce) codec ctx0
        (_root_.AbstractPreprepare.nextNode (pcall0.first (codecPP codec))
          crypto (codecPP codec))
        (AbstractProtocol3.node (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractRelayedVote.nextNode (pcall0.second.pp (codecP codec))
            crypto (codecP codec))
          (AbstractRelayedVote.nextNode (pcall0.second.p (codecPC codec))
            crypto (codecPC codec))
          (AbstractRelayedVote.nextNode (pcall0.second.c (codecC codec))
            crypto (codecC codec))) st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3 P4)) id n =
      if d = id then
        ⟨_root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
          (pcall0.first (codecPP codec))
          st.extra.first (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 qy) n.first,
         ⟨AbstractRelayedVote.nextNodeLocal (pcall0.second.pp (codecP codec))
            crypto (codecP codec) (computePrepareSend st.nodes)
            st.extra.second.pp st.nodes.length st.time
            (transition2 crypto codec tr ctx0 qy) n.second.pp,
          AbstractRelayedVote.nextNodeLocal (pcall0.second.p (codecPC codec))
            crypto (codecPC codec) (computePrecommitSend st.nodes)
            st.extra.second.p st.nodes.length st.time
            (transition3 crypto codec tr ctx0 qy) n.second.p,
          AbstractRelayedVote.nextNodeLocal (pcall0.second.c (codecC codec))
            crypto (codecC codec) (computeCommitSend st.nodes)
            st.extra.second.c st.nodes.length st.time
            (transition4 crypto codec tr ctx0 qy) n.second.c⟩⟩
      else n := by
  simp only [AbstractProtocol2Sum.node, AbstractProtocol3.node,
    _root_.AbstractPreprepare.nextNode, AbstractRelayedVote.nextNode]
  rw [sn_transition1 crypto codec ctx0 st tr qy hq, sn_transition2 crypto codec
    ctx0 st tr qy hq, sn_transition3 crypto codec ctx0 st tr qy hq,
    sn_transition4 crypto codec ctx0 st tr qy hq]
  obtain ⟨c1, l1, h1⟩ := sn_transition1_base crypto codec ctx0 tr qy d c l hb
  obtain ⟨c2, l2, h2⟩ := sn_transition2_base crypto codec ctx0 tr qy d c l hb
  obtain ⟨c3, l3, h3⟩ := sn_transition3_base crypto codec ctx0 tr qy d c l hb
  obtain ⟨c4, l4, h4⟩ := sn_transition4_base crypto codec ctx0 tr qy d c l hb
  simp only [_root_.AbstractPreprepare.nextNodeHelper,
    AbstractRelayedVote.nextNodeHelper, h1, h2, h3, h4]
  by_cases hid : d = id
  · simp only [hid, ↓reduceIte]
    rw [leaderOk_state1, leader_state1]
    simp only [AbstractProtocol3.state1, AbstractProtocol3.state2,
      AbstractProtocol3.state3, AbstractProtocol2Sum.state2,
      AbstractProtocol2Sum.state1, computeSend_nodes2, computeSend_nodes3,
      computeSend_nodes4, ← AbstractProtocol3.nodes1_spec,
      ← AbstractProtocol3.nodes2_spec, ← AbstractProtocol3.nodes3_spec,
      AbstractProtocol2Sum.nodes2_length]
  · simp only [hid, ↓reduceIte]

theorem sn_node_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g)
    (id : NodeID) (n : Node) :
    AbstractProtocol2Sum.node (Nonce := Nonce) codec ctx0
        (_root_.AbstractPreprepare.nextNode (pcall0.first (codecPP codec))
          crypto (codecPP codec))
        (AbstractProtocol3.node (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractRelayedVote.nextNode (pcall0.second.pp (codecP codec))
            crypto (codecP codec))
          (AbstractRelayedVote.nextNode (pcall0.second.p (codecPC codec))
            crypto (codecPC codec))
          (AbstractRelayedVote.nextNode (pcall0.second.c (codecC codec))
            crypto (codecC codec))) st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3 P4)) id n = n := by
  rw [hb]
  rfl

theorem sn_nextNodes_gen {Ex T N C Nonce : Type}
    (f : ProofBuilder.AbstractState Ex N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState Ex N)
    (tr : AbstractNetwork.Transition C Nonce T)
    (i : Nat) : (ProofBuilder.nextNodes f st tr)[i]? =
      (st.nodes[i]?).map (fun o => o.map (f st tr i)) := by
  unfold ProofBuilder.nextNodes Dafny.Seq.gen
  rw [List.getElem?_ofFn]
  by_cases h : i < st.nodes.length
  · simp only [h, List.getElem?_eq_getElem h, Option.map_some]
    show some _ = some _
    congr 1
  · simp [h]

theorem sn_nextNodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none) :
    ProofBuilder.nextNodes (AbstractProtocol2Sum.node (Nonce := Nonce) codec
          ctx0
          (_root_.AbstractPreprepare.nextNode (pcall0.first (codecPP codec))
            crypto (codecPP codec))
          (AbstractProtocol3.node (AbstractProtocol2Sum.codec2 codec)
            ctx0.second
            (AbstractRelayedVote.nextNode (pcall0.second.pp (codecP codec))
              crypto (codecP codec))
            (AbstractRelayedVote.nextNode (pcall0.second.p (codecPC codec))
              crypto (codecPC codec))
            (AbstractRelayedVote.nextNode (pcall0.second.c (codecC codec))
              crypto (codecC codec))))
        st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3 P4)) =
      nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy := by
  apply List.ext_getElem?
  intro i
  rw [sn_nextNodes_gen]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [nextNodes_noop _ _ _ _ _ _ _ (by rw [hb]; exact id)]
    rcases h : st.nodes[i]? with _ | (_ | n)
    · rfl
    · rfl
    · simp only [Option.map]
      have e := sn_node_global pcall0 crypto codec ctx0 st tr qy g hb i n
      rw [hb] at e; rw [e]
  · by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · rw [nextNodes_local _ _ _ _ _ _ _ d c l hb hd]
      by_cases hi : i = d
      · subst hi
        obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hd.2
        have h0 : st.nodes[i]? = some (some n0) := by
          rw [List.getElem?_eq_getElem hd.1]
          rw [getElem!_pos st.nodes i hd.1] at hn0
          rw [hn0]
        rw [h0, List.getElem?_set_self hd.1, hn0]
        simp only [Option.map, Option.get!_some]
        have e :=
            sn_node_local pcall0 crypto codec ctx0 st tr qy hq i c l hb i n0
        rw [hb] at e; rw [e]
        simp only [↓reduceIte]
        rfl
      · rw [List.getElem?_set_ne (Ne.symm hi)]
        rcases h : st.nodes[i]? with _ | (_ | n)
        · rfl
        · rfl
        · simp only [Option.map]
          have e :=
              sn_node_local pcall0 crypto codec ctx0 st tr qy hq d c l hb i n
          rw [hb] at e; rw [e]
          simp only [Ne.symm hi, ↓reduceIte]
    · rw [nextNodes_noop _ _ _ _ _ _ _ (by rw [hb]; exact hd)]
      by_cases hi : i = d
      · subst hi
        rcases h0 : st.nodes[i]? with _ | (_ | n)
        · rfl
        · rfl
        · exfalso; apply hd
          have hl : i < st.nodes.length := by
            by_contra hc; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
          refine ⟨hl, ?_⟩
          rw [getElem!_pos st.nodes i hl]
          rw [List.getElem?_eq_getElem hl] at h0
          simp only [Option.some.injEq] at h0
          rw [h0]; rfl
      · rcases h : st.nodes[i]? with _ | (_ | n)
        · rfl
        · rfl
        · simp only [Option.map]
          have e :=
              sn_node_local pcall0 crypto codec ctx0 st tr qy hq d c l hb i n
          rw [hb] at e; rw [e]
          simp only [Ne.symm hi, ↓reduceIte]

theorem sn_extra_noop {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none)
    (hnv : ∀ d c l, tr.base = .local_ d c l →
        ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome)) :
    AbstractProtocol2Sum.extra (Nonce := Nonce) codec ctx0
        (_root_.AbstractPreprepare.nextBase (pcall0.first (codecPP codec))
          crypto (codecPP codec))
        (AbstractProtocol3.extra (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractRelayedVote.nextBase (pcall0.second.pp (codecP codec))
            crypto (codecP codec))
          (AbstractRelayedVote.nextBase (pcall0.second.p (codecPC codec))
            crypto (codecPC codec))
          (AbstractRelayedVote.nextBase (pcall0.second.c (codecC codec))
            crypto (codecC codec)))
        st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3 P4)) = st.extra := by
  simp only [AbstractProtocol2Sum.extra, AbstractProtocol3.extra,
    _root_.AbstractPreprepare.nextBase, AbstractRelayedVote.nextBase]
  rw [sn_transition1 crypto codec ctx0 st tr qy hq, sn_transition2 crypto codec
    ctx0 st tr qy hq, sn_transition3 crypto codec ctx0 st tr qy hq,
    sn_transition4 crypto codec ctx0 st tr qy hq]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [_root_.AbstractPreprepare.nextBaseHelper,
      AbstractRelayedVote.nextBaseHelper,
      transition1, transition2, transition3, transition4, hb]
    rfl
  · have hd := hnv d c l hb
    obtain ⟨c1, l1, h1⟩ := sn_transition1_base crypto codec ctx0 tr qy d c l hb
    obtain ⟨c2, l2, h2⟩ := sn_transition2_base crypto codec ctx0 tr qy d c l hb
    obtain ⟨c3, l3, h3⟩ := sn_transition3_base crypto codec ctx0 tr qy d c l hb
    obtain ⟨c4, l4, h4⟩ := sn_transition4_base crypto codec ctx0 tr qy d c l hb
    have hv1 : ¬ (d < (AbstractProtocol2Sum.state1 st).nodes.length ∧
        (AbstractProtocol2Sum.state1 st).nodes[d]!.isSome) :=
      fun h => hd ((sn_validSum1 st.nodes d).1 h)
    have hv2 : ¬ (d < (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes.length ∧
        (AbstractProtocol3.state1
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome) :=
      fun h => hd ((sn_validP st.nodes d).1 h)
    have hv3 : ¬ (d < (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes.length ∧
        (AbstractProtocol3.state2
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome) :=
      fun h => hd ((sn_validPC st.nodes d).1 h)
    have hv4 : ¬ (d < (AbstractProtocol3.state3
        (AbstractProtocol2Sum.state2 st)).nodes.length ∧
        (AbstractProtocol3.state3
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome) :=
      fun h => hd ((sn_validC st.nodes d).1 h)
    simp only [_root_.AbstractPreprepare.nextBaseHelper,
      AbstractRelayedVote.nextBaseHelper, h1, h2, h3, h4,
      ifHonest_eq_ite_get!, hv1, hv2, hv3, hv4, ↓reduceIte]
    rfl

theorem sn_nodes1_map {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractProtocol3.nodes1 nodes = nodes.map (Option.map (·.pp)) := by
  apply List.ext_getElem?
  intro i
  unfold AbstractProtocol3.nodes1 Dafny.Seq.gen
  rw [List.getElem?_ofFn, List.getElem?_map]
  by_cases h : i < nodes.length
  · simp only [h, List.getElem?_eq_getElem h, Option.map_some]
    show some _ = some _
    congr 1
    cases nodes[i] <;> rfl
  · simp [h]

theorem sn_nodes2_map {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractProtocol3.nodes2 nodes = nodes.map (Option.map (·.p)) := by
  apply List.ext_getElem?
  intro i
  unfold AbstractProtocol3.nodes2 Dafny.Seq.gen
  rw [List.getElem?_ofFn, List.getElem?_map]
  by_cases h : i < nodes.length
  · simp only [h, List.getElem?_eq_getElem h, Option.map_some]
    show some _ = some _
    congr 1
    cases nodes[i] <;> rfl
  · simp [h]

theorem sn_nodes3_map {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractProtocol3.nodes3 nodes = nodes.map (Option.map (·.c)) := by
  apply List.ext_getElem?
  intro i
  unfold AbstractProtocol3.nodes3 Dafny.Seq.gen
  rw [List.getElem?_ofFn, List.getElem?_map]
  by_cases h : i < nodes.length
  · simp only [h, List.getElem?_eq_getElem h, Option.map_some]
    show some _ = some _
    congr 1
    cases nodes[i] <;> rfl
  · simp [h]

theorem sn_nodes1_set {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3)))
    (d : Nat) (x : JoinProgram3.X3 N1 N2 N3) :
    AbstractProtocol3.nodes1 (nodes.set d (some x)) =
      (AbstractProtocol3.nodes1 nodes).set d (some x.pp) := by
  rw [sn_nodes1_map, sn_nodes1_map, List.map_set]; rfl

theorem sn_nodes2_set {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3)))
    (d : Nat) (x : JoinProgram3.X3 N1 N2 N3) :
    AbstractProtocol3.nodes2 (nodes.set d (some x)) =
      (AbstractProtocol3.nodes2 nodes).set d (some x.p) := by
  rw [sn_nodes2_map, sn_nodes2_map, List.map_set]; rfl

theorem sn_nodes3_set {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3)))
    (d : Nat) (x : JoinProgram3.X3 N1 N2 N3) :
    AbstractProtocol3.nodes3 (nodes.set d (some x)) =
      (AbstractProtocol3.nodes3 nodes).set d (some x.c) := by
  rw [sn_nodes3_map, sn_nodes3_map, List.map_set]; rfl

theorem sn_pref_nextNodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    _root_.AbstractPreprepare.nextNodes crypto (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st)
        (transition1 crypto codec tr ctx0 qy) = AbstractProtocol2Sum.nodes1
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition1_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol2Sum.state1 st).nodes.length ∧
      (AbstractProtocol2Sum.state1 st).nodes[d]!.isSome :=
        (sn_validSum1 st.nodes d).mpr hd
  unfold _root_.AbstractPreprepare.nextNodes
  simp only [h1, ifHonest_eq_ite_get!]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [_root_.AbstractPreprepare.nextNodeHelper, h1, ↓reduceIte,
    AbstractProtocol2Sum.nodes1_set]
  rw [leaderOk_state1, leader_state1]
  congr 2
  rw [show (AbstractProtocol2Sum.state1 st).nodes = AbstractProtocol2Sum.nodes1
       st.nodes from rfl, nodes1_get]
  rfl

theorem sn_vote_nextNodes2 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractRelayedVote.nextNodes (pcall0.second.pp (codecP codec))
        crypto (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st))
        (transition2 crypto codec tr ctx0 qy) =
      AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy)) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition2_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol3.state1
      (AbstractProtocol2Sum.state2 st)).nodes.length ∧
      (AbstractProtocol3.state1
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome
      := (sn_validP st.nodes d).mpr hd
  rw [AbstractRelayedVote.nextNodes_old]
  simp only [h1]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [AbstractRelayedVote.nextNodeHelper, h1,
      ↓reduceIte, AbstractProtocol2Sum.nodes2_set, sn_nodes1_set]
  congr 2
  rw [show (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes =
      AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes) from rfl,
    nodes2_get, computeSend_nodes2, ← AbstractProtocol3.nodes1_spec,
    AbstractProtocol2Sum.nodes2_length]
  rfl

theorem sn_vote_nextNodes3 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractRelayedVote.nextNodes (pcall0.second.p (codecPC codec))
        crypto (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st))
        (transition3 crypto codec tr ctx0 qy) =
      AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy)) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition3_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol3.state2
      (AbstractProtocol2Sum.state2 st)).nodes.length ∧
      (AbstractProtocol3.state2
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome
      := (sn_validPC st.nodes d).mpr hd
  rw [AbstractRelayedVote.nextNodes_old]
  simp only [h1]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [AbstractRelayedVote.nextNodeHelper, h1,
      ↓reduceIte, AbstractProtocol2Sum.nodes2_set, sn_nodes2_set]
  congr 2
  rw [show (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes =
      AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes) from rfl,
    nodes3_get, computeSend_nodes3, ← AbstractProtocol3.nodes2_spec,
    AbstractProtocol2Sum.nodes2_length]
  rfl

theorem sn_vote_nextNodes4 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractRelayedVote.nextNodes (pcall0.second.c (codecC codec))
        crypto (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st))
        (transition4 crypto codec tr ctx0 qy) =
      AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy)) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition4_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol3.state3
      (AbstractProtocol2Sum.state2 st)).nodes.length ∧
      (AbstractProtocol3.state3
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome
      := (sn_validC st.nodes d).mpr hd
  rw [AbstractRelayedVote.nextNodes_old]
  simp only [h1]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [AbstractRelayedVote.nextNodeHelper, h1,
      ↓reduceIte, AbstractProtocol2Sum.nodes2_set, sn_nodes3_set]
  congr 2
  rw [show (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)).nodes =
      AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes) from rfl,
    nodes4_get, computeSend_nodes4, ← AbstractProtocol3.nodes3_spec,
    AbstractProtocol2Sum.nodes2_length]
  rfl

theorem sn_allDelivered1 (nodes : List (Option Node)) :
    _root_.AbstractPreprepare.AllDelivered (AbstractProtocol2Sum.nodes1 nodes)
      ↔ AllPreprepareDelivered nodes := by
  unfold _root_.AbstractPreprepare.AllDelivered AllPreprepareDelivered
  refine forall_congr' fun i => ?_
  rw [forall_honestNode_iff_get!, sn_validSum1, nodes1_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.first.recv <;> simp

theorem sn_allDelivered2 (nodes : List (Option Node)) :
    AbstractRelayedVote.AllDelivered
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)) ↔
      AllPrepareDelivered nodes := by
  unfold AllPrepareDelivered
  rw [AbstractRelayedVote.allDelivered_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validP, nodes2_get]

theorem sn_allDelivered3 (nodes : List (Option Node)) :
    AbstractRelayedVote.AllDelivered
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)) ↔
      AllPrecommitDelivered nodes := by
  unfold AllPrecommitDelivered
  rw [AbstractRelayedVote.allDelivered_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validPC, nodes3_get]

theorem sn_allDelivered4 (nodes : List (Option Node)) :
    AbstractRelayedVote.AllDelivered
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)) ↔
      AllCommitDelivered nodes := by
  unfold AllCommitDelivered
  rw [AbstractRelayedVote.allDelivered_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validC, nodes4_get]

theorem sn_unanimous2 (nodes : List (Option Node)) (v : ViewValue) :
    AbstractRelayedVote.UnanimousSend
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))
      (some v) ↔ UnanimousPrepare nodes v := by
  unfold UnanimousPrepare
  rw [AbstractRelayedVote.unanimousSend_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validP, nodes2_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.second.pp.send <;> simp

theorem sn_unanimous3 (nodes : List (Option Node)) (v : ViewValue) :
    AbstractRelayedVote.UnanimousSend
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))
      (some v) ↔ UnanimousPrecommit nodes v := by
  unfold UnanimousPrecommit
  rw [AbstractRelayedVote.unanimousSend_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validPC, nodes3_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.second.p.send <;> simp

theorem sn_unanimous4 (nodes : List (Option Node)) (v : ViewValue) :
    AbstractRelayedVote.UnanimousSend
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))
      (some v) ↔ UnanimousCommit nodes v := by
  unfold UnanimousCommit
  rw [AbstractRelayedVote.unanimousSend_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validC, nodes4_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.second.c.send <;> simp

theorem sn_pick2 (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) :
    (if AbstractRelayedVote.Ready params
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))
        (AbstractRelayedVote.computeSend
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)))
      then AbstractRelayedVote.computeSend
            (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))
      else none) =
    (if ReadyPrepare params nodes then computePrepareSend nodes else none) := by
  rw [computeSend_nodes2]
  unfold ReadyPrepare
  generalize computePrepareSend nodes = s
  cases s with
  | none => split_ifs <;> rfl
  | some v => simp

theorem sn_pick3 (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) :
    (if AbstractRelayedVote.Ready params
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))
        (AbstractRelayedVote.computeSend
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)))
      then AbstractRelayedVote.computeSend
            (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))
      else none) =
    (if ReadyPrecommit params nodes then computePrecommitSend nodes else none) := by
  rw [computeSend_nodes3]
  unfold ReadyPrecommit
  generalize computePrecommitSend nodes = s
  cases s with
  | none => split_ifs <;> rfl
  | some v => simp

theorem sn_pick4 (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) :
    (if AbstractRelayedVote.Ready params
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))
        (AbstractRelayedVote.computeSend
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)))
      then AbstractRelayedVote.computeSend
            (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))
      else none) =
    (if ReadyCommit params nodes then computeCommitSend nodes else none) := by
  rw [computeSend_nodes4]
  unfold ReadyCommit
  generalize computeCommitSend nodes = s
  cases s with
  | none => split_ifs <;> rfl
  | some v => simp

theorem sn_validContext2 (nodes : List (Option Node))
    (ctx ctx' : RelayedVoteAPI.Context) (h : ctx.unseal_ = ctx'.unseal_) :
    AbstractRelayedVote.ValidContext
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)) ctx ↔
      ValidPrepareContext nodes ctx' := by
  unfold ValidPrepareContext
  rw [AbstractRelayedVote.validContext_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validP, nodes2_get]
  simp only [AbstractRelayedVote.ValidContextAt, ValidPrepareContextAt, h]

theorem sn_validContext3 (nodes : List (Option Node))
    (ctx ctx' : RelayedVoteAPI.Context) (h : ctx.unseal_ = ctx'.unseal_) :
    AbstractRelayedVote.ValidContext
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)) ctx ↔
      ValidPrecommitContext nodes ctx' := by
  unfold ValidPrecommitContext
  rw [AbstractRelayedVote.validContext_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validPC, nodes3_get]
  simp only [AbstractRelayedVote.ValidContextAt, ValidPrecommitContextAt, h]

theorem sn_validContext4 (nodes : List (Option Node))
    (ctx ctx' : RelayedVoteAPI.Context) (h : ctx.unseal_ = ctx'.unseal_) :
    AbstractRelayedVote.ValidContext
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)) ctx ↔
      ValidCommitContext nodes ctx' := by
  unfold ValidCommitContext
  rw [AbstractRelayedVote.validContext_iff]
  refine forall_congr' fun i => ?_
  rw [sn_validC, nodes4_get]
  simp only [AbstractRelayedVote.ValidContextAt, ValidCommitContextAt, h]

theorem sn_perturb2 {P1 P2 P3 P4 Nonce Msg : Type} (st : State P1 P2 P3 P4)
    (vv : AbstractRelayedVote.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Msg)
    (nodes' : List (Option Node))
    (t : AbstractRelayedVote.Transition P2 Nonce)
    (hn : AbstractRelayedVote.nextNodes vv crypto codec
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) t =
      AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes')) :
    AbstractRelayedVote.PerturbProtocolStable vv crypto codec
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) t ↔
      PerturbPrepareProtocolStable st nodes' t := by
  obtain ⟨base, abs⟩ := t
  rcases base with g | ⟨d, c, l⟩
  · exact Iff.rfl
  · simp only [AbstractRelayedVote.perturbProtocolStable_iff, hn,
        PerturbPrepareProtocolStable]
    rw [show (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes =
      AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes) from rfl]
    cases l with
    | message cr src msg ps =>
      simp only [nodes2_get]
      simp only [← AbstractProtocol3.nodes1_spec,
        AbstractProtocol2Sum.nodes2_length,
        getElem!_nodes1, getElem!_sumNodes2, Option.isSome_map]
      exact Iff.rfl
    | _ =>
      simp only [← AbstractProtocol3.nodes1_spec,
        AbstractProtocol2Sum.nodes2_length,
        getElem!_nodes1, getElem!_sumNodes2, Option.isSome_map]
      exact Iff.rfl

theorem sn_perturb3 {P1 P2 P3 P4 Nonce Msg : Type} (st : State P1 P2 P3 P4)
    (vv : AbstractRelayedVote.PrivateCall P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Msg)
    (nodes' : List (Option Node))
    (t : AbstractRelayedVote.Transition P3 Nonce)
    (hn : AbstractRelayedVote.nextNodes vv crypto codec
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) t =
      AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes')) :
    AbstractRelayedVote.PerturbProtocolStable vv crypto codec
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) t ↔
      PerturbPrecommitProtocolStable st nodes' t := by
  obtain ⟨base, abs⟩ := t
  rcases base with g | ⟨d, c, l⟩
  · exact Iff.rfl
  · simp only [AbstractRelayedVote.perturbProtocolStable_iff, hn,
        PerturbPrecommitProtocolStable]
    rw [show (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes =
      AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes) from rfl]
    cases l with
    | message cr src msg ps =>
      simp only [nodes3_get]
      simp only [← AbstractProtocol3.nodes2_spec,
        AbstractProtocol2Sum.nodes2_length,
        getElem!_nodes2, getElem!_sumNodes2, Option.isSome_map]
      exact Iff.rfl
    | _ =>
      simp only [← AbstractProtocol3.nodes2_spec,
        AbstractProtocol2Sum.nodes2_length,
        getElem!_nodes2, getElem!_sumNodes2, Option.isSome_map]
      exact Iff.rfl

theorem sn_perturb4 {P1 P2 P3 P4 Nonce Msg : Type} (st : State P1 P2 P3 P4)
    (vv : AbstractRelayedVote.PrivateCall P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Msg)
    (nodes' : List (Option Node))
    (t : AbstractRelayedVote.Transition P4 Nonce)
    (hn : AbstractRelayedVote.nextNodes vv crypto codec
      (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) t =
      AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes')) :
    AbstractRelayedVote.PerturbProtocolStable vv crypto codec
      (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) t ↔
      PerturbCommitProtocolStable st nodes' t := by
  obtain ⟨base, abs⟩ := t
  rcases base with g | ⟨d, c, l⟩
  · exact Iff.rfl
  · simp only [AbstractRelayedVote.perturbProtocolStable_iff, hn,
        PerturbCommitProtocolStable]
    rw [show (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)).nodes =
      AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes) from rfl]
    cases l with
    | message cr src msg ps =>
      simp only [nodes4_get]
      simp only [← AbstractProtocol3.nodes3_spec,
        AbstractProtocol2Sum.nodes2_length,
        getElem!_nodes3, getElem!_sumNodes2, Option.isSome_map]
      exact Iff.rfl
    | _ =>
      simp only [← AbstractProtocol3.nodes3_spec,
        AbstractProtocol2Sum.nodes2_length,
        getElem!_nodes3, getElem!_sumNodes2, Option.isSome_map]
      exact Iff.rfl

theorem sn_pref_nextExtra_interrupt {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend del : Bool)
    (dl : Option Time) (i1 i2 : PreprepareAPI.InterruptQ)
    (h : newsend = true → i1 () = i2 ()) :
    _root_.AbstractPreprepare.nextExtra ex stable time delay newsend del dl
        i1 = _root_.AbstractPreprepare.nextExtra ex stable time delay newsend
        del dl i2 := by
  cases newsend
  · funext r lr
    simp only [_root_.AbstractPreprepare.nextExtra, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
  · have : i1 = i2 := funext fun u => by cases u; exact h rfl
    rw [this]

theorem sn_leader1 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    _root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st) =
      leader st := by
  exact leader_state1 st

theorem sn_extra_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (ctx0 : Context) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (q : Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractProtocol2Sum.extra (Nonce := Nonce) codec ctx0
        (_root_.AbstractPreprepare.nextBase (pcall0.first (codecPP codec))
          crypto (codecPP codec))
        (AbstractProtocol3.extra (AbstractProtocol2Sum.codec2 codec) ctx0.second
          (AbstractRelayedVote.nextBase (pcall0.second.pp (codecP codec))
            crypto (codecP codec))
          (AbstractRelayedVote.nextBase (pcall0.second.p (codecPC codec))
            crypto (codecPC codec))
          (AbstractRelayedVote.nextBase (pcall0.second.c (codecC codec))
            crypto (codecC codec)))
        st
        (⟨ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec
          ctx0 (some q) tr.base, tr.abs⟩ :
            AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3 P4)) =
      nextExtra crypto codec ctx0 (applyCodec pcall0 codec) st tr (some q)
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr
            (some q)) := by
  have hq : ∀ d' c' l', tr.base = .local_ d' c' l' →
      ¬ (d' < st.nodes.length ∧ st.nodes[d']!.isSome) → some q = none := by
    intro d' c' l' hb' hd'
    rw [hb] at hb'; cases hb'; exact absurd hd hd'
  simp only [AbstractProtocol2Sum.extra, AbstractProtocol3.extra,
      _root_.AbstractPreprepare.nextBase, AbstractRelayedVote.nextBase]
  rw [sn_transition1 crypto codec ctx0 st tr _ hq, sn_transition2 crypto codec
    ctx0 st tr _ hq, sn_transition3 crypto codec ctx0 st tr _ hq,
    sn_transition4 crypto codec ctx0 st tr _ hq,
    nextExtra_local _ _ _ _ _ _ _ _ d c l hb hd]
  dsimp only
  set C := HotStuffRoundImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c with hC
  obtain ⟨l1, hl1, -⟩ := sumLockstep1_local codec d C l
  obtain ⟨l2', hl2', -⟩ := sumLockstep2_local codec d C l
  obtain ⟨l2, hl2, -⟩ :=
    lockstep1_local (AbstractProtocol2Sum.codec2 codec) d C.second l2'
  obtain ⟨l3, hl3, -⟩ :=
    lockstep2_local (AbstractProtocol2Sum.codec2 codec) d C.second l2'
  obtain ⟨l4, hl4, -⟩ :=
    lockstep3_local (AbstractProtocol2Sum.codec2 codec) d C.second l2'
  have h1 : (transition1 crypto codec tr ctx0 (some q)).base =
      .local_ d C.first l1 := by
    rw [transition1_local crypto codec tr ctx0 q d c l hb]; exact hl1
  have h2 : (transition2 crypto codec tr ctx0 (some q)).base =
      .local_ d C.second.pp l2 := by
    rw [transition2_local crypto codec tr ctx0 q d c l hb]
    show AbstractProtocol3.lockstep1 _ (AbstractProtocol2Sum.lockstep2 codec
      (.local_ d C l)) = _
    rw [hl2', hl2]
  have h3 : (transition3 crypto codec tr ctx0 (some q)).base =
      .local_ d C.second.p l3 := by
    rw [transition3_local crypto codec tr ctx0 q d c l hb]
    show AbstractProtocol3.lockstep2 _ (AbstractProtocol2Sum.lockstep2 codec
      (.local_ d C l)) = _
    rw [hl2', hl3]
  have h4 : (transition4 crypto codec tr ctx0 (some q)).base =
      .local_ d C.second.c l4 := by
    rw [transition4_local crypto codec tr ctx0 q d c l hb]
    show AbstractProtocol3.lockstep3 _ (AbstractProtocol2Sum.lockstep2 codec
      (.local_ d C l)) = _
    rw [hl2', hl4]
  have hd1 : d < (AbstractProtocol2Sum.state1 st).nodes.length ∧
      (AbstractProtocol2Sum.state1 st).nodes[d]!.isSome :=
        (sn_validSum1 st.nodes d).mpr hd
  have hd2 : d < (AbstractProtocol3.state1
      (AbstractProtocol2Sum.state2 st)).nodes.length ∧
      (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome :=
        (sn_validP st.nodes d).mpr hd
  have hd3 : d < (AbstractProtocol3.state2
      (AbstractProtocol2Sum.state2 st)).nodes.length ∧
      (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome :=
        (sn_validPC st.nodes d).mpr hd
  have hd4 : d < (AbstractProtocol3.state3
      (AbstractProtocol2Sum.state2 st)).nodes.length ∧
      (AbstractProtocol3.state3
        (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome :=
        (sn_validC st.nodes d).mpr hd
  simp only [_root_.AbstractPreprepare.nextBaseHelper,
    AbstractRelayedVote.nextBaseHelper, h1, h2, h3, h4,
    ifHonest_eq_ite_get!, forall_honest_iff, hd1, hd2, hd3, hd4, and_self,
    ↓reduceIte, leaderhonest_state1, true_implies]
  rw [sn_pref_nextNodes pcall0 crypto codec ctx0 st tr _ d c l hb hd,
    sn_vote_nextNodes2 pcall0 crypto codec ctx0 st tr _ d c l hb hd,
    sn_vote_nextNodes3 pcall0 crypto codec ctx0 st tr _ d c l hb hd,
    sn_vote_nextNodes4 pcall0 crypto codec ctx0 st tr _ d c l hb hd]
  congr 1
  · have ha1 : (transition1 crypto codec tr ctx0 (some q)).abs =
        tr.abs.first := by
      rw [transition1_local crypto codec tr ctx0 q d c l hb]
    simp only [sn_leader1]
    simp only [AbstractProtocol2Sum.state1, ha1, sn_allDelivered1]
    rw [sn_pref_nextExtra_interrupt _ _ _ _ _ _ _ C.first.interrupt
      (HotStuffRoundImplementation.preprepareInterrupt c
        (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d C.first l1)))]
    · congr <;> exact (Bool.decide_and _ _).symm
    intro hnew
    have hi := of_decide_eq_true hnew
    unfold _root_.AbstractPreprepare.InterruptTransitionOk at hi
    rw [h1] at hi
    obtain ⟨hi1, -, -, -, hi5⟩ := hi
    obtain rfl : l1 = .interrupt := by
      cases l1 with
      | interrupt => rfl
      | _ => exact hi1.elim
    rw [hC] at hi5 ⊢
    rw [hb] at hi5 ⊢
    cases l with
    | interrupt => rfl
    | timeout t => simp [AbstractProtocol2Sum.lockstep1] at hl1
    | message cr src msg ps =>
      exact absurd hi5 (by
        simp [HotStuffRoundImplementation.context,
          HotStuffRoundImplementation.preprepareContext,
          HotStuffRoundImplementation.preprepareInterrupt,
            EnumeratedNetwork.transitionEvent])
  · congr 1
    · have ha : (transition2 crypto codec tr ctx0 (some q)).abs =
          tr.abs.second.pp := by
        rw [transition2_local crypto codec tr ctx0 q d c l hb]
      have hv : ∀ e, AbstractRelayedVote.ValidContext
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))
          C.second.pp ↔ ValidPrepareContext st.nodes
            (HotStuffRoundImplementation.prepareContext q c e) :=
        fun e => sn_validContext2 _ _ _ (by rw [hC]; rfl)
      simp only [sn_perturb2 st _ _ _ _ _
        (sn_vote_nextNodes2 pcall0 crypto codec ctx0 st tr _ d c l hb hd)]
      simp only [ha, sn_pick2, sn_allDelivered2]
      rw
        [show
          (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes =
        AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes) from
           rfl,
        hv (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d C.second.pp l2)),
        nodes2_get st.nodes d, pNodeAt_local st tr d c l hb hd, sn_pick2]
      rfl
    · have ha : (transition3 crypto codec tr ctx0 (some q)).abs =
          tr.abs.second.p := by
        rw [transition3_local crypto codec tr ctx0 q d c l hb]
      have hv : ∀ e, AbstractRelayedVote.ValidContext
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes))
          C.second.p ↔ ValidPrecommitContext st.nodes
            (HotStuffRoundImplementation.precommitContext q c e) :=
        fun e => sn_validContext3 _ _ _ (by rw [hC]; rfl)
      simp only [sn_perturb3 st _ _ _ _ _
        (sn_vote_nextNodes3 pcall0 crypto codec ctx0 st tr _ d c l hb hd)]
      simp only [ha, sn_pick3, sn_allDelivered3]
      rw
        [show
          (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes =
        AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes) from
           rfl,
        hv (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d C.second.p l3)),
        nodes3_get st.nodes d, pcNodeAt_local st tr d c l hb hd, sn_pick3]
      rfl
    · have ha : (transition4 crypto codec tr ctx0 (some q)).abs =
          tr.abs.second.c := by
        rw [transition4_local crypto codec tr ctx0 q d c l hb]
      have hv : ∀ e, AbstractRelayedVote.ValidContext
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))
          C.second.c ↔ ValidCommitContext st.nodes
            (HotStuffRoundImplementation.commitContext q c e) :=
        fun e => sn_validContext4 _ _ _ (by rw [hC]; rfl)
      simp only [sn_perturb4 st _ _ _ _ _
        (sn_vote_nextNodes4 pcall0 crypto codec ctx0 st tr _ d c l hb hd)]
      simp only [ha, sn_pick4, sn_allDelivered4]
      rw
        [show
          (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)).nodes =
        AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes) from
           rfl,
        hv (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d C.second.c l4)),
        nodes4_get st.nodes d, cNodeAt_local st tr d c l hb hd, sn_pick4]
      rfl

theorem simplify_next_core {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (K : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none)
    (hs : ∀ d c l, tr.base = .local_ d c l →
      d < st.nodes.length ∧ st.nodes[d]!.isSome → ∃ q, qy = some q) :
    let rtr : AbstractNetwork.Transition Context Nonce
          (ExtraTransition P1 P2 P3 P4) :=
      { base := ProofBuilder.restrictTransition
          HotStuffRoundImplementation.context crypto codec K qy tr.base,
        abs := tr.abs }
    let nodeF := AbstractProtocol2Sum.node (Nonce := Nonce) codec K
        (_root_.AbstractPreprepare.nextNode (pcall0.first (codecPP codec))
          crypto (codecPP codec))
        (AbstractProtocol3.node (AbstractProtocol2Sum.codec2 codec) K.second
          (AbstractRelayedVote.nextNode (pcall0.second.pp (codecP codec))
            crypto (codecP codec))
          (AbstractRelayedVote.nextNode (pcall0.second.p (codecPC codec))
            crypto (codecPC codec))
          (AbstractRelayedVote.nextNode (pcall0.second.c (codecC codec))
            crypto (codecC codec)))
    let extraF := AbstractProtocol2Sum.extra (Nonce := Nonce) codec K
        (_root_.AbstractPreprepare.nextBase (pcall0.first (codecPP codec))
          crypto (codecPP codec))
        (AbstractProtocol3.extra (AbstractProtocol2Sum.codec2 codec) K.second
          (AbstractRelayedVote.nextBase (pcall0.second.pp (codecP codec))
            crypto (codecP codec))
          (AbstractRelayedVote.nextBase (pcall0.second.p (codecPC codec))
            crypto (codecPC codec))
          (AbstractRelayedVote.nextBase (pcall0.second.c (codecC codec))
            crypto (codecC codec)))
    (match tr.base with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          nodeF st rtr dest st.nodes[dest]!.get! =
            (nextNodes crypto codec K (applyCodec pcall0 codec) st tr
              qy)[dest]!.get!
      | .global _ => True) ∧
    ProofBuilder.next (AbstractProtocol2Sum.And _root_.AbstractPreprepare.TickOk
        (AbstractProtocol3.And_ AbstractRelayedVote.TickOk
          AbstractRelayedVote.TickOk AbstractRelayedVote.TickOk))
        extraF nodeF st rtr =
      HotStuffRoundRestriction.next (applyCodec pcall0 codec) crypto codec K st
        tr qy := by
  intro rtr nodeF extraF
  obtain ⟨g, hb⟩ | ⟨d, c, l, hb⟩ : (∃ g, tr.base = .global g) ∨
      (∃ d c l, tr.base = .local_ d c l) := by
    rcases tr.base with g | ⟨d, c, l⟩
    · exact Or.inl ⟨g, rfl⟩
    · exact Or.inr ⟨d, c, l, rfl⟩
  · refine ⟨?_, ?_⟩
    · split
      · rename_i heq; rw [hb] at heq; cases heq
      · trivial
    have hE := sn_extra_noop pcall0 crypto codec K st tr qy hq
      (by intro d c l h; rw [hb] at h; cases h)
    have ht : AbstractProtocol2Sum.And _root_.AbstractPreprepare.TickOk
        (AbstractProtocol3.And_ AbstractRelayedVote.TickOk
          AbstractRelayedVote.TickOk AbstractRelayedVote.TickOk) st ↔
        TickOk st := Iff.rfl
    simp only [ProofBuilder.next, HotStuffRoundRestriction.next, extraF, rtr,
      hE, ht]
    simp only [hb, ProofBuilder.restrictTransition]
    by_cases htk : TickOk st <;> cases g <;> simp [htk]
  · refine ⟨?_, ?_⟩
    · split
      next dest ctx' l' heq =>
        rw [hb] at heq; cases heq
        intro hd
        refine
            (sn_node_local pcall0 crypto codec K st tr qy hq d c l hb d _).trans
            ?_
        rw [nextNodes_local _ _ _ _ _ _ _ d c l hb hd,
            getElem!_set_same _ _ _ hd.1]
        simp only [↓reduceIte, Option.get!_some]
        rfl
      · trivial
    have hN := sn_nextNodes pcall0 crypto codec K st tr qy hq
    rw [next_local _ _ _ _ _ _ _ d c l hb]
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · obtain ⟨q, rfl⟩ := hs d c l hb hd
      have hE := sn_extra_local pcall0 crypto codec K st tr q d c l hb hd
      simp only [ProofBuilder.next, nodeF, extraF, rtr, hN, hE]
      simp only [hb, ProofBuilder.restrictTransition]
      simp
    · have hE := sn_extra_noop pcall0 crypto codec K st tr qy hq
        (by intro d' c' l' h; rw [hb] at h; cases h; exact hd)
      simp only [ProofBuilder.next, nodeF, extraF, rtr, hN, hE]
      rw [nextExtra_noop _ _ _ _ _ _ _ _ (by rw [hb]; exact fun h => hd h.1)]
      simp only [hb, ProofBuilder.restrictTransition]
      simp

theorem simplify_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)

    (h1 :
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

    let pcall := applyCodec pcall0 codec

    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0' : JoinProgram3.X3 RelayedVoteAPI.Context RelayedVoteAPI.Context
        RelayedVoteAPI.Context := ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩
    let ctx0 : Context := ⟨spec1.ctx0, ctx0'⟩

    let tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let extra' := AbstractProtocol2Sum.extra codec ctx0
        (spec1.extra' crypto (codecPP codec) pcall0.first)
        (AbstractProtocol3.extra (AbstractProtocol2Sum.codec2 codec) ctx0'
          (spec2.extra' crypto (codecP codec) pcall0.second.pp)
          (spec3.extra' crypto (codecPC codec) pcall0.second.p)
          (spec4.extra' crypto (codecC codec) pcall0.second.c))
    let node' := AbstractProtocol2Sum.node codec ctx0
        (spec1.node' crypto (codecPP codec) pcall0.first)
        (AbstractProtocol3.node (AbstractProtocol2Sum.codec2 codec) ctx0'
          (spec2.node' crypto (codecP codec) pcall0.second.pp)
          (spec3.node' crypto (codecPC codec) pcall0.second.p)
          (spec4.node' crypto (codecC codec) pcall0.second.c))

    let brtr :=
      ProofBuilder.restrictTransition HotStuffRoundImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
          (ExtraTransition P1 P2 P3 P4) :=
      { base := brtr, abs := tr.abs }

    (match tr.base with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          node' st rtr dest st.nodes[dest]!.get! =
            (nextNodes crypto codec ctx0 pcall st tr qy)[dest]!.get!
      | .global _ => True) ∧
    ProofBuilder.next tickp extra' node' st rtr =
      HotStuffRoundRestriction.next pcall crypto codec ctx0 st tr qy := by
  have _ := ctx0
  clear ctx0
  intro pcall spec1 spec2 spec3 spec4 ctx0' ctx0 tickp extra' node' brtr rtr
  have hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) →
      qy = none := fun d c l hb hd =>
    (queryValidity_local crypto codec _ st tr.base qy d c l hb h1).2 hd
  have hs : ∀ d c l, tr.base = .local_ d c l →
      d < st.nodes.length ∧ st.nodes[d]!.isSome → ∃ q, qy = some q :=
    queryValidity_some crypto codec _ st tr.base qy h1
  exact simplify_next_core pcall0 crypto codec ctx0 st tr qy hq hs

def QueryValidPre {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query) : Prop :=
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)

  EdgeInvar crypto codec st ∧
  AbstractProtocol2Sum.QueryOk (spec1.Qyp crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.QueryOk
        (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
        (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
        (spec4.Qyp crypto (codecC codec) pcall0.second.c)) st id evt qy

theorem queryValidPre_unfold {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    EdgeInvar crypto codec st ∧
    _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
      (pcall0.first (codecPP codec))
      (AbstractProtocol2Sum.state1 st) id evt qy.first ∧
    AbstractRelayedVote.QueryValidHelper (pcall0.second.pp (codecP codec))
      (codecP codec) (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st))
      id evt qy.second.pp ∧
    AbstractRelayedVote.QueryValidHelper (pcall0.second.p (codecPC codec))
      (codecPC codec)
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st))
      id evt qy.second.p ∧
    AbstractRelayedVote.QueryValidHelper (pcall0.second.c (codecC codec))
      (codecC codec) (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st))
      id evt qy.second.c := by
  exact h1

theorem decode4_isSome {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecC codec).dec msg).isSome) : (codec.dec msg).isSome := by
  obtain ⟨m, hm⟩ := decode4_commit codec msg h
  rw [hm]; rfl

theorem decode3_isSome {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecPC codec).dec msg).isSome) : (codec.dec msg).isSome := by
  obtain ⟨m, hm⟩ := decode3_precommit codec msg h
  rw [hm]; rfl

theorem commitReceiveTransitionOk_iff {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4)
    (hinv : InterpretContextOkNode st)
    (hdx : AbstractRelayedVote.DecodeExclusive (pcall0.second.c (codecC codec)))
    (id : NodeID) (n : Node) (hid : id < st.nodes.length)
    (hn : st.nodes[id]! = some n) (evt : Event) :
    AbstractHotStuffRound.CommitReceiveTransitionOk codec u
        (interpretPrivateCall pcall0 codec)
        (computeCommitSend st.nodes) st.nodes.length (interpretPrivate st)
        (interpretNodeHelper n) id evt ↔
      (match evt with
        | .message msg sigs =>
          AbstractRelayedVote.AcceptCertificateHelper (codecC codec)
            (HotStuffRoundAPI.checkViewProof u)
            (pcall0.second.c (codecC codec)) st.extra.second.c.params
            st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
            n.second.c id msg sigs ∨
          AbstractRelayedVote.AcceptRelayedCertificateHelper (codecC codec)
            (HotStuffRoundAPI.checkViewProof u)
            (pcall0.second.c (codecC codec)) st.extra.second.c.params
            st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
            n.second.c id msg sigs
        | _ => False) := by
  have hni : n.second.p.vproof = n.second.c.vproof := by
    have := (hinv id ⟨hid, by simp [hn]⟩).2.2.2.2.2.2.2.1
    simpa [hn] using this
  cases evt with
  | message msg sigs =>
    unfold AbstractHotStuffRound.CommitReceiveTransitionOk
    simp only [interpretPrivateCall, interpretPhase, interpretPhaseHelper]
    have hcond : id < (interpretPrivate st).nodes.length ∧
        (interpretPrivate st).nodes[id]!.isSome :=
          ⟨hid, by simp [interpretPrivate, hn]⟩
    simp only [hcond, and_self, ↓reduceIte]
    have hnode : (interpretPrivate st).nodes[id]!.get! =
        n := by simp [interpretPrivate, hn]
    simp only [hnode]
    have hpc : (applyCodec pcall0 codec).second.c =
        pcall0.second.c (codecC codec) := rfl
    have hpn : (interpretPrivate st).nodes = st.nodes := rfl
    have hpcm : (interpretPrivate st).commit = st.extra.second.c.priv := rfl
    have hpcp : (interpretPrivate st).cparams = st.extra.second.c.params := rfl
    simp only [hpc, hpn, hpcm, hpcp]
    by_cases hach : AbstractRelayedVote.AcceptCertificateHelper (codecC codec)
        (HotStuffRoundAPI.checkViewProof u) (pcall0.second.c (codecC codec))
        st.extra.second.c.params st.extra.second.c.priv
        (computeCommitSend st.nodes) st.nodes.length n.second.c id msg sigs
    · have hach' := hach
      obtain ⟨hs, ⟨-, hdec, -⟩, hvp, hrecv, -, hval⟩ := hach'
      simp only [hach, ↓reduceIte, true_and, true_or, iff_true]
      refine ⟨decode4_isSome codec msg hdec, hs, hval, ?_, hrecv⟩
      intro hnone
      exfalso
      simp only [interpretNodeHelper] at hnone
      rw [hni, Option.isNone_iff_eq_none] at hnone
      rw [hnone] at hvp
      exact absurd hvp (by simp)
    · simp only [hach, ↓reduceIte, false_or]
      by_cases hrel : AbstractRelayedVote.AcceptRelayedCertificateHelper
          (codecC codec) (HotStuffRoundAPI.checkViewProof u)
          (pcall0.second.c (codecC codec)) st.extra.second.c.params
          st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
          n.second.c id msg sigs
      · have hrel' := hrel
        obtain ⟨hs, hacm, hrecv, -⟩ := hrel'
        have hacm' := hacm
        obtain ⟨hdec, hdc, -, -, hvc, -⟩ := hacm'
        simp only [hrel, ↓reduceIte, true_and, iff_true]
        refine ⟨decode4_isSome codec msg hdec, hs, ?_, hrecv⟩
        intro hnone
        simp only [interpretNodeHelper] at hnone
        have hcn : n.second.c.vproof.isNone := by rw [← hni]; exact hnone
        obtain ⟨m, hm⟩ := decode4_commit codec msg hdec
        have hent : EntersView (codecC codec)
            (HotStuffRoundAPI.checkViewProof u) (pcall0.second.c (codecC codec))
            st.extra.second.c.params st.extra.second.c.priv st.nodes.length
            n.second.c id msg sigs := ⟨hcn, Or.inr hacm⟩
        have hdx' : ((pcall0.second.c (codecC codec)).decode msg sigs).isNone :=
          by
            cases h : ((pcall0.second.c (codecC codec)).decode msg sigs) with
            | none => rfl
            | some _ =>
              have := hdx msg sigs (by simp [h])
              rw [Option.isNone_iff_eq_none] at this
              rw [this] at hdc; exact absurd hdc (by simp)
        have hmp : AbstractRelayedVote.messageProof
            (pcall0.second.c (codecC codec)) msg sigs =
            ((pcall0.second.c (codecC codec)).decodeCert msg sigs).get!.2.2.get!
            := by
          unfold AbstractRelayedVote.messageProof
          simp only [Option.isNone_iff_eq_none] at hdx'
          simp [hdx']
        have hpf := hvc.resolve_left (by simpa using hcn)
        show (interpretViewProofHelper codec (applyCodec pcall0 codec) u
            (interpretPrivate st) id msg sigs).isSome ∧
          (u (interpretViewProofHelper codec (applyCodec pcall0 codec) u
            (interpretPrivate st) id msg sigs).get! ()).isSome
        unfold interpretViewProofHelper
        simp only [hm, Option.isSome_some, hid, hpn, hn, Option.get!_some,
          hnone, true_and, ↓reduceIte, hpcm, hpcp, hpc, hent,
          Bool.false_eq_true, false_and, hmp]
        exact hpf.2
      · simp only [hrel, ↓reduceIte]
        simp
  | interrupt => simp [AbstractHotStuffRound.CommitReceiveTransitionOk]
  | timeout t => simp [AbstractHotStuffRound.CommitReceiveTransitionOk]

theorem queryValid_nowCommit {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧ ast.extra.ctxok ∧
      ¬ ast.nodes[id]!.get!.retired →
      AbstractHotStuffRound.NowCommitOk (avv codec) crypto codec ast id evt
        ast.nodes[id]!.get! query.nowCommit := by
  obtain ⟨hinv, -, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hdx := hc.2.2.2.2.2.2.2.2.2.2.2.1
  intro avv ast query ⟨hj, hjs, hok, hnret⟩ u
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have hj' : id < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnodes : ast.nodes[id]! = (st.nodes[id]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st id
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[id]! = some n := by
    rw [hnodes] at hjs
    cases h : st.nodes[id]! with
    | none => simp [h] at hjs
    | some n => exact ⟨n, rfl⟩
  have hnode :
      ast.nodes[id]!.get! = interpretNodeHelper n := by rw [hnodes, hn]; rfl
  have hacs : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  have hlen : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hpriv : ast.extra.priv = interpretPrivate st := rfl
  have h3len : (AbstractProtocol3.state3
      (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
    show
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = _
    rw [← AbstractProtocol3.nodes3_spec, AbstractProtocol2Sum.nodes2_length]
  have h3n : (AbstractProtocol3.state3
      (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.c := by
    show (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))[id]!
      = _
    rw [getElem!_nodes3, getElem!_sumNodes2, hn]; rfl
  have hcr : ¬ n.second.c.retired = true := by
    intro h
    rw [hnode] at hnret
    apply hnret
    simp only [interpretNodeHelper]
    exact decide_eq_true (show RetiredAt n from Or.inr (Or.inr (Or.inr h)))
  have hnsm := AbstractRelayedVote.nowSendableMessageOkAt_old.1
    (AbstractRelayedVote.queryValid_sendable_old hc
      ⟨hok'.2.2.2.1, fun ⟨_, _, h⟩ => hcr (by rw [h3n] at h; exact h)⟩
      (HotStuffRoundAPI.checkViewProof u))
  have h3send : AbstractRelayedVote.computeSend
      (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)).nodes =
      computeCommitSend st.nodes := computeSend_nodes4 st.nodes
  simp only [h3len, h3n, h3send, Option.isSome_some, Option.get!_some,
      true_and, hj'] at hnsm
  have hcrt :=
    commitReceiveTransitionOk_iff pcall0 codec u st hok'.2.2.2.2.1 hdx id
    n hj' hn evt
  show AbstractHotStuffRound.NowCommitOkAt codec (avv codec)
    (AbstractHotStuffRound.proxy u (avv codec) crypto ast
        ast.nodes[id]!.get!) id evt
    (HotStuffRoundImplementation.nowPrepare qy.second.c.nowSendableMessage
      (HotStuffRoundAPI.checkViewProof u)) u
  unfold AbstractHotStuffRound.NowCommitOkAt
    AbstractHotStuffRound.proxy AbstractHotStuffRound.summarize
      HotStuffRoundImplementation.nowPrepare
  simp only [hacs, hlen, hpriv, hnode]
  have hcrt' :
      AbstractHotStuffRound.CommitReceiveTransitionOk codec u (avv codec)
      (computeCommitSend st.nodes) st.nodes.length (interpretPrivate st)
        (interpretNodeHelper n)
      id evt ↔ _ := hcrt
  rw [hcrt']
  generalize hm :
      qy.second.c.nowSendableMessage (HotStuffRoundAPI.checkViewProof u) =
      m at hnsm
  obtain ⟨hiff, hval⟩ := hnsm
  cases m with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff,
        false_implies, and_true]
    exact fun h => absurd (hiff.2 h) (by simp)
  | some x =>
    obtain ⟨xv, xp, xc⟩ := x
    have hacc := hiff.1 rfl
    obtain ⟨e1, -, e3, e4⟩ := hval rfl
    simp only [Option.get!_some] at e1 e3 e4
    have hcs : (computeCommitSend st.nodes).isSome := by
      cases evt with
      | message msg sigs =>
        rcases hacc with h | h
        · exact h.1
        · exact h.1
      | _ => exact hacc.elim
    have hp : (AbstractHotStuffRound.computeCommitSend ast.nodes).isSome →
        ast.extra.send.isSome ∧
        (AbstractHotStuffRound.computeCommitSend ast.nodes).get! =
          ast.extra.send.get!.1 :=
      commit_send_is_proposal codec st hok'
    rw [hacs] at hp
    obtain ⟨hs, heq⟩ := hp hcs
    simp only [Option.isSome_some, true_iff, Option.get!_some, forall_const]
    refine ⟨hacc, hcs, e1, hs, by rw [e1, heq], ?_, ?_⟩
    · show xc.view = st.extra.first.params.view
      rw [hinv.2.2.1]; exact e3
    · show (pcall0.second.c (codecC codec)).certx st.extra.second.c.priv xc = _
      rw [e1]; exact e4

theorem qn_vph_precommit {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M3)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.second.p.vproof = none)
    (hdec : codec.dec msg = some (.second (.prepare m))) :
    interpretViewProofHelper codec pcall u (interpretPrivate st) d msg sigs =
      if EntersView (codecPC codec) (HotStuffRoundAPI.checkViewProof u)
          pcall.second.p st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length
          st.nodes[d]!.get!.second.p d msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.p msg sigs)
      else none := by
  unfold interpretViewProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0]; rfl))]
  simp only [hdec, true_and, Bool.false_eq_true, false_and, ↓reduceIte]

theorem qn_messageProof_cert {Private : Type}
    (vv : AbstractRelayedVote.PrivateCall Private)
    (hx : AbstractRelayedVote.DecodeExclusive vv) (msg : Runtime.Message)
    (sigs : List Signature) (hc : (vv.decodeCert msg sigs).isSome) :
    AbstractRelayedVote.messageProof vv msg sigs =
      (vv.decodeCert msg sigs).get!.2.2.get! := by
  unfold AbstractRelayedVote.messageProof
  have : (vv.decode msg sigs).isSome = false := by
    cases h : (vv.decode msg sigs).isSome
    · rfl
    · have := hx msg sigs h
      rw [Option.isNone_iff_eq_none] at this
      rw [this] at hc; cases hc
  rw [this]; rfl

theorem qn_nextMessageViewProof_isSome {Private Message Nonce : Type}
    (unseal_ : PreprepareAPI.UnsealQ) (stopped : Bool)
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (hdec : (codec.dec msg).isSome = true)
    (h : sp.node.vproof.isSome = true ∨
      ((pcall.vproof unseal_ sp.extra.priv id msg sigs).isSome = true ∧
        (unseal_ (pcall.vproof unseal_ sp.extra.priv id msg sigs).get!
          ()).isSome = true)) :
    (AbstractHotStuffRound.nextMessageViewProof unseal_ stopped pcall crypto
      codec sp id (.message msg sigs)).isSome = true := by
  unfold AbstractHotStuffRound.nextMessageViewProof
  dsimp only
  split_ifs with h1 h2 h3 <;> simp_all <;>
    exact Option.isSome_iff_ne_none.mpr h1

theorem queryValid_nowPhase {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧ ast.extra.ctxok ∧
      ¬ ast.nodes[id]!.get!.retired →
      AbstractHotStuffRound.NowPhaseOk (avv codec) crypto codec ast
        ast.nodes[id]!.get! (avv codec).pphase (avv codec).certx
        (AbstractHotStuffRound.computePrepareSend ast.nodes)
        ast.nodes[id]!.get!.pcert.isSome id evt query.nowPrepare ∧
      AbstractHotStuffRound.NowPhaseOk (avv codec) crypto codec ast
        ast.nodes[id]!.get! (avv codec).pcphase (avv codec).pccertx
        (AbstractHotStuffRound.computePrecommitSend ast.nodes)
        ast.nodes[id]!.get!.pccert.isSome id evt query.nowPrecommit ∧
      AbstractHotStuffRound.NowPrecommitSound (avv codec) crypto codec ast
        ast.nodes[id]!.get!
        (AbstractHotStuffRound.computePrecommitSend ast.nodes)
        ast.nodes[id]!.get!.pccert.isSome id evt query.nowPrecommit := by
  obtain ⟨hinv, -, hp, hpc, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  intro avv ast query ⟨hj, hjs, hok, hnret⟩
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have hj' : id < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnodes : ast.nodes[id]! = (st.nodes[id]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st id
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[id]! = some n := by
    rw [hnodes] at hjs
    cases h : st.nodes[id]! with
    | none => simp [h] at hjs
    | some n => exact ⟨n, rfl⟩
  have hnode :
      ast.nodes[id]!.get! = interpretNodeHelper n := by rw [hnodes, hn]; rfl
  refine ⟨?_, ?_⟩
  · intro u
    have h3len : (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
      show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes)).length = _
      rw [← AbstractProtocol3.nodes1_spec, AbstractProtocol2Sum.nodes2_length]
    have h3n : (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.pp := by
      show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))[id]! = _
      rw [getElem!_nodes1, getElem!_sumNodes2, hn]; rfl
    have hcr : ¬ n.second.pp.retired = true := by
      intro h
      rw [hnode] at hnret
      apply hnret
      simp only [interpretNodeHelper]
      exact decide_eq_true (show RetiredAt n from Or.inr (Or.inl h))
    have hnsm := AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (AbstractRelayedVote.queryValid_sendable_old hp
        ⟨hok'.2.1, fun ⟨_, _, h⟩ => hcr (by rw [h3n] at h; exact h)⟩
        (HotStuffRoundAPI.checkViewProof u))
    have h3send : AbstractRelayedVote.computeSend
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes =
        computePrepareSend st.nodes := computeSend_nodes2 st.nodes
    simp only [h3len, h3n, h3send, Option.isSome_some, Option.get!_some,
        true_and, hj'] at hnsm
    have hacs : AbstractHotStuffRound.computePrepareSend ast.nodes =
        computePrepareSend st.nodes := computePrepareSend_interpret codec st
    show AbstractHotStuffRound.NowPhaseOkAt _ _ _ _ _ _ _ _ _
      (HotStuffRoundImplementation.nowPrepare
        qy.second.pp.nowSendableMessage (HotStuffRoundAPI.checkViewProof u))
    unfold AbstractHotStuffRound.NowPhaseOkAt
      HotStuffRoundImplementation.nowPrepare
    generalize hm :
        qy.second.pp.nowSendableMessage (HotStuffRoundAPI.checkViewProof u) =
        m at hnsm
    obtain ⟨hiff, hval⟩ := hnsm
    refine ⟨fun ⟨_, hpr⟩ => ?_, ?_⟩
    ·
      have hmS : m.isSome := by
        cases evt with
        | message msg sigs =>
          obtain ⟨-, -, -, hph⟩ := hpr
          have hph' : (match (avv codec).pphase
              (HotStuffRoundAPI.checkViewProof u) (interpretPrivate st) id msg
                sigs with
            | .commit _ val =>
              val = (AbstractHotStuffRound.computePrepareSend ast.nodes).get!
            | .noop => False) := hph
          have hnn : interpretPreparePhase codec (applyCodec pcall0 codec)
              (HotStuffRoundAPI.checkViewProof u) (interpretPrivate st) id
                msg sigs ≠ .noop := by
            intro hn
            have hn' : (avv codec).pphase (HotStuffRoundAPI.checkViewProof u)
                (interpretPrivate st) id msg sigs = .noop := hn
            rw [hn'] at hph'
            exact hph'
          obtain ⟨-, hacc⟩ :=
            interpretPreparePhase_inv codec _ _ st id msg sigs hnn
          rw [hn] at hacc
          exact hiff.2 hacc
        | _ => exact hpr.elim
      cases m with
      | none => exact absurd hmS (by simp)
      | some x => rfl
    cases m with
    | none => simp
    | some x =>
      obtain ⟨xv, xp, xc⟩ := x
      intro _
      have hacc := hiff.1 rfl
      obtain ⟨e1, -, e3, e4⟩ := hval rfl
      simp only [Option.get!_some] at e1 e3 e4
      have hcs : (computePrepareSend st.nodes).isSome := by
        cases evt with
        | message msg sigs =>
          rcases hacc with h | h
          · exact h.1
          · exact h.1
        | _ => exact hacc.elim
      have hp : (AbstractHotStuffRound.computePrepareSend ast.nodes).isSome →
          ast.extra.send.isSome ∧
          (AbstractHotStuffRound.computePrepareSend ast.nodes).get! =
            ast.extra.send.get!.1 :=
        prepare_send_is_proposal codec st hok'
      rw [hacs] at hp
      obtain ⟨hs, heq⟩ := hp hcs
      simp only [Option.get!_some]
      refine ⟨hs, by rw [e1, heq]; rfl, ?_, ?_, ?_⟩
      · rw [hacs, e1]; exact (Option.some_get! _ hcs).symm
      · show xc.view = st.extra.first.params.view
        rw [hinv.1]; exact e3
      · show (pcall0.second.pp _).certx _ xc = _
        rw [e1]; exact e4
  · unfold AbstractHotStuffRound.NowPhaseOk
      AbstractHotStuffRound.NowPrecommitSound
    rw [← forall_and]
    intro u
    have h3len : (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
      show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes)).length = _
      rw [← AbstractProtocol3.nodes2_spec, AbstractProtocol2Sum.nodes2_length]
    have h3n : (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.p := by
      show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))[id]! = _
      rw [getElem!_nodes2, getElem!_sumNodes2, hn]; rfl
    have hcr : ¬ n.second.p.retired = true := by
      intro h
      rw [hnode] at hnret
      apply hnret
      simp only [interpretNodeHelper]
      exact decide_eq_true (show RetiredAt n from Or.inr (Or.inr (Or.inl h)))
    have hnsm := AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (AbstractRelayedVote.queryValid_sendable_old hpc
        ⟨hok'.2.2.1, fun ⟨_, _, h⟩ => hcr (by rw [h3n] at h; exact h)⟩
        (HotStuffRoundAPI.checkViewProof u))
    have h3send : AbstractRelayedVote.computeSend
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes =
        computePrecommitSend st.nodes := computeSend_nodes3 st.nodes
    simp only [h3len, h3n, h3send, Option.isSome_some, Option.get!_some,
        true_and, hj'] at hnsm
    have hacs : AbstractHotStuffRound.computePrecommitSend ast.nodes =
        computePrecommitSend st.nodes := computePrecommitSend_interpret codec st
    refine ⟨?_, ?_⟩
    swap
    ·
      show AbstractHotStuffRound.NowPrecommitSoundAt _ _ _ _ _ _ _ _ _
        (HotStuffRoundImplementation.nowPrepare
          qy.second.p.nowSendableMessage (HotStuffRoundAPI.checkViewProof u))
      unfold AbstractHotStuffRound.NowPrecommitSoundAt
        HotStuffRoundImplementation.nowPrepare
      generalize hm :
          qy.second.p.nowSendableMessage (HotStuffRoundAPI.checkViewProof u) =
          m at hnsm
      obtain ⟨hiff, -⟩ := hnsm
      intro hS
      have hmS : m.isSome := by cases m <;> simp_all
      have hacc := hiff.1 hmS
      cases evt with
      | message msg sigs =>
        have hA : AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
              (HotStuffRoundAPI.checkViewProof u)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv (computePrecommitSend st.nodes)
              st.nodes.length st.nodes[id]!.get!.second.p id msg sigs ∨
            AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
              (HotStuffRoundAPI.checkViewProof u)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv (computePrecommitSend st.nodes)
              st.nodes.length st.nodes[id]!.get!.second.p id msg sigs := by
          rw [hn]; exact hacc
        have hd : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
          rw [hn]; exact ⟨hj', rfl⟩
        have hdec1 : ((codecPC codec).dec msg).isSome := by
          rcases hA with h | h
          · exact h.2.1.2.1
          · exact h.2.1.1
        obtain ⟨m3, hdec⟩ := decode3_precommit codec msg hdec1
        have hrecv : n.second.p.recv = none := by
          rcases hA with h | h
          · have h' := h.2.2.2.1
            rw [hn] at h'
            exact Option.isNone_iff_eq_none.mp h'
          · have h' := h.2.2.1
            rw [hn] at h'
            exact Option.isNone_iff_eq_none.mp h'
        refine ⟨⟨by simp [hdec], ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hacs]; rcases hA with h | h <;> exact h.1
        · rw [hnode]; simp [interpretNodeHelper, hrecv]
        · rw [hacs]
          show (match interpretPrecommitPhase codec (applyCodec pcall0 codec)
              (HotStuffRoundAPI.checkViewProof u) (interpretPrivate st) id msg
                sigs with
            | .commit _ val => val = (computePrecommitSend st.nodes).get!
            | .noop => False)
          by_cases hA1 : AbstractRelayedVote.AcceptCertificateHelper
              (codecPC codec) (HotStuffRoundAPI.checkViewProof u)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv (computePrecommitSend st.nodes)
              st.nodes.length st.nodes[id]!.get!.second.p id msg sigs
          · rw [interpretPrecommitPhase_vote codec _ _ st id msg sigs hd hA1]
            exact hA1.2.2.2.2.2
          · rw [interpretPrecommitPhase_relayed codec _ _ st id msg sigs hd hA1
              (hA.resolve_left hA1)]
        · intro stopped
          apply qn_nextMessageViewProof_isSome _ _ _ _ _ _ _ _ _
            (by simp [hdec])
          simp only [AbstractHotStuffRound.proxy]
          rw [hnode]
          cases hv : n.second.p.vproof with
          | some pf =>
            left
            show n.second.p.vproof.isSome = true
            rw [hv]; rfl
          | none =>
            right
            have h0 : st.nodes[id]!.get!.second.p.vproof = none := by
              rw [hn]; exact hv
            have hB := hA.resolve_left (fun h => by
              have h' := h.2.2.1
              rw [h0] at h'
              cases h')
            have hcm := hB.2.1
            have hx : AbstractRelayedVote.DecodeExclusive
                (pcall0.second.p (codecPC codec)) := by
              have h := hpc
              unfold AbstractRelayedVote.QueryValidHelper at h
              repeat (first | exact h.1 | replace h := h.2)
            have hmp := qn_messageProof_cert (applyCodec pcall0 codec).second.p
              hx msg sigs hcm.2.1
            have hu : (u ((applyCodec pcall0 codec).second.p.decodeCert
                msg sigs).get!.2.2.get! ()).isSome := by
              rcases hcm.2.2.2.2.1 with h | h
              · rw [h0] at h; cases h
              · exact h.2
            have hvp := qn_vph_precommit codec (applyCodec pcall0 codec) u st id
              msg sigs m3 hd h0 hdec
            rw [if_pos (show EntersView (codecPC codec)
              (HotStuffRoundAPI.checkViewProof u)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv st.nodes.length
              st.nodes[id]!.get!.second.p id msg sigs from
                ⟨by rw [h0]; rfl, Or.inr hcm⟩), hmp] at hvp
            show (interpretViewProofHelper codec (applyCodec pcall0 codec) u
                (interpretPrivate st) id msg sigs).isSome = true ∧
              (u (interpretViewProofHelper codec (applyCodec pcall0 codec) u
                (interpretPrivate st) id msg sigs).get! ()).isSome = true
            rw [hvp]
            exact ⟨rfl, hu⟩
        ·
          have hnc : AbstractRelayedVote.NewCertificateValid (codecPC codec)
              (pcall0.second.p (codecPC codec))
              (AbstractProtocol3.state2
                (AbstractProtocol2Sum.state2 st)).extra.params.view
              (AbstractProtocol3.state2
                (AbstractProtocol2Sum.state2 st)).extra.priv := by
            have h := hpc
            unfold AbstractRelayedVote.QueryValidHelper at h
            repeat (first | exact h.1 | replace h := h.2)
          rw [hacs]
          unfold AbstractHotStuffRound.phaseCert
          by_cases hA1 : AbstractRelayedVote.AcceptCertificateHelper
              (codecPC codec) (HotStuffRoundAPI.checkViewProof u)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv (computePrecommitSend st.nodes)
              st.nodes.length st.nodes[id]!.get!.second.p id msg sigs
          · have e : (avv codec).pcphase (HotStuffRoundAPI.checkViewProof u)
                (AbstractHotStuffRound.proxy u (avv codec) crypto ast
                  ast.nodes[id]!.get!).extra.priv id msg sigs = _ :=
              interpretPrecommitPhase_vote codec _ _ st id msg sigs hd hA1
            simp only [e]
            have h := hnc id msg sigs hA1.2.1.2.2.2.1 hA1.2.2.2.2.1
            show (applyCodec pcall0 codec).second.p.certx st.extra.second.p.priv _
              = _
            convert h using 3
            all_goals first | rfl | exact hA1.2.2.2.2.2.symm | exact hinv.2.1
          · have e : (avv codec).pcphase (HotStuffRoundAPI.checkViewProof u)
                (AbstractHotStuffRound.proxy u (avv codec) crypto ast
                  ast.nodes[id]!.get!).extra.priv id msg sigs = _ :=
              interpretPrecommitPhase_relayed codec _ _ st id msg sigs hd hA1
                (hA.resolve_left hA1)
            simp only [e]
            have h := (hA.resolve_left hA1).2.2.2
            show (applyCodec pcall0 codec).second.p.certx st.extra.second.p.priv _
              = _
            convert h using 3
            all_goals first | rfl | exact hinv.2.1
      | _ => exact hacc.elim
    show AbstractHotStuffRound.NowPhaseOkAt _ _ _ _ _ _ _ _ _
      (HotStuffRoundImplementation.nowPrepare
        qy.second.p.nowSendableMessage (HotStuffRoundAPI.checkViewProof u))
    unfold AbstractHotStuffRound.NowPhaseOkAt
      HotStuffRoundImplementation.nowPrepare
    generalize hm :
        qy.second.p.nowSendableMessage (HotStuffRoundAPI.checkViewProof u) =
        m at hnsm
    obtain ⟨hiff, hval⟩ := hnsm
    refine ⟨fun ⟨_, hpr⟩ => ?_, ?_⟩
    ·
      have hmS : m.isSome := by
        cases evt with
        | message msg sigs =>
          obtain ⟨-, -, -, hph⟩ := hpr
          have hph' : (match (avv codec).pcphase
              (HotStuffRoundAPI.checkViewProof u) (interpretPrivate st) id msg
                sigs with
            | .commit _ val =>
              val = (AbstractHotStuffRound.computePrecommitSend ast.nodes).get!
            | .noop => False) := hph
          have hnn : interpretPrecommitPhase codec (applyCodec pcall0 codec)
              (HotStuffRoundAPI.checkViewProof u) (interpretPrivate st) id
                msg sigs ≠ .noop := by
            intro hn
            have hn' : (avv codec).pcphase (HotStuffRoundAPI.checkViewProof u)
                (interpretPrivate st) id msg sigs = .noop := hn
            rw [hn'] at hph'
            exact hph'
          obtain ⟨-, hacc⟩ :=
            interpretPrecommitPhase_inv codec _ _ st id msg sigs hnn
          rw [hn] at hacc
          exact hiff.2 hacc
        | _ => exact hpr.elim
      cases m with
      | none => exact absurd hmS (by simp)
      | some x => rfl
    cases m with
    | none => simp
    | some x =>
      obtain ⟨xv, xp, xc⟩ := x
      intro _
      have hacc := hiff.1 rfl
      obtain ⟨e1, -, e3, e4⟩ := hval rfl
      simp only [Option.get!_some] at e1 e3 e4
      have hcs : (computePrecommitSend st.nodes).isSome := by
        cases evt with
        | message msg sigs =>
          rcases hacc with h | h
          · exact h.1
          · exact h.1
        | _ => exact hacc.elim
      have hp : (AbstractHotStuffRound.computePrecommitSend ast.nodes).isSome →
          ast.extra.send.isSome ∧
          (AbstractHotStuffRound.computePrecommitSend ast.nodes).get! =
            ast.extra.send.get!.1 :=
        precommit_send_is_proposal codec st hok'
      rw [hacs] at hp
      obtain ⟨hs, heq⟩ := hp hcs
      simp only [Option.get!_some]
      refine ⟨hs, by rw [e1, heq]; rfl, ?_, ?_, ?_⟩
      · rw [hacs, e1]; exact (Option.some_get! _ hcs).symm
      · show xc.view = st.extra.first.params.view
        rw [hinv.2.1]; exact e3
      · show (pcall0.second.p _).certx _ xc = _
        rw [e1]; exact e4

theorem queryValid_certificates_are_proposals
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    ast.extra.ctxok →
        AbstractHotStuffRound.CommitCertificatesAreProposals ast := by
  intro ast hok nid
  refine (AbstractHotStuffRound.commitCertificateIsProposalAt_iff _ _).2 ?_
  rintro ⟨hj, hjs, hjc⟩
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have hacs : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  have hp : (AbstractHotStuffRound.computeCommitSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computeCommitSend ast.nodes).get! =
        ast.extra.send.get!.1 :=
    commit_send_is_proposal codec st hok'
  rw [hacs] at hp
  have hj' : nid < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnode : ast.nodes[nid]! = (st.nodes[nid]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st nid
  rw [hnode] at hjs hjc ⊢
  cases hn : st.nodes[nid]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hctx := (hok'.2.2.2.2.1 nid ⟨hj', by simp [hn]⟩).2.2.1
    simp only [hn, Option.get!_some] at hctx
    obtain ⟨hcs, hceq⟩ := hctx hjc
    obtain ⟨hs, heq⟩ := hp hcs
    exact ⟨hs, by rw [← hceq, heq]⟩

theorem queryValid_prepare_certificates_are_proposals
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    ast.extra.ctxok →
        AbstractHotStuffRound.PrepareCertificatesAreProposals ast := by
  intro ast hok nid
  refine (AbstractHotStuffRound.prepareCertificateIsProposalAt_iff _ _).2 ?_
  rintro ⟨hj, hjs, hjc⟩
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have hacs : AbstractHotStuffRound.computePrepareSend ast.nodes =
      computePrepareSend st.nodes := computePrepareSend_interpret codec st
  have hp : (AbstractHotStuffRound.computePrepareSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computePrepareSend ast.nodes).get! =
        ast.extra.send.get!.1 :=
    prepare_send_is_proposal codec st hok'
  rw [hacs] at hp
  have hj' : nid < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnode : ast.nodes[nid]! = (st.nodes[nid]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st nid
  rw [hnode] at hjs hjc ⊢
  cases hn : st.nodes[nid]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.second.pp.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    simp only [hr, ↓reduceIte, Option.get!_some]
    have hni := hok'.1.1 nid ⟨hj', by simp [hn]⟩
    simp only [hn, Option.get!_some] at hni
    obtain ⟨hcs, hceq⟩ := hni.2.2.2.2.2.2.1 hr
    obtain ⟨hs, heq⟩ := hp hcs
    exact ⟨hs, by rw [← hceq, heq]⟩

theorem queryValid_precommit_certificates_are_proposals
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    ast.extra.ctxok →
        AbstractHotStuffRound.PrecommitCertificatesAreProposals ast := by
  intro ast hok nid
  refine (AbstractHotStuffRound.precommitCertificateIsProposalAt_iff _ _).2 ?_
  rintro ⟨hj, hjs, hjc⟩
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have hacs : AbstractHotStuffRound.computePrecommitSend ast.nodes =
      computePrecommitSend st.nodes := computePrecommitSend_interpret codec st
  have hp : (AbstractHotStuffRound.computePrecommitSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computePrecommitSend ast.nodes).get! =
        ast.extra.send.get!.1 :=
    precommit_send_is_proposal codec st hok'
  rw [hacs] at hp
  have hj' : nid < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnode : ast.nodes[nid]! = (st.nodes[nid]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st nid
  rw [hnode] at hjs hjc ⊢
  cases hn : st.nodes[nid]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.second.p.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    simp only [hr, ↓reduceIte, Option.get!_some]
    have hctx := (hok'.2.2.2.2.1 nid ⟨hj', by simp [hn]⟩).2.1
    simp only [hn, Option.get!_some] at hctx
    obtain ⟨hcs, hceq⟩ := hctx hr
    obtain ⟨hs, heq⟩ := hp hcs
    exact ⟨hs, by rw [← hceq, heq]⟩

theorem queryValid_phase_commit {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧ ast.extra.ctxok →
      AbstractHotStuffRound.PhaseCommitAccepted (avv codec) crypto
        codec ast id evt ast.nodes[id]!.get! := by
  obtain ⟨-, -, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hdx := hc.2.2.2.2.2.2.2.2.2.2.2.1
  intro avv ast ⟨hj, hjs, hok⟩ u
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have hj' : id < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnodes : ast.nodes[id]! = (st.nodes[id]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st id
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[id]! = some n := by
    rw [hnodes] at hjs
    cases h : st.nodes[id]! with
    | none => simp [h] at hjs
    | some n => exact ⟨n, rfl⟩
  have hnode :
      ast.nodes[id]!.get! = interpretNodeHelper n := by rw [hnodes, hn]; rfl
  have hacs : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  have hlen : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hpriv : ast.extra.priv = interpretPrivate st := rfl
  have hcrt :=
    commitReceiveTransitionOk_iff pcall0 codec u st hok'.2.2.2.2.1 hdx id
    n hj' hn evt
  dsimp only [AbstractHotStuffRound.proxy]
  simp only [AbstractHotStuffRound.summarize, hacs, hlen, hpriv, hnode]
  have hcrt' :
      AbstractHotStuffRound.CommitReceiveTransitionOk codec u (avv codec)
      (computeCommitSend st.nodes) st.nodes.length (interpretPrivate st)
        (interpretNodeHelper n)
      id evt ↔ _ := hcrt
  rw [hcrt']
  cases evt with
  | message msg sigs =>
    intro hph
    simp only [avv, interpretPrivateCall, interpretPhase, interpretPhaseHelper]
        at hph
    have hcond : id < (interpretPrivate st).nodes.length ∧
        (interpretPrivate st).nodes[id]!.isSome :=
          ⟨hj', by simp [interpretPrivate, hn]⟩
    have hnode' : (interpretPrivate st).nodes[id]!.get! =
        n := by simp [interpretPrivate, hn]
    simp only [hcond, and_self, ↓reduceIte, hnode'] at hph
    split_ifs at hph with ha hr
    · exact Or.inl ha
    · exact Or.inr hr
    · exact hph.elim
  | _ => intro h; exact h.elim

theorem queryValid_currentLeader {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CurrentLeaderOk ast (query.currentLeader ()) := by
  obtain ⟨-, hpp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  intro ast query
  have h : _root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st) =
      qy.first.currentLeader () := hpp.2.1
  show AbstractHotStuffRound.leader ast.extra.params ast.nodes.length =
    qy.first.currentLeader ()
  rw [← h]
  unfold _root_.AbstractPreprepare.leader AbstractHotStuffRound.leader
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec, interpretExtraState,
    AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1_length]

theorem queryValid_get_prepare_certificate
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    (¬ (id < ast.nodes.length ∧ ast.nodes[id]!.isSome) →
      (query.getPrepareCertificate ()).isNone) ∧
    (id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      let pcert := ast.nodes[id]!.get!.pcert
      query.getPrepareCertificate () =
        (if pcert.isSome then some (pcert.get!.1, pcert.get!.2.1) else none)) :=
          by
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨-, -, hnone, hsome, -⟩ := hp
  replace hnone := AbstractRelayedVote.not_exists_honest_old hnone
  replace hsome := (forall_honestNode_iff_get! _ _ _).1 hsome
  simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
    ← AbstractProtocol3.nodes1_spec, AbstractProtocol2Sum.nodes2_length,
    getElem!_nodes1, getElem!_sumNodes2, Option.isSome_map] at hnone hsome
  simp only [ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes, Option.isSome_map,
      HotStuffRoundImplementation.interface]
  refine ⟨fun h => (hnone h).1, fun h => ?_⟩
  rw [(hsome h).1]
  cases hn : st.nodes[id]! with
  | none => simp [hn] at h
  | some n =>
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
    clear hsome hnone
    by_cases hr : n.second.pp.recv.isSome
    · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hr
      simp [hr']
    · simp only [Option.not_isSome_iff_eq_none] at hr
      simp [hr]

theorem queryValid_get_precommit_certificate
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    (¬ (id < ast.nodes.length ∧ ast.nodes[id]!.isSome) →
      (query.getPrecommitCertificate ()).isNone) ∧
    (id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      let pccert := ast.nodes[id]!.get!.pccert
      query.getPrecommitCertificate () =
        (if pccert.isSome then some (pccert.get!.1, pccert.get!.2.1)
         else none)) := by
  obtain ⟨-, -, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨-, -, hnone, hsome, -⟩ := hp
  replace hnone := AbstractRelayedVote.not_exists_honest_old hnone
  replace hsome := (forall_honestNode_iff_get! _ _ _).1 hsome
  simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
    ← AbstractProtocol3.nodes2_spec, AbstractProtocol2Sum.nodes2_length,
    getElem!_nodes2, getElem!_sumNodes2, Option.isSome_map] at hnone hsome
  simp only [ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes, Option.isSome_map,
      HotStuffRoundImplementation.interface]
  refine ⟨fun h => (hnone h).1, fun h => ?_⟩
  rw [(hsome h).1]
  cases hn : st.nodes[id]! with
  | none => simp [hn] at h
  | some n =>
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
    clear hsome hnone
    by_cases hr : n.second.p.recv.isSome
    · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hr
      simp [hr']
    · simp only [Option.not_isSome_iff_eq_none] at hr
      simp [hr]

theorem queryValid_prepare_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let send := AbstractRelayedVote.computeSend
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))
    send = computePrepareSend st.nodes ∧
    (InterpretContextOk st ∧ send.isSome → send =
        (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none)) :=
        by
  intro ast send
  have hsend : send = computePrepareSend st.nodes := computeSend_nodes2 st.nodes
  refine ⟨hsend, fun ⟨hok, hs⟩ => ?_⟩
  rw [hsend] at hs ⊢
  have hacs : AbstractHotStuffRound.computePrepareSend ast.nodes =
      computePrepareSend st.nodes := computePrepareSend_interpret codec st
  have hp : (AbstractHotStuffRound.computePrepareSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computePrepareSend ast.nodes).get! =
        ast.extra.send.get!.1 :=
    prepare_send_is_proposal codec st hok
  rw [hacs] at hp
  obtain ⟨hs1, heq⟩ := hp hs
  simp only [hs1, ↓reduceIte, ← heq]
  exact (Option.some_get! _ hs).symm

theorem queryValid_checkPrepareCertificateSecure
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateSecure ast.extra
      query.checkPrepareCertificate
      (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none) := by
  have hps :=
      queryValid_prepare_send pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨hinv, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hp.2.2.2.2.2.1
  intro avv ast query cert hcert
  have hc := hsec cert hcert
  refine ⟨?_, fun hok => ?_⟩
  · simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.1]; exact hc.1
  · have hok' : InterpretContextOk st := by
      simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
          using hok
    have h2 := hc.2 hok'.2.1
    show qy.second.pp.checkCertificate cert () = _
    rw [h2]
    have hc' : (qy.second.pp.checkCertificate cert ()).isSome := hcert
    exact hps.2 ⟨hok', by rw [h2] at hc'; exact hc'⟩

theorem queryValid_checkPrepareCertificateVoted
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateVoted ast.extra
      query.checkPrepareCertificate
      (AbstractHotStuffRound.computePrepareSend ast.nodes) := by
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hp.2.2.2.2.2.1
  intro ast query cert hcert hok
  have hok' : InterpretContextOk st := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
        using hok
  have h2 := (hsec cert hcert).2 hok'.2.1
  show _ = qy.second.pp.checkCertificate cert ()
  rw [h2]
  have hacs : AbstractHotStuffRound.computePrepareSend ast.nodes =
      computePrepareSend st.nodes := computePrepareSend_interpret codec st
  rw [hacs]
  exact (computeSend_nodes2 st.nodes).symm

theorem queryValid_checkPrecommitCertificateSecure
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrecommitCertificateSecure ast.extra
      query.checkPrecommitCertificate
      (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none)
      (AbstractHotStuffRound.computePrecommitSend ast.nodes) := by
  obtain ⟨hinv, -, -, hpc, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hpc.2.2.2.2.2.1
  intro ast query cert hcert
  have hc := hsec cert hcert
  have hacs : AbstractHotStuffRound.computePrecommitSend ast.nodes =
      computePrecommitSend st.nodes := computePrecommitSend_interpret codec st
  refine ⟨?_, fun hok => ?_⟩
  · simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.2.1]; exact hc.1
  · have hok' : InterpretContextOk st := by
      simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
          using hok
    have h2 : qy.second.p.checkCertificate cert () =
        computePrecommitSend st.nodes :=
      (hc.2 hok'.2.2.1).trans (computeSend_nodes3 st.nodes)
    show qy.second.p.checkCertificate cert () = _ ∧
      _ = qy.second.p.checkCertificate cert ()
    rw [h2, hacs]
    refine ⟨?_, rfl⟩
    have hcs : (computePrecommitSend st.nodes).isSome := by
      rw [← h2]; exact hcert
    have hp : (AbstractHotStuffRound.computePrecommitSend ast.nodes).isSome →
        ast.extra.send.isSome ∧
        (AbstractHotStuffRound.computePrecommitSend ast.nodes).get! =
          ast.extra.send.get!.1 :=
      precommit_send_is_proposal codec st hok'
    rw [hacs] at hp
    obtain ⟨hs, heq⟩ := hp hcs
    simp only [hs, ↓reduceIte, ← heq]
    exact (Option.some_get! _ hcs).symm

theorem queryValid_checkCommitCertificateSecure
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckCommitCertificateSecure ast.extra
      query.checkCommitCertificate
      (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none)
      (AbstractHotStuffRound.computeCommitSend ast.nodes) := by
  obtain ⟨hinv, -, -, -, hc3⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hc3.2.2.2.2.2.1
  intro ast query cert hcert
  have hc := hsec cert hcert
  have hacs : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  refine ⟨?_, fun hok => ?_⟩
  · simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.2.2.1]; exact hc.1
  · have hok' : InterpretContextOk st := by
      simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
          using hok
    have h2 : qy.second.c.checkCertificate cert () =
        computeCommitSend st.nodes :=
      (hc.2 hok'.2.2.2.1).trans (computeSend_nodes4 st.nodes)
    show qy.second.c.checkCertificate cert () = _ ∧
      _ = qy.second.c.checkCertificate cert ()
    rw [h2, hacs]
    refine ⟨?_, rfl⟩
    have hcs : (computeCommitSend st.nodes).isSome := by rw [← h2]; exact hcert
    have hp : (AbstractHotStuffRound.computeCommitSend ast.nodes).isSome →
        ast.extra.send.isSome ∧
        (AbstractHotStuffRound.computeCommitSend ast.nodes).get! =
          ast.extra.send.get!.1 :=
      commit_send_is_proposal codec st hok'
    rw [hacs] at hp
    obtain ⟨hs, heq⟩ := hp hcs
    simp only [hs, ↓reduceIte, ← heq]
    exact (Option.some_get! _ hcs).symm

theorem queryValid_checkAnyCertificate {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckAnyCertificateOk query := by
  intro query cert
  show HotStuffRoundImplementation.anyPhase _ _ _ cert () = _
  unfold HotStuffRoundImplementation.anyPhase AbstractHotStuffRound.firstSome
  rfl

theorem queryValid_checkPrepareCertificateCorrect
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateCorrect
        (avv codec).certx ast := by
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hcor :=
      (AbstractRelayedVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  intro avv ast
  refine (AbstractHotStuffRound.checkPrepareCertificateCorrect_iff _ _).2 ?_
  intro j ⟨hj, hjs, hjc⟩
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[j]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.second.pp.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    have hlen : j < (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes)).length := by
      rw [← AbstractProtocol3.nodes1_spec, AbstractProtocol2Sum.nodes2_length]
      exact hj
    have h2 :
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes[j]! =
        some n.second.pp := by
      show (AbstractProtocol3.nodes1
          (AbstractProtocol2Sum.nodes2 st.nodes))[j]! = _
      rw [getElem!_nodes1, getElem!_sumNodes2, hn]; rfl
    have := hcor j ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hr⟩
    simp only [h2, Option.get!_some] at this
    simp only [hr, ite_true, Option.get!_some]
    exact this

theorem queryValid_checkPrecommitCertificateCorrect
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    AbstractHotStuffRound.CheckPrecommitCertificateCorrect
        (avv codec).pccertx ast := by
  obtain ⟨-, -, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hcor :=
      (AbstractRelayedVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  intro avv ast
  refine (AbstractHotStuffRound.checkPrecommitCertificateCorrect_iff _ _).2 ?_
  intro j ⟨hj, hjs, hjc⟩
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[j]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.second.p.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    have hlen : j < (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes)).length := by
      rw [← AbstractProtocol3.nodes2_spec, AbstractProtocol2Sum.nodes2_length]
      exact hj
    have h2 :
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes[j]! =
        some n.second.p := by
      show (AbstractProtocol3.nodes2
          (AbstractProtocol2Sum.nodes2 st.nodes))[j]! = _
      rw [getElem!_nodes2, getElem!_sumNodes2, hn]; rfl
    have := hcor j ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hr⟩
    simp only [h2, Option.get!_some] at this
    simp only [hr, ite_true, Option.get!_some]
    exact this

theorem queryValid_checkCommitCertificateCorrect
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    AbstractHotStuffRound.CheckCommitCertificateCorrect
        (avv codec).ccertx ast := by
  obtain ⟨-, -, -, -, hp⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hcor :=
      (AbstractRelayedVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  intro avv ast
  refine (AbstractHotStuffRound.checkCommitCertificateCorrect_iff _ _).2 ?_
  intro j ⟨hj, hjs, hjc⟩
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[j]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hlen : j < (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 st.nodes)).length := by
      rw [← AbstractProtocol3.nodes3_spec, AbstractProtocol2Sum.nodes2_length]
      exact hj
    have h2 :
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)).nodes[j]! =
        some n.second.c := by
      show (AbstractProtocol3.nodes3
          (AbstractProtocol2Sum.nodes2 st.nodes))[j]! = _
      rw [getElem!_nodes3, getElem!_sumNodes2, hn]; rfl
    have := hcor j ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hjc⟩
    simp only [h2, Option.get!_some] at this
    exact this

theorem queryValid_checkPrepareCertificateLocalizes
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateLocalizes ast.extra.priv
      query.checkPrepareCertificate (avv codec).certx := by
  obtain ⟨-, -, hp, -, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  exact hp.2.2.2.2.2.2.2.1

theorem queryValid_check_precommit_certificate_localizes
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateLocalizes ast.extra.priv
      query.checkPrecommitCertificate (avv codec).pccertx := by
  obtain ⟨-, -, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  exact hp.2.2.2.2.2.2.2.1

theorem queryValid_check_commit_certificate_localizes
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateLocalizes ast.extra.priv
      query.checkCommitCertificate (avv codec).ccertx := by
  obtain ⟨-, -, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  exact hc.2.2.2.2.2.2.2.1

theorem acceptVoteHelper_codec2_iff {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractRelayedVote.AcceptVoteHelper (codecP codec) pf
        vv params priv size node id msg sigs ↔
      (match codec.dec msg with
        | some (.second (.preprepare _)) => true | _ => false) = true ∧
      AbstractRelayedVote.AcceptVoteHelper codec pf vv params priv size node
        id msg sigs := by
  unfold AbstractRelayedVote.AcceptVoteHelper
  have hd : ((codecP codec).dec msg).isSome = (match codec.dec msg with
      | some (.second (.preprepare _)) => true | _ => false) := by
    show (AbstractProtocol3.decode1 (SumCodec2.decode2 codec.dec) msg).isSome
      = _
    unfold AbstractProtocol3.decode1 SumCodec2.decode2
    rcases codec.dec msg with _ | (m | (m | m | m)) <;> rfl
  rw [hd]
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem acceptVoteHelper_codec3_iff {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractRelayedVote.AcceptVoteHelper (codecPC codec) pf
        vv params priv size node id msg sigs ↔
      (match codec.dec msg with
        | some (.second (.prepare _)) => true | _ => false) = true ∧
      AbstractRelayedVote.AcceptVoteHelper codec pf vv params priv size node
        id msg sigs := by
  unfold AbstractRelayedVote.AcceptVoteHelper
  have hd : ((codecPC codec).dec msg).isSome = (match codec.dec msg with
      | some (.second (.prepare _)) => true | _ => false) := by
    show (AbstractProtocol3.decode2 (SumCodec2.decode2 codec.dec) msg).isSome
      = _
    unfold AbstractProtocol3.decode2 SumCodec2.decode2
    rcases codec.dec msg with _ | (m | (m | m | m)) <;> rfl
  rw [hd]
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem acceptVoteHelper_codec4_iff {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractRelayedVote.AcceptVoteHelper (codecC codec) pf
        vv params priv size node id msg sigs ↔
      (match codec.dec msg with
        | some (.second (.commit _)) => true | _ => false) = true ∧
      AbstractRelayedVote.AcceptVoteHelper codec pf vv params priv size node
        id msg sigs := by
  unfold AbstractRelayedVote.AcceptVoteHelper
  have hd : ((codecC codec).dec msg).isSome = (match codec.dec msg with
      | some (.second (.commit _)) => true | _ => false) := by
    show (AbstractProtocol3.decode3 (SumCodec2.decode2 codec.dec) msg).isSome
      = _
    unfold AbstractProtocol3.decode3 SumCodec2.decode2
    rcases codec.dec msg with _ | (m | (m | m | m)) <;> rfl
  rw [hd]
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem acceptCertificateMessageHelper_codec2_iff {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractRelayedVote.AcceptCertificateMessageHelper (codecP codec) pf
        vv params priv size node id msg sigs ↔
      (match codec.dec msg with
        | some (.second (.preprepare _)) => true | _ => false) = true ∧
      AbstractRelayedVote.AcceptCertificateMessageHelper codec pf vv params
        priv size node id msg sigs := by
  unfold AbstractRelayedVote.AcceptCertificateMessageHelper
  have hd : ((codecP codec).dec msg).isSome = (match codec.dec msg with
      | some (.second (.preprepare _)) => true | _ => false) := by
    show (AbstractProtocol3.decode1 (SumCodec2.decode2 codec.dec) msg).isSome
      = _
    unfold AbstractProtocol3.decode1 SumCodec2.decode2
    rcases codec.dec msg with _ | (m | (m | m | m)) <;> rfl
  rw [hd]
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem acceptCertificateMessageHelper_codec3_iff {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractRelayedVote.AcceptCertificateMessageHelper (codecPC codec) pf
        vv params priv size node id msg sigs ↔
      (match codec.dec msg with
        | some (.second (.prepare _)) => true | _ => false) = true ∧
      AbstractRelayedVote.AcceptCertificateMessageHelper codec pf vv params
        priv size node id msg sigs := by
  unfold AbstractRelayedVote.AcceptCertificateMessageHelper
  have hd : ((codecPC codec).dec msg).isSome = (match codec.dec msg with
      | some (.second (.prepare _)) => true | _ => false) := by
    show (AbstractProtocol3.decode2 (SumCodec2.decode2 codec.dec) msg).isSome
      = _
    unfold AbstractProtocol3.decode2 SumCodec2.decode2
    rcases codec.dec msg with _ | (m | (m | m | m)) <;> rfl
  rw [hd]
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem acceptCertificateMessageHelper_codec4_iff {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractRelayedVote.AcceptCertificateMessageHelper (codecC codec) pf
        vv params priv size node id msg sigs ↔
      (match codec.dec msg with
        | some (.second (.commit _)) => true | _ => false) = true ∧
      AbstractRelayedVote.AcceptCertificateMessageHelper codec pf vv params
        priv size node id msg sigs := by
  unfold AbstractRelayedVote.AcceptCertificateMessageHelper
  have hd : ((codecC codec).dec msg).isSome = (match codec.dec msg with
      | some (.second (.commit _)) => true | _ => false) := by
    show (AbstractProtocol3.decode3 (SumCodec2.decode2 codec.dec) msg).isSome
      = _
    unfold AbstractProtocol3.decode3 SumCodec2.decode2
    rcases codec.dec msg with _ | (m | (m | m | m)) <;> rfl
  rw [hd]
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem acceptMessage_codec1_decodes {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (u : PreprepareAPI.UnsealQ)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (lok : Bool) (node : _root_.AbstractPreprepare.Node) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
      priv ex lok node id (.message msg sigs)) : (codec.dec msg).isSome ∧
      (match codec.dec msg with | some (.first _) => true | _ => false) =
        true := by
  have h1 := h.1
  revert h1
  show (SumCodec2.decode1 codec.dec msg).isSome = true → _
  unfold SumCodec2.decode1
  rcases codec.dec msg with _ | (m | m) <;> simp

theorem queryValid_nowEnterView {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      AbstractHotStuffRound.NowEnterViewOk (avv codec) crypto
        codec ast id evt ast.nodes[id]!.get! query.nowEnterView := by
  obtain ⟨-, hpp, hp, hpc, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  intro avv ast query ⟨hj, hjs⟩ u cto
  have hj' : id < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnodes : ast.nodes[id]! = (st.nodes[id]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st id
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[id]! = some n := by
    rw [hnodes] at hjs
    cases h : st.nodes[id]! with
    | none => simp [h] at hjs
    | some n => exact ⟨n, rfl⟩
  have hnode :
      ast.nodes[id]!.get! = interpretNodeHelper n := by rw [hnodes, hn]; rfl
  have h1len : (AbstractProtocol2Sum.state1 st).nodes.length =
      st.nodes.length := AbstractProtocol2Sum.nodes1_length _
  have h2len : (AbstractProtocol3.state1
      (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
    show
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = _
    rw [← AbstractProtocol3.nodes1_spec, AbstractProtocol2Sum.nodes2_length]
  have h3len : (AbstractProtocol3.state2
      (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
    show
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = _
    rw [← AbstractProtocol3.nodes2_spec, AbstractProtocol2Sum.nodes2_length]
  have h4len : (AbstractProtocol3.state3
      (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
    show
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = _
    rw [← AbstractProtocol3.nodes3_spec, AbstractProtocol2Sum.nodes2_length]
  have h1n : (AbstractProtocol2Sum.state1 st).nodes[id]! = some n.first := by
    show (AbstractProtocol2Sum.nodes1 st.nodes)[id]! = _
    rw [getElem!_sumNodes1, hn]; rfl
  have h2n : (AbstractProtocol3.state1
      (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.pp := by
    show (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))[id]!
      = _
    rw [getElem!_nodes1, getElem!_sumNodes2, hn]; rfl
  have h3n : (AbstractProtocol3.state2
      (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.p := by
    show (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes))[id]!
      = _
    rw [getElem!_nodes2, getElem!_sumNodes2, hn]; rfl
  have h4n : (AbstractProtocol3.state3
      (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.c := by
    show (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))[id]!
      = _
    rw [getElem!_nodes3, getElem!_sumNodes2, hn]; rfl
  have hlok' : decide (LeaderOkC st) = decide
      (LeaderOkNodes (HotStuffRoundRestriction.leader st) st.nodes) := rfl
  have hP := AbstractRelayedVote.nowEnterViewOkAt_old.1 (hp.2.1 u)
  have hPC := AbstractRelayedVote.nowEnterViewOkAt_old.1 (hpc.2.1 u)
  have hC := AbstractRelayedVote.nowEnterViewOkAt_old.1 (hc.2.1 u)
  have hPP := AbstractPreprepare.nowSendable_old (hpp.1 u)
  have hGV := (((forall_honestNode_iff_get! _ _ _).1 hpc.2.2.2.1
      ⟨by rw [h3len]; exact hj', by rw [h3n]; rfl⟩).2)
  simp only [h2len, h2n, h3len, h3n, h4len, h4n, Option.isSome_some,
    Option.get!_some, true_and, hj'] at hP hPC hC
  rw [leaderok_state1] at hPP
  simp only [h1len, h1n, hlok', Option.isSome_some, Option.get!_some, true_and,
    hj'] at hPP
  simp only [h3n, Option.get!_some] at hGV
  have hex1 : (AbstractProtocol2Sum.state1 st).extra = st.extra.first := rfl
  rw [hex1] at hPP
  dsimp only [AbstractHotStuffRound.proxy]
  unfold AbstractHotStuffRound.NowEnterViewOkAt
      AbstractHotStuffRound.nextMessageViewProof
  simp only [hnode]
  have hq : query.nowEnterView u cto = HotStuffRoundImplementation.nowEnterView
      qy.second.p.getViewProof qy.first.nowSendableMessage
      qy.second.pp.nowEnterView qy.second.p.nowEnterView
      qy.second.c.nowEnterView u cto := rfl
  rw [hq]
  unfold HotStuffRoundImplementation.nowEnterView
  rw [hGV]
  have hA : (interpretNodeHelper n).vproof = n.second.p.vproof := rfl
  rw [hA]
  by_cases hvn : n.second.p.vproof.isNone = true
  swap
  · have hvs : n.second.p.vproof.isSome = true := by
      cases h : n.second.p.vproof with
      | none => simp [h] at hvn
      | some _ => rfl
    cases evt <;> simp [hvs, hvn]
  have hv0 : n.second.p.vproof = none := by simpa using hvn
  simp only [hv0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  generalize hpv : qy.second.pp.nowEnterView u = pview at hP ⊢
  generalize hpcv : qy.second.p.nowEnterView u = pcview at hPC ⊢
  generalize hcv : qy.second.c.nowEnterView u = cview at hC ⊢
  generalize hppv : qy.first.nowSendableMessage u () = ppview at hPP ⊢
  cases evt with
  | interrupt =>
    have hpn : pview = none := by simpa using hP.1
    have hpcn : pcview = none := by simpa using hPC.1
    have hcn : cview = none := by simpa using hC.1
    have hppn : ppview = none := by
      simpa [_root_.AbstractPreprepare.AcceptMessage] using hPP.1
    simp [hpn, hpcn, hcn, hppn]
  | timeout t =>
    have hpn : pview = none := by simpa using hP.1
    have hpcn : pcview = none := by simpa using hPC.1
    have hcn : cview = none := by simpa using hC.1
    have hppn : ppview = none := by
      simpa [_root_.AbstractPreprepare.AcceptMessage] using hPP.1
    simp [hpn, hpcn, hcn, hppn]
  | message msg sigs =>
    dsimp only at hP hPC hC hPP ⊢
    have hpvn : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        pview = none := by
      intro ht
      cases h : pview with
      | none => rfl
      | some _ =>
        obtain ⟨-, hacc⟩ := hP.1.1 (by simp [h])
        exfalso
        rcases hacc with ha | ha
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1; exact ht m hm
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.1; exact ht m hm
    have hpcvn : (∀ m, codec.dec msg ≠ some (.second (.prepare m))) →
        pcview = none := by
      intro ht
      cases h : pcview with
      | none => rfl
      | some _ =>
        obtain ⟨-, hacc⟩ := hPC.1.1 (by simp [h])
        exfalso
        rcases hacc with ha | ha
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.2.1; exact ht m hm
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.1; exact ht m hm
    have hcvn : (∀ m, codec.dec msg ≠ some (.second (.commit m))) →
        cview = none := by
      intro ht
      cases h : cview with
      | none => rfl
      | some _ =>
        obtain ⟨-, hacc⟩ := hC.1.1 (by simp [h])
        exfalso
        rcases hacc with ha | ha
        · obtain ⟨m, hm⟩ := decode4_commit codec msg ha.2.1; exact ht m hm
        · obtain ⟨m, hm⟩ := decode4_commit codec msg ha.1; exact ht m hm
    have hppvn : (∀ m, codec.dec msg ≠ some (.first m)) → ppview = none := by
      intro ht
      cases h : ppview with
      | none => rfl
      | some _ =>
        have ha := acceptMessage_codec1_decodes codec u _ _ _ _ _ msg sigs
          (hPP.1.1 (by simp [h]))
        exfalso
        revert ha
        rcases hd' : codec.dec msg with _ | (m | m) <;> simp
        exact ht m hd'
    have hvpd : (avv codec).vproof u ast.extra.priv id msg sigs =
        interpretViewProofHelper codec
        (applyCodec pcall0 codec) u (interpretPrivate st) id msg sigs := rfl
    have hppd : (avv codec).pproof u ast.extra.priv id msg sigs =
        interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u
          (interpretPrivate st) id msg sigs := rfl
    rw [hvpd, hppd]
    unfold interpretViewProofHelper interpretPreprepareProofHelper
    have hpn : (interpretPrivate st).nodes = st.nodes := rfl
    have hpp' : (interpretPrivate st).prepare = st.extra.second.pp.priv := rfl
    have hppc : (interpretPrivate st).precommit = st.extra.second.p.priv := rfl
    have hpc' : (interpretPrivate st).commit = st.extra.second.c.priv := rfl
    have hpx' : (interpretPrivate st).ppextra = st.extra.first := rfl
    have hpl' : (interpretPrivate st).leader =
        HotStuffRoundRestriction.leader st := rfl
    have hpa : (interpretPrivate st).pparams = st.extra.second.pp.params := rfl
    have hpca : (interpretPrivate st).pcparams = st.extra.second.p.params := rfl
    have hca : (interpretPrivate st).cparams = st.extra.second.c.params := rfl
    have hac : applyCodec pcall0 codec =
        ⟨pcall0.first (codecPP codec), ⟨pcall0.second.pp (codecP codec),
          pcall0.second.p (codecPC codec), pcall0.second.c (codecC codec)⟩⟩ :=
      rfl
    have hentP : EntersView (codecP codec) (HotStuffRoundAPI.checkViewProof u)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv st.nodes.length n.second.pp id msg sigs ↔
        pview.isSome := hP.1.symm
    have hentPC : EntersView (codecPC codec) (HotStuffRoundAPI.checkViewProof u)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv st.nodes.length n.second.p id msg sigs ↔
        pcview.isSome := hPC.1.symm
    have hentC : EntersView (codecC codec) (HotStuffRoundAPI.checkViewProof u)
        (pcall0.second.c (codecC codec)) st.extra.second.c.params
        st.extra.second.c.priv st.nodes.length n.second.c id msg sigs ↔
        cview.isSome := hC.1.symm
    simp only [hpn, hpp', hppc, hpc', hpx', hpl', hpa, hpca, hca, hac, hn, hj',
      Option.get!_some, hv0, Option.isNone_none, Option.isSome_some,
      and_true, ↓reduceIte, hentP, hentPC, hentC, Bool.true_and]
    rcases hd : codec.dec msg with _ | (m | (m | m | m))
    · rw [hpvn (fun _ h => by rw [hd] at h; simp at h),
          hpcvn (fun _ h => by rw [hd] at h; simp at h),
          hcvn (fun _ h => by rw [hd] at h; simp at h),
          hppvn (fun _ h => by rw [hd] at h; simp at h)]
      simp
    · rw [hpvn (fun _ h => by rw [hd] at h; simp at h),
          hpcvn (fun _ h => by rw [hd] at h; simp at h),
          hcvn (fun _ h => by rw [hd] at h; simp at h)]
      by_cases hpps : ppview.isSome
      · have ham := hPP.1.1 hpps
        have hu := ham.2.2.2.1
        have hpe := hPP.2 hpps
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hpps
        rw [hx] at hpe
        simp only [Option.get!_some] at hpe
        subst hpe
        rw [hx]
        by_cases hcto : cto () = true
        · simp [hcto]
        · simp [hcto, ham, hu]
      · have ham : ¬ _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
            (pcall0.first (codecPP codec)) st.extra.first
            (decide (LeaderOkNodes (HotStuffRoundRestriction.leader st)
              st.nodes)) n.first id (Runtime.Event.message msg sigs) :=
          fun h => hpps (hPP.1.2 h)
        rw [Option.not_isSome_iff_eq_none.1 hpps]
        simp [ham]
    · rw [hpcvn (fun _ h => by rw [hd] at h; simp at h),
          hcvn (fun _ h => by rw [hd] at h; simp at h),
          hppvn (fun _ h => by rw [hd] at h; simp at h)]
      by_cases hps : pview.isSome
      · obtain ⟨⟨x1, x2, x3⟩, hx⟩ := Option.isSome_iff_exists.mp hps
        obtain ⟨e1, eu, e2, e3⟩ := hP.2 hps
        rw [hx] at e1 e2 e3 hps ⊢
        simp only [Option.get!_some] at e1 e2 e3
        subst e1 e2 e3
        simp [eu]
      · rw [Option.not_isSome_iff_eq_none.1 hps]
        simp
    · rw [hpvn (fun _ h => by rw [hd] at h; simp at h),
          hcvn (fun _ h => by rw [hd] at h; simp at h),
          hppvn (fun _ h => by rw [hd] at h; simp at h)]
      by_cases hps : pcview.isSome
      · obtain ⟨⟨x1, x2, x3⟩, hx⟩ := Option.isSome_iff_exists.mp hps
        obtain ⟨e1, eu, e2, e3⟩ := hPC.2 hps
        rw [hx] at e1 e2 e3 hps ⊢
        simp only [Option.get!_some] at e1 e2 e3
        subst e1 e2 e3
        simp [eu]
      · rw [Option.not_isSome_iff_eq_none.1 hps]
        simp
    · rw [hpvn (fun _ h => by rw [hd] at h; simp at h),
          hpcvn (fun _ h => by rw [hd] at h; simp at h),
          hppvn (fun _ h => by rw [hd] at h; simp at h)]
      by_cases hps : cview.isSome
      · obtain ⟨⟨x1, x2, x3⟩, hx⟩ := Option.isSome_iff_exists.mp hps
        obtain ⟨e1, eu, e2, e3⟩ := hC.2 hps
        rw [hx] at e1 e2 e3 hps ⊢
        simp only [Option.get!_some] at e1 e2 e3
        subst e1 e2 e3
        simp [eu]
      · rw [Option.not_isSome_iff_eq_none.1 hps]
        simp

theorem queryValid_nowVoted {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      AbstractHotStuffRound.NowVotedOk (avv codec) crypto ast id evt
        ast.nodes[id]!.get! query.nowVoted := by
  obtain ⟨-, hpp, -, -, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  intro avv ast query ⟨hj, hjs⟩ u
  have hj' : id < st.nodes.length := by
    simpa [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hj
  have hnodes : ast.nodes[id]! = (st.nodes[id]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st id
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[id]! = some n := by
    rw [hnodes] at hjs
    cases h : st.nodes[id]! with
    | none => simp [h] at hjs
    | some n => exact ⟨n, rfl⟩
  have hnode :
      ast.nodes[id]!.get! = interpretNodeHelper n := by rw [hnodes, hn]; rfl
  have h1len : (AbstractProtocol2Sum.state1 st).nodes.length =
      st.nodes.length := AbstractProtocol2Sum.nodes1_length _
  have h1n : (AbstractProtocol2Sum.state1 st).nodes[id]! = some n.first := by
    show (AbstractProtocol2Sum.nodes1 st.nodes)[id]! = _
    rw [getElem!_sumNodes1, hn]; rfl
  have hlok' : decide (LeaderOkC st) = decide
      (LeaderOkNodes (HotStuffRoundRestriction.leader st) st.nodes) := rfl
  have hPP := AbstractPreprepare.nowSendable_old (hpp.1 u)
  rw [leaderok_state1] at hPP
  simp only [h1len, h1n, hlok', Option.isSome_some, Option.get!_some, true_and,
    hj'] at hPP
  have hex1 : (AbstractProtocol2Sum.state1 st).extra = st.extra.first := rfl
  rw [hex1] at hPP
  dsimp only [AbstractHotStuffRound.proxy]
  unfold AbstractHotStuffRound.NowVotedOkAt
  try simp only [hnode]
  have hq : query.nowVoted u = HotStuffRoundImplementation.nowVoted
      qy.first.nowSendableMessage u := rfl
  rw [hq]
  unfold HotStuffRoundImplementation.nowVoted
  generalize hppv : qy.first.nowSendableMessage u () = ppview at hPP ⊢
  cases evt with
  | interrupt =>
    have hppn : ppview = none := by
      simpa [_root_.AbstractPreprepare.AcceptMessage] using hPP.1
    simp [hppn]
  | timeout t =>
    have hppn : ppview = none := by
      simpa [_root_.AbstractPreprepare.AcceptMessage] using hPP.1
    simp [hppn]
  | message msg sigs =>
    dsimp only at hPP ⊢
    have hppd : (avv codec).pproof u ast.extra.priv id msg sigs =
        interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u
          (interpretPrivate st) id msg sigs := rfl
    rw [hppd]
    unfold interpretPreprepareProofHelper
    have hpn : (interpretPrivate st).nodes = st.nodes := rfl
    have hpx' : (interpretPrivate st).ppextra = st.extra.first := rfl
    have hpl' : (interpretPrivate st).leader =
        HotStuffRoundRestriction.leader st := rfl
    have hac : applyCodec pcall0 codec =
        ⟨pcall0.first (codecPP codec), ⟨pcall0.second.pp (codecP codec),
          pcall0.second.p (codecPC codec), pcall0.second.c (codecC codec)⟩⟩ :=
      rfl
    simp only [hpn, hpx', hpl', hac, hn, hj', Option.get!_some,
      Option.isSome_some, and_true]
    by_cases hpps : ppview.isSome
    · have ham := hPP.1.1 hpps
      have hu := ham.2.2.2.1
      have hdc := acceptMessage_codec1_decodes codec u _ _ _ _ _ msg sigs ham
      have hpe := hPP.2 hpps
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hpps
      rw [hx] at hpe
      simp only [Option.get!_some] at hpe
      subst hpe
      rw [hx]
      revert hdc
      rcases codec.dec msg with _ | (m | m) <;> simp [ham, hu]
    · have ham : ¬ _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
          (pcall0.first (codecPP codec)) st.extra.first
          (decide (LeaderOkNodes (HotStuffRoundRestriction.leader st)
            st.nodes)) n.first id (Runtime.Event.message msg sigs) :=
        fun h => hpps (hPP.1.2 h)
      rw [Option.not_isSome_iff_eq_none.1 hpps]
      simp [ham]

theorem queryValid_certificate_current_view
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.CheckPrepareCertificateCurrentView
      (avv codec).certx ast.extra.priv ast.extra.params.view ∧
    (id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧
      ast.nodes[id]!.get!.pcert.isSome →
      ast.nodes[id]!.get!.pcert.get!.1.view = ast.extra.params.view) := by
  obtain ⟨hinv, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hp.2.2.2.2.2.1
  have hcor :=
      (AbstractRelayedVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  have hloc := hp.2.2.2.2.2.2.2.1
  intro avv ast
  have hview : AbstractHotStuffRound.CheckPrepareCertificateCurrentView
      (avv codec).certx ast.extra.priv ast.extra.params.view := by
    intro cert hc
    have hc' : (qy.second.pp.checkCertificate cert ()).isSome := by
      rw [hloc cert]; exact hc
    have := (hsec cert hc').1
    simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.1]; exact this
  refine ⟨hview, fun ⟨hj, hjs, hjc⟩ => ?_⟩
  apply hview
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[id]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.second.pp.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    have hlen : id < (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes)).length := by
      rw [← AbstractProtocol3.nodes1_spec, AbstractProtocol2Sum.nodes2_length]
      exact hj
    have h2 : (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.pp := by
      show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))[id]! = _
      rw [getElem!_nodes1, getElem!_sumNodes2, hn]; rfl
    have := hcor id ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hr⟩
    simp only [h2, Option.get!_some] at this
    simp only [hr, ite_true, Option.get!_some]
    exact (congrArg Option.isSome this).trans rfl

theorem queryValid_precommit_certificate_current_view
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    AbstractHotStuffRound.CheckPrepareCertificateCurrentView
      (avv codec).pccertx ast.extra.priv ast.extra.params.view ∧
    (id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧
      ast.nodes[id]!.get!.pccert.isSome →
      ast.nodes[id]!.get!.pccert.get!.1.view = ast.extra.params.view) := by
  obtain ⟨hinv, -, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hp.2.2.2.2.2.1
  have hcor :=
      (AbstractRelayedVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  have hloc := hp.2.2.2.2.2.2.2.1
  intro avv ast
  have hview : AbstractHotStuffRound.CheckPrepareCertificateCurrentView
      (avv codec).pccertx ast.extra.priv ast.extra.params.view := by
    intro cert hc
    have hc' : (qy.second.p.checkCertificate cert ()).isSome := by
      rw [hloc cert]; exact hc
    have := (hsec cert hc').1
    simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.2.1]; exact this
  refine ⟨hview, fun ⟨hj, hjs, hjc⟩ => ?_⟩
  apply hview
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[id]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.second.p.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    have hlen : id < (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes)).length := by
      rw [← AbstractProtocol3.nodes2_spec, AbstractProtocol2Sum.nodes2_length]
      exact hj
    have h2 : (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes[id]! = some n.second.p := by
      show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))[id]! = _
      rw [getElem!_nodes2, getElem!_sumNodes2, hn]; rfl
    have := hcor id ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hr⟩
    simp only [h2, Option.get!_some] at this
    simp only [hr, ite_true, Option.get!_some]
    exact (congrArg Option.isSome this).trans rfl

theorem checkViewProofEquivalence_of_unseal (u u' : PreprepareAPI.UnsealQ)
    (h : AbstractHotStuffRound.UnsealEquivalence u u') :
    AbstractRelayedVote.CheckViewProofEquivalence
      (HotStuffRoundAPI.checkViewProof u)
      (HotStuffRoundAPI.checkViewProof u') := by
  intro pf
  show (u pf ()).isSome = (u' pf ()).isSome
  rw [h pf]

theorem acceptVoteHelper_congr {Private Message : Type}
    (codec : Codec.Bytes Message)
    (check check' : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hacc : AbstractRelayedVote.AcceptEquivalence vv.Accept)
    (heq : AbstractRelayedVote.CheckViewProofEquivalence check check') :
    AbstractRelayedVote.AcceptVoteHelper codec check vv params priv size
      node id msg sigs ↔
      AbstractRelayedVote.AcceptVoteHelper codec check' vv params priv size
        node id msg sigs := by
  unfold AbstractRelayedVote.AcceptVoteHelper
  rw [hacc check check' priv id msg sigs heq]

theorem acceptCertificateHelper_congr {Private Message : Type}
    (codec : Codec.Bytes Message)
    (check check' : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (send : Option ViewValue)
    (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hacc : AbstractRelayedVote.AcceptEquivalence vv.Accept)
    (heq : AbstractRelayedVote.CheckViewProofEquivalence check check') :
    AbstractRelayedVote.AcceptCertificateHelper codec check vv params priv send
      size node id msg sigs ↔
      AbstractRelayedVote.AcceptCertificateHelper codec check' vv params priv
        send size node id msg sigs := by
  unfold AbstractRelayedVote.AcceptCertificateHelper
  rw [acceptVoteHelper_congr codec check check' vv params priv size node id
      msg sigs hacc heq]

theorem acceptCertificateMessageHelper_congr {Private Message : Type}
    (codec : Codec.Bytes Message)
    (check check' : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (heq : AbstractRelayedVote.CheckViewProofEquivalence check check') :
    AbstractRelayedVote.AcceptCertificateMessageHelper codec check vv params
      priv size node id msg sigs ↔
      AbstractRelayedVote.AcceptCertificateMessageHelper codec check' vv params
        priv size node id msg sigs := by
  unfold AbstractRelayedVote.AcceptCertificateMessageHelper
  have heq2 : ∀ pf, check pf () = check' pf () := heq
  simp only [heq2]

theorem acceptRelayedCertificateHelper_congr {Private Message : Type}
    (codec : Codec.Bytes Message)
    (check check' : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall Private)
    (params : AbstractRelayedVote.Parameters)
    (priv : Private) (send : Option ViewValue)
    (size : NodeID) (node : AbstractRelayedVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (heq : AbstractRelayedVote.CheckViewProofEquivalence check check') :
    AbstractRelayedVote.AcceptRelayedCertificateHelper codec check vv params
      priv send size node id msg sigs ↔
      AbstractRelayedVote.AcceptRelayedCertificateHelper codec check' vv
        params priv send size node id msg sigs := by
  unfold AbstractRelayedVote.AcceptRelayedCertificateHelper
  rw [acceptCertificateMessageHelper_congr codec check check' vv params priv
      size node id msg sigs heq]

theorem queryValid_viewProof_equivalence {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let _ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.PrivateCallViewProofEquivalence
        (avv codec).vproof := by
  obtain ⟨-, -, hp, hpc, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have haccp := hp.2.2.2.2.2.2.2.2.1
  have haccpc := hpc.2.2.2.2.2.2.2.2.1
  have haccc := hc.2.2.2.2.2.2.2.2.1
  intro avv ast query u u' xpriv xid xmsg xsigs hu
  have heq := checkViewProofEquivalence_of_unseal u u' hu
  show interpretViewProofHelper codec (applyCodec pcall0 codec) u xpriv
    xid xmsg xsigs = interpretViewProofHelper codec (applyCodec pcall0 codec) u'
      xpriv xid xmsg xsigs
  unfold interpretViewProofHelper EntersView
  simp only [acceptVoteHelper_congr _ _ _ (applyCodec pcall0 codec).second.pp
      _ _ _ _ _ _ _ haccp heq,
    acceptVoteHelper_congr _ _ _ (applyCodec pcall0 codec).second.p
      _ _ _ _ _ _ _ haccpc heq,
    acceptVoteHelper_congr _ _ _ (applyCodec pcall0 codec).second.c
      _ _ _ _ _ _ _ haccc heq,
    acceptCertificateMessageHelper_congr _ _ _ _ _ _ _ _ _ _ _ heq]
  congr

theorem queryValid_preprepare_proof_equivalence
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let _ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.PrivateCallViewProofEquivalence
        (avv codec).pproof := by
  obtain ⟨-, hpp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hacc := hpp.2.2
  intro avv ast query u u' xpriv xid xmsg xsigs hu
  show interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u xpriv
    xid xmsg xsigs =
    interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u'
      xpriv xid xmsg xsigs
  unfold interpretPreprepareProofHelper _root_.AbstractPreprepare.AcceptMessage
  have hu' : ∀ pay, u pay () = u' pay () := hu
  have hacc' :
      ∀ priv id evt, (applyCodec pcall0 codec).first.Accept u priv id evt ↔
      (applyCodec pcall0 codec).first.Accept u' priv id evt :=
    fun priv id evt => hacc u u' priv id evt hu'
  simp only [hacc', hu']
  congr

theorem queryValid_phase_equivalence {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let _ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := HotStuffRoundImplementation.interface codec evt qy
    AbstractHotStuffRound.PrivateCallPhaseEquivalence (avv codec).phase := by
  obtain ⟨-, -, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have haccc := hc.2.2.2.2.2.2.2.2.1
  intro avv ast query check check' xpriv xid xmsg xsigs heq
  have heq' : AbstractRelayedVote.CheckViewProofEquivalence check check' := heq
  show interpretPhaseHelper codec (applyCodec pcall0 codec) check xpriv
    xid xmsg xsigs = interpretPhaseHelper codec (applyCodec pcall0 codec) check'
      xpriv xid xmsg xsigs
  unfold interpretPhaseHelper
  simp only [acceptCertificateHelper_congr _ _ _
    (applyCodec pcall0 codec).second.c _ _ _ _ _ _ _ _ haccc heq',
    acceptRelayedCertificateHelper_congr _ _ _ _ _ _ _ _ _ _ _ _ heq']

theorem queryValid_sendProofHeld {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    ¬ ast.extra.broken ∧ AbstractHotStuffRound.NoneRetiredNodes ast.nodes →
      AbstractHotStuffRound.SendProofHeld ast := by
  intro avv ast ⟨hbr, hnr⟩
  rw [AbstractHotStuffRound.noneRetiredNodes_iff] at hnr
  refine (AbstractHotStuffRound.sendProofHeld_iff _).2 ?_
  rintro ⟨hs, hs2⟩
  have hsane : Sane st := by
    have : ast.extra.broken = decide (¬ Sane st) := rfl
    rw [this] at hbr
    simpa using hbr
  have hsend : ast.extra.send = interpretSend st := rfl
  rw [hsend] at hs hs2 ⊢
  unfold interpretSend at hs hs2 ⊢
  by_cases hpp : st.extra.first.send.isSome
  · simp [hpp] at hs2
  · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hs hs2 ⊢
    by_cases hc : ¬ LeaderOkA st ∧ (computePrepareSend st.nodes).isSome
    · simp only [hc, not_false_eq_true, and_self, ↓reduceIte, Option.get!_some]
          at hs hs2 ⊢
      obtain ⟨k, hk, hks, hkp⟩ := computePrepareSend_isSome_node st.nodes hc.2
      have hni := hsane.1 k ⟨hk, hks⟩
      have hkv : (ProofBuilder.semiInterpretNodes interpretNode codec st)[k]! =
          st.nodes[k]!.map interpretNodeHelper :=
            getElem!_interpretNodes codec st k
      have hret : ¬ RetiredAt st.nodes[k]!.get! := by
        intro hr
        have := hnr k ⟨by simpa [ast, ProofBuilder.semiInterpretStateExtra,
          ProofBuilder.semiInterpretNodes_spec] using hk, by
            show (ProofBuilder.semiInterpretNodes interpretNode
                codec st)[k]!.isSome
            rw [hkv]; simpa using hks⟩
        apply this
        show (ProofBuilder.semiInterpretNodes interpretNode codec
            st)[k]!.get!.retired = true
        rw [hkv]
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hks
        rw [hn] at hr ⊢
        simpa [interpretNodeHelper] using hr
      dsimp only at hni
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hks
      simp only [hn, Option.get!_some] at hni hkp hret
      obtain ⟨hr, hpr⟩ := hni.2.2.2.2.2.2.2.1 hret (by rw [hkp]; exact hc.2)
      refine ⟨k, by simpa [ast, ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec] using hk, ?_, ?_⟩
      · show (ProofBuilder.semiInterpretNodes interpretNode codec st)[k]!.isSome
        rw [hkv, hn]; rfl
      · show ((ProofBuilder.semiInterpretNodes interpretNode codec
            st)[k]!.get!.precv.isSome ∧ _)
        rw [hkv, hn]
        simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
        refine ⟨hr, ?_⟩
        show (ProofBuilder.semiInterpretNodes interpretNode codec
            st)[k]!.get!.precv.get!.1 = _
        rw [hkv, hn]
        simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
        rw [← hpr, hkp]
    · rw [ite_eq_right hc] at hs; exact absurd hs (by simp)

theorem queryValid_is_committed {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := HotStuffRoundImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      query.isCommitted () = ast.nodes[id]!.get!.ccert.isSome ∧
      query.getCommitCertificate () = ast.nodes[id]!.get!.ccert := by
  obtain ⟨-, -, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨-, -, -, hsome, hhas, -⟩ := hc
  replace hsome := (forall_honestNode_iff_get! _ _ _).1 hsome
  simp only [AbstractProtocol3.state3, AbstractProtocol2Sum.state2,
    ← AbstractProtocol3.nodes3_spec, AbstractProtocol2Sum.nodes2_length,
    getElem!_nodes3, getElem!_sumNodes2, Option.isSome_map] at hsome
  simp only [ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes, Option.isSome_map,
      HotStuffRoundImplementation.interface]
  intro h
  have hg := (hsome h).1
  cases hn : st.nodes[id]! with
  | none => simp [hn] at h
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some] at hg
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
    exact ⟨by rw [hhas, hg], hg⟩

theorem decode2_isSome {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecP codec).dec msg).isSome) : (codec.dec msg).isSome := by
  obtain ⟨m, hm⟩ := decode2_prepare codec msg h
  rw [hm]; rfl

theorem queryValid_retirementOk {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (h1 : InterpretContextOk st) : AbstractHotStuffRound.RetirementOk
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes := by
  obtain ⟨hs, -, -, -, hnode, -⟩ := h1
  rw [AbstractHotStuffRound.retirementOk_iff]
  intro id hid
  have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
    have hl := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
    refine ⟨by simpa [ProofBuilder.semiInterpretStateExtra, hl] using hid.1, ?_⟩
    have := hid.2
    simp only [ProofBuilder.semiInterpretStateExtra] at this
    rw [getElem!_interpretNodes] at this
    simpa using this
  have hni := hs.1 id hid'
  have hco := hnode id hid'
  have e : (ProofBuilder.semiInterpretStateExtra codec
      interpretExtraState interpretNode
      st).nodes[id]!.get! = interpretNodeHelper st.nodes[id]!.get! := by
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.get! = _
    rw [getElem!_interpretNodes]
    cases h : st.nodes[id]! with
    | none => rw [h] at hid'; simp at hid'
    | some n => rfl
  rw [e]
  dsimp only at hni hco
  generalize st.nodes[id]!.get! = n at hni hco
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    have hr' : ¬ RetiredAt n := fun h => hr (by
      show decide (RetiredAt n) = true; exact decide_eq_true h)
    show n.second.c.send = _
    cases hc : n.second.c.send with
    | none => cases hp : n.second.p.recv <;> simp [interpretNodeHelper, hp, hc]
    | some v =>
      obtain ⟨hpr, hpv⟩ := hco.2.2.2.2.2.1 hr' (by rw [hc]; rfl)
      obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hpr
      rw [hc, hr0] at hpv
      simp only [Option.get!_some] at hpv
      simp [interpretNodeHelper, hr0, hc, hpv]
  · intro hr
    have hr' : ¬ RetiredAt n := fun h => hr (by
      show decide (RetiredAt n) = true; exact decide_eq_true h)
    show n.second.p.send = _
    cases hc : n.second.p.send with
    | none => cases hp : n.second.pp.recv <;> simp [interpretNodeHelper, hp, hc]
    | some v =>
      obtain ⟨hpr, hpv⟩ := hni.2.2.2.2.2.2.2.2.1 hr' (by rw [hc]; rfl)
      obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hpr
      rw [hc, hr0] at hpv
      simp only [Option.get!_some] at hpv
      simp [interpretNodeHelper, hr0, hc, hpv]
  · intro hr
    have hr' : RetiredAt n := of_decide_eq_true hr
    obtain ⟨a, b, c⟩ := hni.2.2.2.1 hr'
    obtain ⟨d, f⟩ := hco.2.2.2.1 hr'
    simp only [Option.isNone_iff_eq_none] at a b c d f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [interpretNodeHelper, a, b, c, d, f]

theorem queryValid_leaderQuiet {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (hinv : EdgeInvar crypto codec st) :
    AbstractHotStuffRound.LeaderQuiet (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st) := by
  simp only [AbstractHotStuffRound.LeaderQuiet]
  intro hex
  have hA : ∀ u : PreprepareAPI.UnsealQ, LeaderOkA st := fun u => by
    obtain ⟨n, hn⟩ := hex
    have h1 := proxy_leaderok u (interpretPrivateCall pcall0 codec) crypto codec
      st n
    have h2 : (AbstractHotStuffRound.proxy u (interpretPrivateCall pcall0 codec)
        crypto (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st) n).leaderok = true := by
      show decide _ = true
      rw [decide_eq_true_eq]
      exact ⟨n, hn⟩
    rw [h1] at h2
    exact of_decide_eq_true h2
  rw [abstract_leader_interpret]
  obtain ⟨hv1, hv2, hv3, hl1, hl2, hl3, -⟩ := hinv
  refine ⟨fun u msg sigs => ?_, fun hs u msg sigs => ?_,
    fun u id msg sigs p hp => ?_⟩
  · show interpretViewProof codec (applyCodec pcall0 codec) u
      (interpretPrivate st) (leader st) msg sigs = none
    refine LeaderAuth.leaderNoVProof codec _ u _ _ msg sigs ?_ ?_ ?_ <;>
      simp only [AbstractRelayedVote.IsLeader, AbstractRelayedVote.leaderOf,
        interpretPrivate, leader, ← hv1, ← hv2, ← hv3, ← hl1, ← hl2, ← hl3]
  · have hs' : interpretSend st = none := hs
    have hfs : st.extra.first.send = none := by
      by_contra hne
      simp [interpretSend, Option.ne_none_iff_isSome.mp hne] at hs'
    show interpretPreprepareProof codec (applyCodec pcall0 codec) u
      (interpretPrivate st) (leader st) msg sigs = none
    cases hp : interpretPreprepareProof codec (applyCodec pcall0 codec) u
        (interpretPrivate st) (leader st) msg sigs with
    | none => rfl
    | some p =>
      have h := (LeaderAuth.pproofNeedsSend codec (applyCodec pcall0 codec) u
        (interpretPrivate st) (leader st) msg sigs p
        (leaderOkA_to_c st (hA u)) hp).1
      change st.extra.first.send.isSome = true at h
      simp [hfs] at h
  · change interpretPreprepareProof codec (applyCodec pcall0 codec) u
      (interpretPrivate st) id msg sigs = some p at hp
    obtain ⟨h1, h2⟩ := LeaderAuth.pproofNeedsSend codec (applyCodec pcall0 codec) u
      (interpretPrivate st) id msg sigs p (leaderOkA_to_c st (hA u)) hp
    change st.extra.first.send.isSome = true at h1
    change p = st.extra.first.send.get!.2 at h2
    refine ⟨st.extra.first.send.get!.1, ?_⟩
    show interpretSend st = _
    simp only [interpretSend, h1, if_true, h2]

theorem reachable_queryValid {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (evt : Event) (qy : Query) :

    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let _ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let _eqvctx := AbstractProtocol2Sum.Equivalence spec1.Eqvctx
      (AbstractProtocol3.Equivalence spec2.Eqvctx spec3.Eqvctx spec4.Eqvctx)
    let _eqvqy := AbstractProtocol2Sum.Equivalence spec1.Eqvqy
      (AbstractProtocol3.Equivalence spec2.Eqvqy spec3.Eqvqy spec4.Eqvqy)

    let _tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let qyp := AbstractProtocol2Sum.QueryOk
        (spec1.Qyp crypto (codecPP codec) pcall0.first)
        (AbstractProtocol3.QueryOk
          (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
          (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
          (spec4.Qyp crypto (codecC codec) pcall0.second.c))

    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto
      codec EdgeInvar qyp
      (AbstractHotStuffRound.QueryValid (interpretPrivateCall pcall0 codec)
          crypto codec) interpretExtraState
      interpretNode HotStuffRoundImplementation.interface st id evt qy := by
  intro spec1 spec2 spec3 spec4 ctx0 eqvctx eqvqy tickp qyp ⟨hinv, hq⟩
  have h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy := ⟨hinv, hq⟩
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hgp := queryValid_get_prepare_certificate pcall0 crypto cparams codec
      st id evt qy h1
  have hgpc := queryValid_get_precommit_certificate pcall0 crypto cparams codec
      st id evt qy h1
  have hcv := queryValid_certificate_current_view pcall0 crypto cparams codec
      st id evt qy h1
  have hpcv := queryValid_precommit_certificate_current_view pcall0 crypto
      cparams codec st id evt qy h1
  have hnc := queryValid_nowCommit pcall0 crypto cparams codec st id evt qy h1
  have hnp := queryValid_nowPhase pcall0 crypto cparams codec st id evt qy h1
  have hph :=
      queryValid_phase_commit pcall0 crypto cparams codec st id evt qy h1
  have hcp := queryValid_certificates_are_proposals pcall0 crypto cparams codec
      st id evt qy h1
  have hpp := queryValid_prepare_certificates_are_proposals pcall0 crypto
      cparams codec st id evt qy h1
  have hpcp := queryValid_precommit_certificates_are_proposals pcall0 crypto
      cparams codec st id evt qy h1
  have hic :=
      queryValid_is_committed pcall0 crypto cparams codec st id evt qy h1
  have hnev :=
      queryValid_nowEnterView pcall0 crypto cparams codec st id evt qy h1
  have hnvt :=
      queryValid_nowVoted pcall0 crypto cparams codec st id evt qy h1
  refine ⟨⟨queryValid_currentLeader pcall0 crypto cparams codec st id evt qy h1,
    fun hno => ⟨hgp.1 (fun hg => hno ⟨_, honestNode_of_guard hg⟩),
      hgpc.1 (fun hg => hno ⟨_, honestNode_of_guard hg⟩)⟩,
    fun node hn => ?_,
    queryValid_checkPrepareCertificateSecure pcall0 crypto cparams codec
      st id evt qy h1,
    queryValid_checkPrepareCertificateVoted pcall0 crypto cparams codec
      st id evt qy h1,
    queryValid_checkPrecommitCertificateSecure pcall0 crypto cparams codec
      st id evt qy h1,
    queryValid_checkCommitCertificateSecure pcall0 crypto cparams codec
      st id evt qy h1,
    queryValid_checkAnyCertificate pcall0 crypto cparams codec st id evt qy h1,
    queryValid_sendProofHeld pcall0 crypto cparams codec st id evt qy h1,
    fun hok => queryValid_retirementOk codec st (by
      simpa [ProofBuilder.semiInterpretStateExtra, interpretExtraState]
          using hok),
    queryValid_checkPrepareCertificateCorrect pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_checkPrecommitCertificateCorrect pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_checkCommitCertificateCorrect pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_checkPrepareCertificateLocalizes pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_check_precommit_certificate_localizes pcall0 crypto cparams
        codec st id evt qy h1,
    queryValid_check_commit_certificate_localizes pcall0 crypto cparams codec
        st id evt qy h1,
    hcv.1, hpcv.1,
    queryValid_viewProof_equivalence pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_preprepare_proof_equivalence pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_phase_equivalence pcall0 crypto cparams codec st id evt qy h1,
        ?_⟩, queryValid_leaderQuiet pcall0 crypto codec st hinv⟩
  · obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 hn
    have hid := And.intro hl hs
    refine ⟨hgp.2 hid, ?_, hgpc.2 hid, ?_,
      fun hok => hnc ⟨hid.1, hid.2, hok.1, hok.2⟩,
      fun hok => ⟨(hnp ⟨hid.1, hid.2, hok.1, hok.2⟩).1,
        (hnp ⟨hid.1, hid.2, hok.1, hok.2⟩).2.1⟩,
      fun hok => hph ⟨hid.1, hid.2, hok⟩, hpp, hpcp, hcp, (hic hid).1,
        (hic hid).2, hnev hid, hnvt hid,
      fun hok => (hnp ⟨hid.1, hid.2, hok.1, hok.2⟩).2.2⟩
    · intro hres
      split_ifs at hres ⊢ with hpc
      · exact hcv.2 ⟨hid.1, hid.2, hpc⟩
      · exact absurd hres (by simp)
    · intro hres
      split_ifs at hres ⊢ with hpc
      · exact hpcv.2 ⟨hid.1, hid.2, hpc⟩
      · exact absurd hres (by simp)
  · intro cert hc
    exact decode2_isSome codec _ (hp.2.2.2.2.2.2.2.2.2.2.1 cert hc)

theorem q_abs_retiring_iff {P1 P2 P3 P4 Nonce : Type}
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce)
    (hatr : atr.base = tr.base) :
    AbstractHotStuffRound.Retiring st.time atr ↔ RetiringStep st tr := by
  unfold AbstractHotStuffRound.Retiring RetiringStep
  rw [hatr]
  generalize tr.base = b
  rcases b with g | ⟨d, c, l⟩
  · simp
  · cases l <;> simp

theorem preprepare_nextNodeLocal_recv_rule {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node) :
    (_root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node).recv =
      (_root_.AbstractPreprepare.nextNodeRule crypto codec priv ex leaderok
        leader time tr node).recv := by
  unfold _root_.AbstractPreprepare.nextNodeLocal
  rfl

theorem preprepare_nextNodeRule_cases {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node)
    (hr : ¬ _root_.AbstractPreprepare.Retiring time tr) :
    _root_.AbstractPreprepare.nextNodeRule crypto codec priv ex leaderok leader
      time tr node = node ∨
    (node.recv = none ∧ ∃ d ctx l msg sigs, tr.base = .local_ d ctx l ∧
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      _root_.AbstractPreprepare.AcceptMessage codec ctx.unseal_ priv ex
        leaderok node d (.message msg sigs) ∧
      (_root_.AbstractPreprepare.nextNodeRule crypto codec priv ex leaderok
        leader time tr node).recv =
          some ((ctx.unseal_ (priv.decode msg).get! ()).get!.1,
            (priv.decode msg).get!)) := by
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  split
  next hm =>
    try dsimp only
    split
    next d ctx l msg sigs hb he =>
      right
      unfold _root_.AbstractPreprepare.MessageTransitionOk at hm
      simp only [hb] at hm
      rw [hb] at he
      simp only [he] at hm
      refine ⟨?_, d, ctx, l, msg, sigs, hb, by rw [hb]; exact he, hm, rfl⟩
      have := hm.2.2.2.2.1
      cases hr : node.recv <;> simp_all
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem preprepare_nextNodeRule_retiring {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node)
    (d : Nat) (c : PreprepareAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hr : _root_.AbstractPreprepare.Retiring time tr) :
    (_root_.AbstractPreprepare.nextNodeRule crypto codec priv ex leaderok
      leader time tr node).recv = none := by
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte, hb]

theorem q_interpretPreprepareProof_some' {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M1)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hdec : codec.dec msg = some (.first m))
    (hacc : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
      pcall.first st.extra.first (decide (LeaderOkC st))
      st.nodes[d]!.get!.first d (.message msg sigs)) :
    interpretPreprepareProofHelper codec pcall u
      (interpretPrivate st) d msg sigs =
        some (pcall.first.decode msg).get! := by
  unfold interpretPreprepareProofHelper interpretPrivate
  dsimp only
  have hacc' : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
      pcall.first st.extra.first
      (decide (LeaderOkNodes (leader st) st.nodes)) st.nodes[d]!.get!.first d
      (.message msg sigs) := hacc
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true hacc')]

theorem abs_nextNodeRule_precv {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hb : tr.base = .local_ d c l) :
    (AbstractHotStuffRound.nextNodeRule pcall crypto codec sp tr).precv =
      if AbstractHotStuffRound.Retiring sp.time tr then none
      else if sp.node.precv.isSome then sp.node.precv
      else if tr.abs.precv.isSome ∧
          AbstractHotStuffRound.PrecvAdopted pcall crypto sp tr then
        tr.abs.precv
      else sp.node.precv := by
  unfold AbstractHotStuffRound.nextNodeRule AbstractHotStuffRound.PrecvAdopted
  by_cases hr : AbstractHotStuffRound.Retiring sp.time tr
  · simp only [hr, ↓reduceIte, hb]
  simp only [hr, ↓reduceIte, hb]
  generalize (if sp.node.precv.isSome = true then sp.node.precv
      else if tr.abs.precv.isSome = true ∧
          (match l with
            | .message _ src msg ps =>
              pcall.pproof c.unseal_ sp.extra.priv d msg
                  (EnumeratedNetwork.signMessages crypto ps src) =
                  some tr.abs.precv.get!.2
            | _ => False) ∧
          (c.unseal_ tr.abs.precv.get!.2 ()).isSome = true ∧
          (c.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1 then
        tr.abs.precv
      else sp.node.precv) = P
  repeat' split
  all_goals rfl

theorem q_abs_extra_ext {Private : Type}
    (a b : AbstractHotStuffRound.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.send = b.send)
    (h4 : a.ctxok = b.ctxok) (h5 : a.pstable = b.pstable)
    (h6 : a.deadline = b.deadline) (h7 : a.broken = b.broken) : a = b := by
  cases a; cases b
  simp_all

theorem q_absNode_ext (a b : AbstractHotStuffRound.Node)
    (h1 : a.vproof = b.vproof) (h2 : a.pcert = b.pcert)
    (h3 : a.pccert = b.pccert) (h4 : a.ccert = b.ccert)
    (h5 : a.precv = b.precv) (h6 : a.pvote = b.pvote)
    (h7 : a.pcvote = b.pcvote) (h8 : a.cvote = b.cvote)
    (h9 : a.retired = b.retired) : a = b := by
  cases a; cases b
  simp_all

section QA
variable {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node) (b : Bool)

theorem qa_local :
    ∃ n0 b0, n0.vproof = node.vproof ∧
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
          tr node).vproof =
      (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
          n0 b0).vproof := by
  refine ⟨if AbstractRelayedVote.RetireOk node tr then node else
      { node with send := none }, _, by split <;> rfl, rfl⟩

theorem qa_retiring (hr : AbstractRelayedVote.Retiring time tr) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node b).vproof = none := by
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hr, ↓reduceIte]

theorem qa_keep (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (h : node.vproof.isSome) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node b).vproof = node.vproof := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk
    split
    · rintro ⟨-, h2, -⟩; cases hv : node.vproof <;> simp_all
    · exact id
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte, hw]
  split_ifs <;> (try split) <;> (try split) <;> simp

theorem qa_interrupt (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hns : ∀ v pf, ctx.interrupt () ≠ .send v pf) (h0 : node.vproof = none) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node b).vproof =
      match ctx.interrupt () with
      | .wake pf v o => some (pf, v, o)
      | _ => none := by
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  have hs : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]
    rintro ⟨-, -, h3⟩
    split at h3
    · rename_i v pf heq; exact hns v pf heq
    · exact h3
  have hm : ¬ AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  have hmc : ¬ AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec
      ex size node tr := by
    unfold AbstractRelayedVote.MessageCertificateDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  by_cases hw : AbstractRelayedVote.InterruptWakeOk node tr
  · simp only [hw, ↓reduceIte]
    split
    next d' ctx' l' hb' =>
      rw [hb]
          at hb'; simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨rfl, rfl, rfl⟩ := hb'
      split <;> simp_all
    · rename_i hn; rw [hb] at hn; simp at hn
  · simp only [hw, hs, hm, hmc, ↓reduceIte]
    have : ¬ ∃ pf v o, ctx.interrupt () = .wake pf v o := by
      rintro ⟨pf, v, o, he⟩
      apply hw
      unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp [he, h0]
    split
    · rename_i pf v o he; exact absurd ⟨pf, v, o, he⟩ this
    · exact h0

theorem qa_interrupt_some (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (hb : tr.base = .local_ d ctx .interrupt) (h0 : node.vproof = none)
    (hn : ctx.interrupt () = .noop) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node b).vproof = none := by
  rw [qa_interrupt vv crypto codec send ex size time tr node b hnr d ctx hb
    (fun v pf h => by rw [hn] at h; cases h) h0, hn]

theorem qa_timeout (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (t : Time) (hb : tr.base = .local_ d ctx (.timeout t)) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node b).vproof = node.vproof := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  have hmc : ¬ AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec
      ex size node tr := by
    unfold AbstractRelayedVote.MessageCertificateDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, hmc, ↓reduceIte]

theorem qa_msg_reject (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hn : ¬ AbstractRelayedVote.AcceptVoteHelper codec
      (HotStuffRoundAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (hn' : ¬ AbstractRelayedVote.AcceptCertificateMessageHelper codec
      (HotStuffRoundAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node b).vproof = node.vproof := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]; exact hn
  have hmc : ¬ AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec
      ex size node tr := by
    unfold AbstractRelayedVote.MessageCertificateDormantOk; rw [hb]; exact hn'
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, hmc, ↓reduceIte]

theorem qa_msg_accept (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (ha : AbstractRelayedVote.AcceptVoteHelper codec
      (HotStuffRoundAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg
      (EnumeratedNetwork.signMessages crypto ps src)) (h0 : node.vproof = none)
    (hu : (ctx.unseal_
      (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps
          src)).get!.proof.get!
      ()).isSome) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
        node b).vproof.isSome := by
  exact absurd ha.2.2.2.2.2 (by rw [h0]; simp)

theorem qa_msg_cert (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (ha : AbstractRelayedVote.AcceptCertificateMessageHelper codec
      (HotStuffRoundAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (hn : ¬ AbstractRelayedVote.AcceptVoteHelper codec
      (HotStuffRoundAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
        node b).vproof.isSome := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]; exact hn
  have hmc : AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec
      ex size node tr := by
    unfold AbstractRelayedVote.MessageCertificateDormantOk; rw [hb]; exact ha
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, hmc, ↓reduceIte]
  split
  next d' ctx' cr' src' lmsg' ps' msg sigs hb' he => split <;> simp_all
  next hn2 =>
    exact (hn2 d ctx cr src lmsg ps lmsg
        (EnumeratedNetwork.signMessages crypto ps src)
      hb (by rw [hb]; rfl)).elim

theorem qa_accept_vproof {codec : Codec.Bytes Message}
    {pfc : RelayedVoteAPI.CheckViewProofQ}
    {vv : AbstractRelayedVote.PrivateCall Private}
    {params : AbstractRelayedVote.Parameters} {priv : Private} {size : NodeID}
    {n m : AbstractRelayedVote.Node} {d : Nat} {msg : Runtime.Message}
    {sigs : List Signature} (hv : n.vproof = m.vproof) :
    AbstractRelayedVote.AcceptVoteHelper codec pfc vv params priv size n d msg
        sigs ↔
      AbstractRelayedVote.AcceptVoteHelper codec pfc vv params priv size m
        d msg sigs := by
  unfold AbstractRelayedVote.AcceptVoteHelper; rw [hv]

theorem qa_accept_cert_vproof {codec : Codec.Bytes Message}
    {pfc : RelayedVoteAPI.CheckViewProofQ}
    {vv : AbstractRelayedVote.PrivateCall Private}
    {params : AbstractRelayedVote.Parameters} {priv : Private} {size : NodeID}
    {n m : AbstractRelayedVote.Node} {d : Nat} {msg : Runtime.Message}
    {sigs : List Signature} (hv : n.vproof = m.vproof) :
    AbstractRelayedVote.AcceptCertificateMessageHelper codec pfc vv params priv
        size n d msg sigs ↔
      AbstractRelayedVote.AcceptCertificateMessageHelper codec pfc vv params
        priv size m d msg sigs := by
  unfold AbstractRelayedVote.AcceptCertificateMessageHelper; rw [hv]

end QA

theorem broken_edgeInvar_next_core {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : EdgeInvar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c)))
          st tr.base qy) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    EdgeInvar crypto codec st' := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st'
  obtain ⟨hv1, hv2, hv3, hl1, hl2, hl3, hsm⟩ := h1
  obtain ⟨hppP, hpP, hpcP, hcP, -, -⟩ :=
    leader_next pcall crypto codec ctx0 st tr qy
  have hsm' := seqHonest_next pcall crypto codec ctx0 st tr qy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st'.extra.first.params.view = st'.extra.second.pp.params.view
    rw [show st'.extra.first.params = _ from hppP,
      show st'.extra.second.pp.params = _ from hpP]; exact hv1
  · show st'.extra.first.params.view = st'.extra.second.p.params.view
    rw [show st'.extra.first.params = _ from hppP,
      show st'.extra.second.p.params = _ from hpcP]; exact hv2
  · show st'.extra.first.params.view = st'.extra.second.c.params.view
    rw [show st'.extra.first.params = _ from hppP,
      show st'.extra.second.c.params = _ from hcP]; exact hv3
  · show st'.extra.first.params.leader0 = st'.extra.second.pp.params.leader0
    rw [show st'.extra.first.params = _ from hppP,
      show st'.extra.second.pp.params = _ from hpP]; exact hl1
  · show st'.extra.first.params.leader0 = st'.extra.second.p.params.leader0
    rw [show st'.extra.first.params = _ from hppP,
      show st'.extra.second.p.params = _ from hpcP]; exact hl2
  · show st'.extra.first.params.leader0 = st'.extra.second.c.params.leader0
    rw [show st'.extra.first.params = _ from hppP,
      show st'.extra.second.c.params = _ from hcP]; exact hl3
  · show 0 < Partition.count (AbstractHotStuffRound.seqHonest st'.nodes)
    rw [show AbstractHotStuffRound.seqHonest st'.nodes = _ from hsm']
    exact hsm

theorem sane_edge {P1 P2 P3 P4 Message Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State P1 P2 P3 P4) (h1 : Sane st) :
    EdgeInvar crypto codec st := by
  obtain ⟨-, -, -, -, -, v1, v2, v3, l1, l2, l3, -, -, -, -, hc, -⟩ := h1
  exact ⟨v1, v2, v3, l1, l2, l3, hc⟩

theorem broken_node_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)
    (h1 : EdgeInvar crypto codec st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome) (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st
          tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h5 : ¬ (Invar crypto codec st ∧ LatchStep st tr)) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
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
    interpretNode codec st' id st'.nodes[id]!.get! =
      AbstractHotStuffRound.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!) := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN :
      AbstractHotStuffRound.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  by_cases hid : id = d
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show interpretNodeHelper st'.nodes[id]!.get! =
        interpretNodeHelper st.nodes[id]!.get!
    rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; exact Ne.symm hid)]
  subst hid
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h3 id c l hb h2
  set node := st.nodes[id]!.get! with hnode
  have hbr : AbstractHotStuffRound.Broken ast.extra
      (interpretNodeHelper node) atr := by
    unfold AbstractHotStuffRound.Broken
    by_cases hs : Sane st
    · right
      refine ⟨by rw [hatr, hb]; trivial, ?_⟩
      have hnl : ¬ LatchStep st tr := fun hl => h5 ⟨hs, hl⟩
      unfold LatchStep at hnl
      rw [hb] at hnl
      simp only [not_imp] at hnl
      obtain ⟨⟨-, -, hr⟩, hnr⟩ := hnl
      unfold AbstractHotStuffRound.RetireOk
      rw [hatr, hb]
      intro h
      exact hnr (h (decide_eq_true hr))
    · left
      show decide (¬ Sane st) = true
      exact decide_eq_true hs
  set sp := AbstractHotStuffRound.proxy c.unseal_
    (interpretPrivateCall pcall0 codec)
    crypto ast (interpretNodeHelper node) with hsp
  set R := AbstractHotStuffRound.nextNodeRule
        (interpretPrivateCall pcall0 codec) crypto codec sp atr with hR
  have hAN : AbstractHotStuffRound.nextNodeLocal
      (interpretPrivateCall pcall0 codec) crypto
      codec sp atr = { R with
        pcert := atr.abs.pcert
        pccert := atr.abs.pccert
        ccert := atr.abs.commit
        pvote := atr.abs.pvote
        pcvote := atr.abs.pcvote
        cvote := atr.abs.cvote
        retired := atr.abs.retired
        vproof := atr.abs.vproof } := by
    unfold AbstractHotStuffRound.nextNodeLocal
    have : AbstractHotStuffRound.Broken sp.extra sp.node atr := hbr
    simp only [this, not_true_eq_false, ↓reduceIte]
    rfl
  rw [hAN]
  have hlen' :
      st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  have hs' : st'.nodes[id]!.isSome := by rw [hN, nextNodes_isSome]; exact h2.2
  have hcond : id < st'.nodes.length ∧ st'.nodes[id]!.isSome :=
      ⟨by rw [hlen']; exact h2.1, hs'⟩
  have hfld : ∀ {A : Type} (f : Node → A) (dflt : A),
      (match tr.base with
        | .local_ dest _ _ => if dest < st'.nodes.length ∧
                               st'.nodes[dest]!.isSome then
            f st'.nodes[dest]!.get! else dflt
        | .global _ => dflt) = f st'.nodes[id]!.get! := by
    intro A f dflt
    rw [hb]; simp only [hcond, and_self, ↓reduceIte]
  apply q_absNode_ext
  · exact (hfld (fun n => (interpretNodeHelper n).vproof) none).symm
  · exact (hfld (fun n => (interpretNodeHelper n).pcert) none).symm
  · exact (hfld (fun n => (interpretNodeHelper n).pccert) none).symm
  · exact (hfld (fun n => n.second.c.recv) none).symm
  ·
    have hprecv : atr.abs.precv = st'.nodes[id]!.get!.first.recv :=
      hfld (fun n => n.first.recv) none
    show _ = R.precv
    rw [hR, abs_nextNodeRule_precv _ _ _ _ _ id c l (by rw [hatr, hb])]
    have hRpp : st'.nodes[id]!.get!.first.recv =
        (_root_.AbstractPreprepare.nextNodeRule crypto
            (codecPP codec) pcall.first
        st.extra.first (decide (LeaderOkC st)) (leader st) st.time
        (transition1 crypto codec tr ctx0 (some q)) node.first).recv := by
      rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb
        h2, getElem!_def, List.getElem?_set_self h2.1, Option.get!_some]
      exact preprepare_nextNodeLocal_recv_rule _ _ _ _ _ _ _ _ _
    have hsn : sp.node.precv = node.first.recv := rfl
    have hspt : sp.time = st.time := rfl
    show st'.nodes[id]!.get!.first.recv = _
    rw [hsn, hprecv, hRpp, hspt]
    by_cases hret : AbstractHotStuffRound.Retiring st.time atr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hret)]
      have hr1 : _root_.AbstractPreprepare.Retiring st.time
          (transition1 crypto codec tr ctx0 (some q)) :=
        (transition1_retiring crypto codec tr ctx0 q id c l st hb).2
          ((q_abs_retiring_iff st tr atr hatr).1 hret)
      obtain ⟨l1, hl1, -⟩ :=
        sumLockstep1_local codec id (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
      have hb1 : (transition1 crypto codec tr ctx0 (some q)).base = .local_ id
          (HotStuffRoundImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
                c).first l1 := by
        rw [transition1_local crypto codec tr ctx0 q id c l hb, hl1]
      exact preprepare_nextNodeRule_retiring _ _ _ _ _ _ _ _ _ id _ l1 hb1 hr1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hret)]
    have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) :=
      fun h => hret ((q_abs_retiring_iff st tr atr hatr).2
        ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h))
    by_cases hr : node.first.recv.isSome
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      rcases preprepare_nextNodeRule_cases crypto (codecPP codec) pcall.first
          st.extra.first _ _ _ (transition1 crypto codec tr ctx0 (some q))
            node.first hnr1 with hk | ⟨h0, -⟩
      · rw [hk]
      · rw [h0] at hr; simp at hr
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      rcases preprepare_nextNodeRule_cases crypto (codecPP codec) pcall.first
          st.extra.first _ _ _
          (transition1 crypto codec tr ctx0 (some q)) node.first hnr1 with
        hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, hev, hacc, hrec⟩
      · rw [hk, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hr]))]
      · rw [hrec]
        have hctx : ctx1.unseal_ = c.unseal_ := by
          rw [transition1_local crypto codec tr ctx0 q id c l hb] at hb1
          obtain ⟨l', hl', -⟩ :=
            sumLockstep1_local codec id (HotStuffRoundImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
          rw [hl'] at hb1
          simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
          rw [← hb1.2.1]; rfl
        have hu := hacc.2.2.2.1
        rw [hctx] at hu
        have hb1' := hb1
        rw [transition1_local crypto codec tr ctx0 q id c l hb] at hb1'
        obtain ⟨l', hl', hl''⟩ :=
          sumLockstep1_local codec id (HotStuffRoundImplementation.context
          codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
        rw [hl'] at hb1'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1'
        obtain ⟨hd1, -, hl1⟩ := hb1'
        subst hd1
        rw [hb1, ← hl1] at hev
        rw [hctx] at hacc
        rcases hl'' with rfl | rfl
        · rcases hlm : l' with t | _ | ⟨cr, src, lmsg, ps⟩
          · rw [hlm] at hev; simp [EnumeratedNetwork.transitionEvent] at hev
          · rw [hlm] at hev; simp [EnumeratedNetwork.transitionEvent] at hev
          rw [hlm] at hev
          simp only [EnumeratedNetwork.transitionEvent,
            Runtime.Event.message.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          obtain ⟨m, hm⟩ := decode1_preprepare codec lmsg hacc.1
          have hpp :=
            q_interpretPreprepareProof_some' codec (applyCodec pcall0 codec)
            c.unseal_ st id lmsg (EnumeratedNetwork.signMessages crypto ps src)
              m h2 hm hacc
          have hpp' : (interpretPrivateCall pcall0 codec).pproof c.unseal_
              sp.extra.priv id lmsg
              (EnumeratedNetwork.signMessages crypto ps src) =
              some ((applyCodec pcall0 codec).first.decode lmsg).get! := hpp
          have had : AbstractHotStuffRound.PrecvAdopted
              (interpretPrivateCall pcall0 codec) crypto sp atr := by
            unfold AbstractHotStuffRound.PrecvAdopted
            rw [hatr, hb, hlm]
            dsimp only
            rw [hprecv, hRpp, hrec]
            simp only [Option.get!_some]
            exact ⟨hpp', by simpa using hu, by simp [hctx]⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, had⟩)]
        · simp [EnumeratedNetwork.transitionEvent] at hev
  · exact (hfld (fun n => (interpretNodeHelper n).pvote) none).symm
  · exact (hfld (fun n => (interpretNodeHelper n).pcvote) none).symm
  · exact (hfld (fun n => (interpretNodeHelper n).cvote) none).symm
  · have : atr.abs.retired = (match tr.base with
        | .local_ dest _ _ => decide (dest < st'.nodes.length ∧
                               st'.nodes[dest]!.isSome) &&
            (interpretNodeHelper st'.nodes[dest]!.get!).retired
        | .global _ => false) := rfl
    rw [this, hb]
    simp only [hcond]
    rfl

theorem broken_nextExtra {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : EdgeInvar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st
          tr.base qy)
    (h3 : ¬ (Invar crypto codec st ∧ LatchStep st tr)) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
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
    let avv := interpretPrivateCall pcall0
    EdgeInvar crypto codec st' ∧
    interpretExtraState codec st' = AbstractHotStuffRound.nextBase
      (avv codec) crypto codec ast atr := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st' avv
  refine ⟨broken_edgeInvar_next_core pcall0 crypto cparams codec st tr qy h1 h2,
      ?_⟩
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  have hatr : atr.base = tr.base := rfl
  have hmono :
        (∀ cert, AbstractRelayedVote.CheckCertificateMonotonicAt
          pcall.second.pp.certx st.extra.second.pp.priv
          st'.extra.second.pp.priv cert) ∧
        (∀ cert, AbstractRelayedVote.CheckCertificateMonotonicAt
          pcall.second.p.certx st.extra.second.p.priv
          st'.extra.second.p.priv cert) ∧
        (∀ cert, AbstractRelayedVote.CheckCertificateMonotonicAt
          pcall.second.c.certx st.extra.second.c.priv
          st'.extra.second.c.priv cert) := by
    replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
      (nextNodes crypto codec ctx0 pcall st tr qy) := hE
    by_cases hv : (match tr.base with
        | .local_ d _ _ => d < st.nodes.length ∧ st.nodes[d]!.isSome
        | .global _ => False) ∧ qy.isSome
    · obtain ⟨hv, hq⟩ := hv
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
      rcases hb : tr.base with g | ⟨d, c, l⟩
      · rw [hb] at hv; exact hv.elim
      · rw [hb] at hv
        rw [nextExtra_local pcall crypto codec ctx0 st tr q _ d c l hb hv] at hE
        rw [hE]
        exact ⟨fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ cert,
          fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ cert,
          fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ cert⟩
    · rw [nextExtra_noop pcall crypto codec ctx0 st tr qy _ hv] at hE
      rw [hE]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  ·
    obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    have hn' : st'.nodes = st.nodes := hn
    have he' : st'.extra = st.extra := he
    have hns : ¬ Sane st :=
        fun hs => h3 ⟨hs, by unfold LatchStep; rw [hb]; trivial⟩
    have hico : ¬ InterpretContextOk st := fun h => hns h.1
    have hNB : AbstractHotStuffRound.nextBase (avv codec) crypto codec ast atr =
        { ast.extra with ctxok := ast.extra.ctxok || atr.abs.ctxok,
                         broken := ast.extra.broken && atr.abs.broken } := by
      show (match atr.base with | .global _ => _ | .local_ _ _ _ => _) = _
      rw [hatr, hb]
    rw [hNB]
    have hL : leader st' = leader st := by unfold leader; rw [hn', he']
    refine q_abs_extra_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show
        ({ leader0 := st'.extra.first.params.leader0, view :=
            st'.extra.first.params.view } :
        AbstractHotStuffRound.Parameters) = _
      rw [he']; rfl
    · show interpretPrivate st' = interpretPrivate st
      unfold interpretPrivate; rw [hL, hn', he']
    · show interpretSend st' = interpretSend st
      unfold interpretSend LeaderOkA RetiredAt; rw [hL, hn', he']
    · show decide (InterpretContextOk st') =
        (decide (InterpretContextOk st) || decide (InterpretContextOk st'))
      simp [hico]
    · show decide (InterpretProtocolStable st') =
          decide (InterpretProtocolStable st)
      unfold InterpretProtocolStable InterpretProtocolStableLive LeaderOkA
        RetiredAt CertAtLeaderPrepare CertAtLeaderPrecommit CertAtLeaderCommit
      rw [hL, hn', he']
    · show interpretDeadline st'.delay st'.extra st'.nodes =
          interpretDeadline st.delay st.extra st.nodes
      rw [hn', he',
          show st'.delay = st.delay from
            (next_nodes_extra pcall crypto codec ctx0 st tr qy).2.2]
    · show decide (¬ Sane st') = (decide (¬ Sane st) && decide (¬ Sane st'))
      simp only [hns, not_false_eq_true, decide_true, Bool.true_and]
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · have hq :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
    subst hq
    have hst : st' = st :=
        next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
    have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) :=
      fun h => hd ((interpretNodes_valid codec st d).mp h)
    have hNB : AbstractHotStuffRound.nextBase (avv codec) crypto codec ast
        atr = ast.extra := by
      rw [AbstractHotStuffRound.nextBase_old]
      show (match atr.base with | .global _ => _ | .local_ _ _ _ => _) = _
      rw [hatr, hb]
      exact ite_eq_left_of_eq_true _ _ (eq_true hd')
    rw [hNB]
    show interpretExtraState codec st' = interpretExtraState codec st
    rw [hst]
  have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome :=
      (interpretNodes_valid codec st d).mpr hd
  set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
    ast.nodes[d]!.get!
    with hsp
  have hNB : AbstractHotStuffRound.nextBase (avv codec) crypto codec ast atr =
      AbstractHotStuffRound.nextExtra (avv codec) crypto codec sp
        (AbstractHotStuffRound.summarize
          (AbstractHotStuffRound.nextNodes (avv codec) crypto codec ast
              atr) c.unseal_) atr := by
    rw [AbstractHotStuffRound.nextBase_old]
    show (match atr.base with | .global _ => _ | .local_ _ _ _ => _) = _
    rw [hatr, hb]
    exact ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hd'))
  rw [hNB]
  have hnode : ast.nodes[d]!.get! = interpretNodeHelper st.nodes[d]!.get! := by
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.get! = _
    rw [getElem!_interpretNodes]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.2
    rw [hn]; rfl
  have hbr : AbstractHotStuffRound.Broken sp.extra sp.node atr := by
    show AbstractHotStuffRound.Broken ast.extra ast.nodes[d]!.get! atr
    rw [hnode]
    unfold AbstractHotStuffRound.Broken
    by_cases hs : Sane st
    · right
      refine ⟨by rw [hatr, hb]; trivial, ?_⟩
      have hnl : ¬ LatchStep st tr := fun hl => h3 ⟨hs, hl⟩
      unfold LatchStep at hnl
      rw [hb] at hnl
      simp only [not_imp] at hnl
      obtain ⟨⟨-, -, hr⟩, hnr⟩ := hnl
      unfold AbstractHotStuffRound.RetireOk
      rw [hatr, hb]
      intro h
      exact hnr (h (decide_eq_true hr))
    · left
      show decide (¬ Sane st) = true
      exact decide_eq_true hs
  have hcg : (sp.extra.ctxok && decide
      (AbstractHotStuffRound.ValidContextExtra sp.extra
      c.unseal_ ∧ sp.xz.validContext = true ∧
        AbstractHotStuffRound.RetireOk sp.node atr))
      = false := by
    cases hok : sp.extra.ctxok
    · rfl
    · have hico : InterpretContextOk st := by
        have : sp.extra.ctxok = decide (InterpretContextOk st) := rfl
        rw [this] at hok; exact of_decide_eq_true hok
      simp only [Bool.true_and, decide_eq_false_iff_not, not_and]
      intro _ _ hro
      rcases hbr with hb' | ⟨-, hb'⟩
      · have : sp.extra.broken = decide (¬ Sane st) := rfl
        rw [this] at hb'
        exact absurd hico.1 (of_decide_eq_true hb')
      · exact hb' hro
  unfold AbstractHotStuffRound.nextExtra
  rw [hatr, hb]
  dsimp only
  refine q_abs_extra_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨hp, -⟩ := leader_next pcall crypto codec ctx0 st tr qy
    show
      ({ leader0 := st'.extra.first.params.leader0, view :=
          st'.extra.first.params.view } :
      AbstractHotStuffRound.Parameters) =
      { leader0 := st.extra.first.params.leader0, view :=
          st.extra.first.params.view }
    rw [show st'.extra.first.params = st.extra.first.params from hp]
  · show _ = if _ then _ else _
    rw [ite_eq_left_of_eq_true _ _ (eq_true ?_)]
    · rfl
    exact ⟨fun cert => hmono.1 cert, fun cert => hmono.2.1 cert,
      fun cert => hmono.2.2 cert⟩
  · show interpretSend st' = if AbstractHotStuffRound.Broken sp.extra
        sp.node atr then _ else _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hbr)]; rfl
  · show decide (InterpretContextOk st') = (_ || _)
    rw [hcg]; rfl
  · show decide (InterpretProtocolStable st') =
        decide (AbstractHotStuffRound.NextProtocolStable _ _ _ sp atr _)
    unfold AbstractHotStuffRound.NextProtocolStable
    rw [hatr, hb]
    simp only [hcg, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
    show _ = decide (decide (InterpretProtocolStable st') = true)
    simp
  · show interpretDeadline st'.delay st'.extra st'.nodes = if !_ then _ else _
    rw [hcg]
    simp only [Bool.not_false, ↓reduceIte]
    rfl
  · show decide (¬ Sane st') =
        (decide (AbstractHotStuffRound.Broken sp.extra sp.node atr) && _)
    rw [decide_eq_true hbr]; rfl

theorem broken_edgeInvar_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : EdgeInvar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c)))
          st tr.base qy) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    EdgeInvar crypto codec st' :=
  broken_edgeInvar_next_core pcall0 crypto cparams codec st tr qy h1 h2

theorem broken_task {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (atask : AbstractHotStuffRound.Task) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : EdgeInvar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st
          tr.base qy)
    (h3 : ¬ (Invar crypto codec st ∧ LatchStep st tr)) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
      interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    AbstractHotStuffRound.Fair ((interpretPrivateCall pcall0) codec) crypto
      codec atask ast atr := by
  intro ast atr
  show AbstractHotStuffRound.FairHelper _ crypto codec atask ast atr
  rw [AbstractHotStuffRound.fairHelper_old]
  unfold AbstractHotStuffRound.FairProxy
  dsimp only
  split_ifs with ht
  · intro ⟨_, _, _, _, _, _, _, hok, _, hvl⟩
    have hok' : InterpretContextOk st := by
      have : ast.extra.ctxok = decide (InterpretContextOk st) := rfl
      rw [this] at hok; exact of_decide_eq_true hok
    have hnl : ¬ LatchStep st tr := fun hl => h3 ⟨hok'.1, hl⟩
    unfold LatchStep at hnl
    have hab : atr.base = tr.base := rfl
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw [hb] at hnl; exact absurd trivial hnl
    rw [hb] at hnl
    simp only [not_imp] at hnl
    obtain ⟨⟨hd1, hd2, hr⟩, hnr⟩ := hnl
    have hvl' := of_decide_eq_true hvl
    rw [hab, hb] at hvl'
    have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome :=
      (interpretNodes_valid codec st d).mpr ⟨hd1, hd2⟩
    obtain ⟨-, -, -, -, -, hnret⟩ := hvl' hd'
    exfalso; apply hnret
    show (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[d]!.get!.retired = true
    rw [getElem!_interpretNodes]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd2
    rw [hn] at hr ⊢
    exact decide_eq_true hr

end HotStuffRoundRestriction
