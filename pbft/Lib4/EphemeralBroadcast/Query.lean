import Lib4.EphemeralBroadcast.Extra

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralBroadcastRestriction

theorem sn_transition1 {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) →
      qy = none) : AbstractProtocol3.transition1 codec ctx0 st
      (⟨ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
        crypto codec
        ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
          (ExtraTransition P1 P2 P3)) =
      transition1 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp
        only [AbstractProtocol3.transition1, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, transition1, hd]
      cases qy <;> rfl
    · have := hq d c l rfl hd
      subst this
      simp
        only [AbstractProtocol3.transition1, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, transition1, hd]
      simp

theorem sn_transition2 {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) →
      qy = none) : AbstractProtocol3.transition2 codec ctx0 st
      (⟨ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
        crypto codec
        ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
          (ExtraTransition P1 P2 P3)) =
      transition2 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp
        only [AbstractProtocol3.transition2, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, transition2, hd]
      cases qy <;> rfl
    · have := hq d c l rfl hd
      subst this
      simp
        only [AbstractProtocol3.transition2, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, transition2, hd]
      simp

theorem sn_transition3 {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) →
      qy = none) : AbstractProtocol3.transition3 codec ctx0 st
      (⟨ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
        crypto codec
        ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
          (ExtraTransition P1 P2 P3)) =
      transition3 crypto codec tr ctx0 qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp
        only [AbstractProtocol3.transition3, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, transition3, hd]
      cases qy <;> rfl
    · have := hq d c l rfl hd
      subst this
      simp
        only [AbstractProtocol3.transition3, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, transition3, hd]
      simp

theorem sn_transition1_base {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition1 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition1, hb]
  obtain ⟨l', h, -⟩ := lockstep1_local codec d (match qy with
      | some q => EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c l)) q c
      | none => ctx0) l
  exact ⟨_, l', h⟩

theorem sn_transition2_base {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition2 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition2, hb]
  obtain ⟨l', h, -⟩ := lockstep2_local codec d (match qy with
      | some q => EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c l)) q c
      | none => ctx0) l
  exact ⟨_, l', h⟩

theorem sn_transition3_base {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    ∃ c' l', (transition3 crypto codec tr ctx0 qy).base = .local_ d c' l' := by
  simp only [transition3, hb]
  obtain ⟨l', h, -⟩ := lockstep3_local codec d (match qy with
      | some q => EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c l)) q c
      | none => ctx0) l
  exact ⟨_, l', h⟩

theorem sn_lockstep1_msg {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (t : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce) (d : Nat) (c : C1)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep1 codec t = .local_ d c
        (.message cr src msg ps)) :
    ∃ m, codec.dec msg = some (.preprepare m) := by
  unfold AbstractProtocol3.lockstep1 at h
  rcases t with g | ⟨d', c', l⟩
  · simp at h
  · cases l with
    | message cr' src' msg' ps' =>
      dsimp only at h
      split_ifs at h with h1
      · simp only [EnumeratedNetwork.Transition.local_.injEq,
            EnumeratedNetwork.LocalTransition.message.injEq] at h
        obtain ⟨-, -, -, -, rfl, -⟩ := h
        revert h1
        rcases codec.dec msg' with _ | (m | m | m) <;> simp
      · simp at h
    | _ => simp at h

theorem sn_pref_node_local_codec {M1 M2 M3 Private Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (lok : Bool) (leader : NodeID) (time : Time)
    (tr1 : AbstractPreprepare.Transition Private Nonce)
    (n : AbstractPreprepare.Node)
    (h : ∀ d c cr src msg ps, tr1.base = .local_ d c (.message cr src msg ps) →
      ∃ m, codec.dec msg = some (.preprepare m)) :
    AbstractPreprepare.nextNodeLocal crypto (AbstractProtocol3.codec1 codec)
        priv ex lok leader time tr1 n =
      AbstractPreprepare.nextNodeLocal crypto codec priv ex lok leader
        time tr1 n := by
  have hiff : AbstractPreprepare.MessageTransitionOk crypto
      (AbstractProtocol3.codec1 codec) priv
      ex lok n tr1 ↔ AbstractPreprepare.MessageTransitionOk crypto codec priv ex
        lok n tr1 := by
    obtain ⟨base, abs⟩ := tr1
    rcases base with g | ⟨d, c, l⟩
    · exact Iff.rfl
    · cases l with
      | message cr src msg ps =>
        obtain ⟨m, hm⟩ := h d c cr src msg ps rfl
        simp only [AbstractPreprepare.MessageTransitionOk,
          AbstractPreprepare.AcceptMessage, EnumeratedNetwork.transitionEvent]
        have : ((AbstractProtocol3.codec1 codec).dec msg).isSome = true := by
          show (AbstractProtocol3.decode1 codec.dec msg).isSome = true
          simp [AbstractProtocol3.decode1, hm]
        simp only [this, hm, Option.isSome_some]
      | _ => exact Iff.rfl
  unfold AbstractPreprepare.nextNodeLocal AbstractPreprepare.nextNodeRule
  simp only [hiff]

theorem leader_state1 {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    AbstractPreprepare.leader (AbstractProtocol3.state1 st) = leader st := by
  have hl : (AbstractProtocol3.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes1_spec st.nodes).symm
  unfold AbstractPreprepare.leader leader; rw [hl]; rfl

theorem leaderhonest_state1 {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    decide (∃ n, HonestNode (AbstractProtocol3.state1 st).nodes
        (AbstractPreprepare.leader (AbstractProtocol3.state1 st)) n) =
    decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
  have hl : (AbstractProtocol3.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes1_spec st.nodes).symm
  rw [decide_eq_decide, honestNode_iff_guard, leader_state1, hl]
  simp only [AbstractProtocol3.state1, getElem!_nodes1, Option.isSome_map]

theorem leaderOk_state1 {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    decide (AbstractPreprepare.LeaderOk (AbstractProtocol3.state1 st)) =
      decide (LeaderOkC st) := by
  rw [← leaderok_state1]
  rfl

theorem sn_node_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (id : NodeID) (n : Node) :
    AbstractProtocol3.node (Nonce := Nonce) codec ctx0
        (AbstractPreprepare.nextNode
            (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
            (AbstractProtocol3.codec1 codec))
        (AbstractEphemeralVote.nextNode
            (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
            (AbstractProtocol3.codec2 codec))
        (AbstractEphemeralVote.nextNode
            (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
            (AbstractProtocol3.codec3 codec)) st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) id n =
      if d = id then
        ⟨AbstractPreprepare.nextNodeLocal crypto codec
          (pcall0.pp (AbstractProtocol3.codec1 codec))
          st.extra.pp (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 qy) n.pp,
         AbstractEphemeralVote.nextNodeLocal
          (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
          (AbstractProtocol3.codec2 codec)
            (computePrepareSend st.nodes) st.extra.p
          st.nodes.length st.time (transition2 crypto codec tr ctx0 qy) n.p,
         AbstractEphemeralVote.nextNodeLocal
          (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
          (AbstractProtocol3.codec3 codec)
            (computeCommitSend st.nodes) st.extra.c
          st.nodes.length st.time (transition3 crypto codec tr ctx0 qy) n.c⟩
      else n := by
  simp only [AbstractProtocol3.node, AbstractPreprepare.nextNode,
      AbstractEphemeralVote.nextNode]
  rw [sn_transition1 crypto codec ctx0 st tr qy hq, sn_transition2 crypto codec
    ctx0 st tr qy hq, sn_transition3 crypto codec ctx0 st tr qy hq]
  obtain ⟨c1, l1, h1⟩ := sn_transition1_base crypto codec ctx0 tr qy d c l hb
  obtain ⟨c2, l2, h2⟩ := sn_transition2_base crypto codec ctx0 tr qy d c l hb
  obtain ⟨c3, l3, h3⟩ := sn_transition3_base crypto codec ctx0 tr qy d c l hb
  simp only [AbstractPreprepare.nextNodeHelper,
    AbstractEphemeralVote.nextNodeHelper, h1, h2, h3,
    AbstractProtocol3.state2, AbstractProtocol3.state3, computeSend_nodes2,
    computeSend_nodes3, ← AbstractProtocol3.nodes2_spec,
      ← AbstractProtocol3.nodes3_spec]
  by_cases hid : d = id
  · simp only [hid, ↓reduceIte]
    rw [leaderOk_state1, leader_state1]
    congr 1
    apply sn_pref_node_local_codec
    intro d' c' cr src msg ps hm
    revert hm
    simp only [transition1, hb]
    exact sn_lockstep1_msg codec _ d' c' cr src msg ps
  · simp only [hid, ↓reduceIte]

theorem sn_node_global {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g)
    (id : NodeID) (n : Node) :
    AbstractProtocol3.node (Nonce := Nonce) codec ctx0
        (AbstractPreprepare.nextNode
            (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
            (AbstractProtocol3.codec1 codec))
        (AbstractEphemeralVote.nextNode
            (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
            (AbstractProtocol3.codec2 codec))
        (AbstractEphemeralVote.nextNode
            (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
            (AbstractProtocol3.codec3 codec)) st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) id n = n := by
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

theorem sn_nextNodes {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none) :
    ProofBuilder.nextNodes (AbstractProtocol3.node (Nonce := Nonce) codec ctx0
          (AbstractPreprepare.nextNode
              (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
              (AbstractProtocol3.codec1 codec))
          (AbstractEphemeralVote.nextNode
              (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
              (AbstractProtocol3.codec2 codec))
          (AbstractEphemeralVote.nextNode
              (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
              (AbstractProtocol3.codec3 codec)))
        st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) =
      nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy := by
  apply List.ext_getElem?
  intro i
  rw [sn_nextNodes_gen]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hf : (AbstractProtocol3.node (Nonce := Nonce) codec ctx0
          (AbstractPreprepare.nextNode
              (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
              (AbstractProtocol3.codec1 codec))
          (AbstractEphemeralVote.nextNode
              (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
              (AbstractProtocol3.codec2 codec))
          (AbstractEphemeralVote.nextNode
              (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
              (AbstractProtocol3.codec3 codec))) st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) i = id :=
      funext fun n => sn_node_global pcall0 crypto codec ctx0 st tr qy g hb i n
    rw [← hb, hf, nextNodes_noop _ _ _ _ _ _ _ (by rw [hb]; exact id)]
    simp
  · have hf : ∀ i, d ≠ i → (AbstractProtocol3.node (Nonce := Nonce) codec ctx0
          (AbstractPreprepare.nextNode
              (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
              (AbstractProtocol3.codec1 codec))
          (AbstractEphemeralVote.nextNode
              (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
              (AbstractProtocol3.codec2 codec))
          (AbstractEphemeralVote.nextNode
              (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
              (AbstractProtocol3.codec3 codec))) st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) i = id := fun i hi =>
      funext fun n => by
        rw [sn_node_local pcall0 crypto codec ctx0 st tr qy hq d c l hb i n]
        simp only [hi, ↓reduceIte, id]
    rw [← hb]
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · rw [nextNodes_local _ _ _ _ _ _ _ d c l hb hd]
      by_cases hi : i = d
      · subst hi
        obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hd.2
        have h0 : st.nodes[i]? = some (some n0) := by
          rw [List.getElem?_eq_getElem hd.1]; rw
              [getElem!_pos st.nodes i hd.1] at hn0
          rw [hn0]
        rw [h0, List.getElem?_set_self hd.1, hn0]
        simp only [Option.map_some, Option.get!_some]
        rw [sn_node_local pcall0 crypto codec ctx0 st tr qy hq i c l hb i n0]
        simp only [↓reduceIte]
        rfl
      · rw [List.getElem?_set_ne (Ne.symm hi), hf i (Ne.symm hi)]
        simp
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
      · rw [hf i (Ne.symm hi)]
        simp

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

theorem sn_extra_noop {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none)
    (hnv : ∀ d c l, tr.base = .local_ d c l →
        ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome)) :
    AbstractProtocol3.extra (Nonce := Nonce) codec ctx0
        (AbstractPreprepare.nextBase
        (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
        (AbstractProtocol3.codec1 codec)) (AbstractEphemeralVote.nextBase
            (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
            (AbstractProtocol3.codec2 codec)) (AbstractEphemeralVote.nextBase
            (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
            (AbstractProtocol3.codec3 codec))
        st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) = st.extra := by
  simp only [AbstractProtocol3.extra, AbstractPreprepare.nextBase,
      AbstractEphemeralVote.nextBase]
  rw [sn_transition1 crypto codec ctx0 st tr qy hq, sn_transition2 crypto codec
    ctx0 st tr qy hq, sn_transition3 crypto codec ctx0 st tr qy hq]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractPreprepare.nextBaseHelper,
      AbstractEphemeralVote.nextBaseHelper,
      transition1, transition2, transition3, hb]
    rfl
  · have hd := hnv d c l hb
    obtain ⟨c1, l1, h1⟩ := sn_transition1_base crypto codec ctx0 tr qy d c l hb
    obtain ⟨c2, l2, h2⟩ := sn_transition2_base crypto codec ctx0 tr qy d c l hb
    obtain ⟨c3, l3, h3⟩ := sn_transition3_base crypto codec ctx0 tr qy d c l hb
    simp only [AbstractPreprepare.nextBaseHelper,
      AbstractEphemeralVote.nextBaseHelper, h1, h2, h3,
      ifHonest_eq_ite_get!, AbstractProtocol3.state1, AbstractProtocol3.state2,
      AbstractProtocol3.state3, sn_valid1, sn_valid2, sn_valid3, hd,
      ↓reduceIte]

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

theorem sn_pref_nextNodes {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractPreprepare.nextNodes crypto (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st)
        (transition1 crypto codec tr ctx0 qy) = AbstractProtocol3.nodes1
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition1_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol3.state1 st).nodes.length ∧
      (AbstractProtocol3.state1 st).nodes[d]!.isSome :=
        (sn_valid1 st.nodes d).mpr hd
  unfold AbstractPreprepare.nextNodes
  simp only [h1, ifHonest_eq_ite_get!]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [AbstractPreprepare.nextNodeHelper, h1, ↓reduceIte, sn_nodes1_set]
  rw [leaderOk_state1, leader_state1]
  congr 2
  · rw [sn_pref_node_local_codec]
    · rw [show (AbstractProtocol3.state1 st).nodes = AbstractProtocol3.nodes1
           st.nodes from rfl,
        nodes1_get]
      rfl
    intro d' c' cr src msg ps hm
    revert hm
    simp only [transition1, hb]
    exact sn_lockstep1_msg codec _ d' c' cr src msg ps

theorem sn_vote_nextNodes2 {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractEphemeralVote.nextNodes (pcall0.p (AbstractProtocol3.codec2 codec))
        crypto (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st)
        (transition2 crypto codec tr ctx0 qy) = AbstractProtocol3.nodes2
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition2_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol3.state2 st).nodes.length ∧
      (AbstractProtocol3.state2 st).nodes[d]!.isSome :=
        (sn_valid2 st.nodes d).mpr hd
  rw [AbstractEphemeralVote.nextNodes_old]
  simp only [h1]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [AbstractEphemeralVote.nextNodeHelper, h1,
      ↓reduceIte, sn_nodes2_set]
  congr 2
  rw [show (AbstractProtocol3.state2 st).nodes = AbstractProtocol3.nodes2
       st.nodes from rfl,
    nodes2_get, computeSend_nodes2, ← AbstractProtocol3.nodes2_spec]
  rfl

theorem sn_vote_nextNodes3 {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractEphemeralVote.nextNodes (pcall0.c (AbstractProtocol3.codec3 codec))
        crypto (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st)
        (transition3 crypto codec tr ctx0 qy) = AbstractProtocol3.nodes3
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr qy) := by
  obtain ⟨c1, l1, h1⟩ := sn_transition3_base crypto codec ctx0 tr qy d c l hb
  have hd1 : d < (AbstractProtocol3.state3 st).nodes.length ∧
      (AbstractProtocol3.state3 st).nodes[d]!.isSome :=
        (sn_valid3 st.nodes d).mpr hd
  rw [AbstractEphemeralVote.nextNodes_old]
  simp only [h1]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), nextNodes_local _ _ _ _ _
      _ _ d c l hb hd]
  simp only [AbstractEphemeralVote.nextNodeHelper, h1,
      ↓reduceIte, sn_nodes3_set]
  congr 2
  rw [show (AbstractProtocol3.state3 st).nodes = AbstractProtocol3.nodes3
       st.nodes from rfl,
    nodes3_get, computeSend_nodes3, ← AbstractProtocol3.nodes3_spec]
  rfl

theorem sn_allDelivered1 (nodes : List (Option Node)) :
    AbstractPreprepare.AllDelivered (AbstractProtocol3.nodes1 nodes) ↔
      AllPreprepareDelivered nodes := by
  unfold AbstractPreprepare.AllDelivered AllPreprepareDelivered
  refine forall_congr' fun i => ?_
  rw [forall_honestNode_iff_get!, sn_valid1, nodes1_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.pp.recv <;> simp

theorem sn_allDelivered2 (nodes : List (Option Node)) :
    AbstractEphemeralVote.AllDelivered (AbstractProtocol3.nodes2 nodes) ↔
      AllPrepareDelivered nodes := by
  unfold AllPrepareDelivered
  rw [AbstractEphemeralVote.allDelivered_iff]
  refine forall_congr' fun i => ?_
  rw [sn_valid2, nodes2_get]

theorem sn_allDelivered3 (nodes : List (Option Node)) :
    AbstractEphemeralVote.AllDelivered (AbstractProtocol3.nodes3 nodes) ↔
      AllCommitDelivered nodes := by
  unfold AllCommitDelivered
  rw [AbstractEphemeralVote.allDelivered_iff]
  refine forall_congr' fun i => ?_
  rw [sn_valid3, nodes3_get]

theorem sn_unanimous2 (nodes : List (Option Node)) (v : ViewValue) :
    AbstractEphemeralVote.UnanimousSend (AbstractProtocol3.nodes2 nodes)
      (some v) ↔ UnanimousPrepare nodes v := by
  unfold UnanimousPrepare
  rw [AbstractEphemeralVote.unanimousSend_iff]
  refine forall_congr' fun i => ?_
  rw [sn_valid2, nodes2_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.p.send <;> simp

theorem sn_unanimous3 (nodes : List (Option Node)) (v : ViewValue) :
    AbstractEphemeralVote.UnanimousSend (AbstractProtocol3.nodes3 nodes)
      (some v) ↔ UnanimousCommit nodes v := by
  unfold UnanimousCommit
  rw [AbstractEphemeralVote.unanimousSend_iff]
  refine forall_congr' fun i => ?_
  rw [sn_valid3, nodes3_get]
  refine imp_congr_right fun _ => ?_
  cases nodes[i]!.get!.c.send <;> simp

theorem sn_pick2 (nodes : List (Option Node)) :
    (if AbstractEphemeralVote.UnanimousSend (AbstractProtocol3.nodes2 nodes)
        (AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes2 nodes))
      then AbstractEphemeralVote.computeSend
            (AbstractProtocol3.nodes2 nodes) else none) =
    (if (computePrepareSend nodes).isSome ∧ UnanimousPrepare nodes
      (computePrepareSend nodes).get!
      then computePrepareSend nodes else none) := by
  rw [computeSend_nodes2]
  generalize computePrepareSend nodes = s
  cases s with
  | none => split_ifs <;> rfl
  | some v =>
    have := sn_unanimous2 nodes v
    split_ifs <;> simp_all

theorem sn_pick3 (nodes : List (Option Node)) :
    (if AbstractEphemeralVote.UnanimousSend (AbstractProtocol3.nodes3 nodes)
        (AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes3 nodes))
      then AbstractEphemeralVote.computeSend
            (AbstractProtocol3.nodes3 nodes) else none) =
    (if (computeCommitSend nodes).isSome ∧ UnanimousCommit nodes
      (computeCommitSend nodes).get!
      then computeCommitSend nodes else none) := by
  rw [computeSend_nodes3]
  generalize computeCommitSend nodes = s
  cases s with
  | none => split_ifs <;> rfl
  | some v =>
    have := sn_unanimous3 nodes v
    split_ifs <;> simp_all

theorem sn_validContext2 (nodes : List (Option Node))
    (ctx ctx' : EphemeralVoteAPI.Context) (h : ctx.unseal_ = ctx'.unseal_) :
    AbstractEphemeralVote.ValidContext (AbstractProtocol3.nodes2 nodes) ctx ↔
      ValidPrepareContext nodes ctx' := by
  unfold ValidPrepareContext
  rw [AbstractEphemeralVote.validContext_iff]
  refine forall_congr' fun i => ?_
  rw [sn_valid2, nodes2_get]
  simp only [AbstractEphemeralVote.ValidContextAt, ValidPrepareContextAt, h]

theorem sn_validContext3 (nodes : List (Option Node))
    (ctx ctx' : EphemeralVoteAPI.Context) (h : ctx.unseal_ = ctx'.unseal_) :
    AbstractEphemeralVote.ValidContext (AbstractProtocol3.nodes3 nodes) ctx ↔
      ValidCommitContext nodes ctx' := by
  unfold ValidCommitContext
  rw [AbstractEphemeralVote.validContext_iff]
  refine forall_congr' fun i => ?_
  rw [sn_valid3, nodes3_get]
  simp only [AbstractEphemeralVote.ValidContextAt, ValidCommitContextAt, h]

theorem sn_perturb2 {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (t : AbstractEphemeralVote.Transition P2 Nonce) :
    AbstractEphemeralVote.PerturbProtocolStable
      (AbstractProtocol3.state2 st) t ↔ PerturbPrepareProtocolStable st t := by
  obtain ⟨base, abs⟩ := t
  rcases base with g | ⟨d, c, l⟩
  · exact Iff.rfl
  · simp only [AbstractEphemeralVote.perturbProtocolStable_iff,
        PerturbPrepareProtocolStable]
    rw [show (AbstractProtocol3.state2 st).nodes = AbstractProtocol3.nodes2
         st.nodes from rfl]
    cases l with
    | message cr src msg ps =>
      simp only [nodes2_get]
      simp only [← AbstractProtocol3.nodes2_spec, getElem!_nodes2,
          Option.isSome_map]
      exact Iff.rfl
    | _ =>
      simp only [← AbstractProtocol3.nodes2_spec, getElem!_nodes2,
          Option.isSome_map]
      exact Iff.rfl

theorem sn_perturb3 {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (t : AbstractEphemeralVote.Transition P3 Nonce) :
    AbstractEphemeralVote.PerturbProtocolStable
      (AbstractProtocol3.state3 st) t ↔ PerturbCommitProtocolStable st t := by
  obtain ⟨base, abs⟩ := t
  rcases base with g | ⟨d, c, l⟩
  · exact Iff.rfl
  · simp only [AbstractEphemeralVote.perturbProtocolStable_iff,
        PerturbCommitProtocolStable]
    rw [show (AbstractProtocol3.state3 st).nodes = AbstractProtocol3.nodes3
         st.nodes from rfl]
    cases l with
    | message cr src msg ps =>
      simp only [nodes3_get]
      simp only [← AbstractProtocol3.nodes3_spec, getElem!_nodes3,
          Option.isSome_map]
      exact Iff.rfl
    | _ =>
      simp only [← AbstractProtocol3.nodes3_spec, getElem!_nodes3,
          Option.isSome_map]
      exact Iff.rfl

theorem sn_pref_nextExtra_interrupt {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend del : Bool)
    (dl : Option Time) (i1 i2 : PreprepareAPI.InterruptQ)
    (h : newsend = true → i1 () = i2 ()) :
    AbstractPreprepare.nextExtra ex stable time delay newsend del dl i1 =
      AbstractPreprepare.nextExtra ex stable time delay newsend del dl i2 := by
  cases newsend
  · funext r lr
    simp only [AbstractPreprepare.nextExtra, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
  · have : i1 = i2 := funext fun u => by cases u; exact h rfl
    rw [this]

theorem sn_leader1 {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    AbstractPreprepare.leader (AbstractProtocol3.state1 st) = leader st := by
  unfold AbstractPreprepare.leader leader
  rw [show (AbstractProtocol3.state1 st).nodes.length = st.nodes.length from
    (AbstractProtocol3.nodes1_spec st.nodes).symm]
  rfl

theorem sn_extra_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (q : Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractProtocol3.extra (Nonce := Nonce) codec ctx0
        (AbstractPreprepare.nextBase
        (pcall0.pp (AbstractProtocol3.codec1 codec)) crypto
        (AbstractProtocol3.codec1 codec)) (AbstractEphemeralVote.nextBase
            (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
            (AbstractProtocol3.codec2 codec)) (AbstractEphemeralVote.nextBase
            (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
            (AbstractProtocol3.codec3 codec))
        st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 (some q) tr.base, tr.abs⟩ :
            AbstractNetwork.Transition Context Nonce
            (ExtraTransition P1 P2 P3)) =
      nextExtra crypto codec ctx0 (applyCodec pcall0 codec) st tr (some q)
        (nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr
            (some q)) := by
  have hq : ∀ d' c' l', tr.base = .local_ d' c' l' →
      ¬ (d' < st.nodes.length ∧ st.nodes[d']!.isSome) → some q = none := by
    intro d' c' l' hb' hd'
    rw [hb] at hb'; cases hb'; exact absurd hd hd'
  simp only [AbstractProtocol3.extra, AbstractPreprepare.nextBase,
      AbstractEphemeralVote.nextBase]
  rw [sn_transition1 crypto codec ctx0 st tr _ hq, sn_transition2 crypto codec
    ctx0 st tr _ hq,
    sn_transition3 crypto codec ctx0 st tr _ hq, nextExtra_local _ _ _ _ _ _
      _ _ d c l hb hd]
  dsimp only
  set C := EphemeralBroadcastImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c with hC
  obtain ⟨l1, hl1, hl1'⟩ := lockstep1_local codec d C l
  obtain ⟨l2, hl2, hl2'⟩ := lockstep2_local codec d C l
  obtain ⟨l3, hl3, hl3'⟩ := lockstep3_local codec d C l
  have h1 : (transition1 crypto codec tr ctx0 (some q)).base =
      .local_ d C.pp l1 := by
    rw [transition1_local crypto codec tr ctx0 q d c l hb]; exact hl1
  have h2 : (transition2 crypto codec tr ctx0 (some q)).base =
      .local_ d C.p l2 := by
    rw [transition2_local crypto codec tr ctx0 q d c l hb]; exact hl2
  have h3 : (transition3 crypto codec tr ctx0 (some q)).base =
      .local_ d C.c l3 := by
    rw [transition3_local crypto codec tr ctx0 q d c l hb]; exact hl3
  have hd1 : d < (AbstractProtocol3.state1 st).nodes.length ∧
      (AbstractProtocol3.state1 st).nodes[d]!.isSome :=
        (sn_valid1 st.nodes d).mpr hd
  have hd2 : d < (AbstractProtocol3.state2 st).nodes.length ∧
      (AbstractProtocol3.state2 st).nodes[d]!.isSome :=
        (sn_valid2 st.nodes d).mpr hd
  have hd3 : d < (AbstractProtocol3.state3 st).nodes.length ∧
      (AbstractProtocol3.state3 st).nodes[d]!.isSome :=
        (sn_valid3 st.nodes d).mpr hd
  simp only [AbstractPreprepare.nextBaseHelper,
    AbstractEphemeralVote.nextBaseHelper, h1, h2, h3,
    ifHonest_eq_ite_get!, hd1, hd2, hd3, and_self,
    ↓reduceIte, leaderhonest_state1]
  rw [sn_pref_nextNodes pcall0 crypto codec ctx0 st tr _ d c l hb hd,
    sn_vote_nextNodes2 pcall0 crypto codec ctx0 st tr _ d c l hb hd,
    sn_vote_nextNodes3 pcall0 crypto codec ctx0 st tr _ d c l hb hd]
  congr 1
  · have ha1 : (transition1 crypto codec tr ctx0 (some q)).abs = tr.abs.pp := by
      rw [transition1_local crypto codec tr ctx0 q d c l hb]
    simp only [sn_leader1]
    simp only [AbstractProtocol3.state1, ha1, sn_allDelivered1]
    rw [sn_pref_nextExtra_interrupt _ _ _ _ _ _ _ C.pp.interrupt
      (EphemeralBroadcastImplementation.preprepareInterrupt c
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d C.pp l1)))]
    · congr
    intro hnew
    have hi := of_decide_eq_true hnew
    unfold AbstractPreprepare.InterruptTransitionOk at hi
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
    | timeout t => simp [AbstractProtocol3.lockstep1] at hl1
    | message cr src msg ps =>
      exact absurd hi5 (by
        simp [EphemeralBroadcastImplementation.context,
          EphemeralBroadcastImplementation.preprepareContext,
          EphemeralBroadcastImplementation.preprepareInterrupt,
            EnumeratedNetwork.transitionEvent])
  · have ha2 : (transition2 crypto codec tr ctx0 (some q)).abs = tr.abs.p := by
      rw [transition2_local crypto codec tr ctx0 q d c l hb]
    simp only [sn_perturb2]
    simp only [AbstractProtocol3.state2, ha2, sn_pick2, sn_allDelivered2]
    congr 1
    exact sn_pick2 st.nodes
  · have ha3 : (transition3 crypto codec tr ctx0 (some q)).abs = tr.abs.c := by
      rw [transition3_local crypto codec tr ctx0 q d c l hb]
    simp only [sn_perturb3]
    simp only [AbstractProtocol3.state3, ha3, sn_pick3, sn_allDelivered3]
    congr 1
    exact sn_pick3 st.nodes

theorem simplify_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)

    (h1 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let qyp := AbstractProtocol3.QueryOk
        (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
        (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
        (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :

    let pcall := applyCodec pcall0 codec

    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩

    let tickp := AbstractProtocol3.And_ spec1.Tickp spec2.Tickp spec3.Tickp
    let extra' := AbstractProtocol3.extra codec ctx0
        (spec1.extra' crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
        (spec2.extra' crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.extra' crypto (AbstractProtocol3.codec3 codec) pcall0.c)
    let node' := AbstractProtocol3.node codec ctx0
          (spec1.node' crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.node' crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.node' crypto (AbstractProtocol3.codec3 codec) pcall0.c)

    let brtr :=
      ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := brtr, abs := tr.abs }

    (match tr.base with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          node' st rtr dest st.nodes[dest]!.get! =
            (nextNodes crypto codec ctx0 pcall st tr qy)[dest]!.get!
      | .global _ => True) ∧
    ProofBuilder.next tickp extra' node' st rtr =
      EphemeralBroadcastRestriction.next pcall crypto codec ctx0 st tr qy := by
  have _ := ctx0
  clear ctx0
  dsimp only [AbstractPreprepare.spec, AbstractEphemeralVote.spec] at h1 ⊢
  generalize (⟨ProofBuilder.Sig.ctx0 (AbstractPreprepare.sig
      (Codec.Bytes M1 → AbstractPreprepare.PrivateCall P1) P1 M1),
    ProofBuilder.Sig.ctx0 (AbstractEphemeralVote.sig
      (Codec.Bytes M2 → AbstractEphemeralVote.PrivateCall P2) P2 M2),
    ProofBuilder.Sig.ctx0 (AbstractEphemeralVote.sig
      (Codec.Bytes M3 → AbstractEphemeralVote.PrivateCall P3) P3 M3)⟩ :
      Context) = K
  have hq : ∀ d c l, tr.base = .local_ d c l →
      ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) →
      qy = none := fun d c l hb hd =>
    (queryValidity_local crypto codec _ st tr.base qy d c l hb h1).2 hd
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
    have ht : AbstractProtocol3.And_ AbstractPreprepare.TickOk
        AbstractEphemeralVote.TickOk
        AbstractEphemeralVote.TickOk st ↔ TickOk st := Iff.rfl
    simp only [ProofBuilder.next, EphemeralBroadcastRestriction.next, hE, ht]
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
    · obtain ⟨q, rfl, -⟩ :=
          (queryValidity_local crypto codec _ st tr.base qy d c l hb h1).1 hd
      have hE := sn_extra_local pcall0 crypto codec K st tr q d c l hb hd
      simp only [ProofBuilder.next, hN, hE]
      simp only [hb, ProofBuilder.restrictTransition]
      simp
    · have hE := sn_extra_noop pcall0 crypto codec K st tr qy hq
        (by intro d' c' l' h; rw [hb] at h; cases h; exact hd)
      simp only [ProofBuilder.next, hN, hE]
      rw [nextExtra_noop _ _ _ _ _ _ _ _ (by rw [hb]; exact fun h => hd h.1)]
      simp only [hb, ProofBuilder.restrictTransition]
      simp

def QueryValidPre {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query) : Prop :=
  let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)

  Invar crypto codec st ∧
  AbstractProtocol3.QueryOk
      (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
      (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
      (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c) st id evt qy

theorem queryValidPre_unfold {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (id : NodeID) (evt : Event) (qy : Query)
    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    Invar crypto codec st ∧
    AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
      (pcall0.pp (AbstractProtocol3.codec1 codec))
      (AbstractProtocol3.state1 st) id evt qy.pp ∧
    AbstractEphemeralVote.QueryValidHelper
      (pcall0.p (AbstractProtocol3.codec2 codec))
      (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) id evt
        qy.p ∧ AbstractEphemeralVote.QueryValidHelper
      (pcall0.c (AbstractProtocol3.codec3 codec))
      (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st) id evt
        qy.c :=
  ⟨h1.1, h1.2.1, h1.2.2.1.1, h1.2.2.2.1⟩

theorem decode3_isSome {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (msg : Runtime.Message)
    (h : ((AbstractProtocol3.codec3 codec).dec msg).isSome) :
    (codec.dec msg).isSome := by
  revert h
  show (AbstractProtocol3.decode3 codec.dec msg).isSome → _
  unfold AbstractProtocol3.decode3
  cases codec.dec msg <;> simp

theorem commitReceiveTransitionOk_iff {M1 M2 M3 P1 P2 P3 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3) (hinv : NodesInvar st)
    (id : NodeID) (n : Node) (hid : id < st.nodes.length)
    (hn : st.nodes[id]! = some n) (evt : Event) :
    AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u
        (interpretPrivateCall pcall0 codec)
        (computeCommitSend st.nodes) st.nodes.length (interpretPrivate st)
        (interpretNodeHelper n) id evt ↔
      (match evt with
        | .message msg sigs =>
          AbstractEphemeralVote.AcceptCertificateHelper
            (AbstractProtocol3.codec3 codec)
            (EphemeralBroadcastAPI.checkViewProof u)
              (pcall0.c (AbstractProtocol3.codec3 codec))
            st.extra.c.priv (computeCommitSend st.nodes) st.nodes.length
              n.c id msg sigs
        | _ => False) := by
  have hni := hinv id ⟨hid, by simp [hn]⟩
  simp only [hn, Option.get!_some] at hni
  cases evt with
  | message msg sigs =>
    unfold AbstractEphemeralBroadcast.CommitReceiveTransitionOk
    simp only [interpretPrivateCall, interpretPhase, interpretPhaseHelper]
    have hcond : id < (interpretPrivate st).nodes.length ∧
        (interpretPrivate st).nodes[id]!.isSome :=
          ⟨hid, by simp [interpretPrivate, hn]⟩
    rw [ite_eq_left hcond]
    have hnode : (interpretPrivate st).nodes[id]!.get! =
        n := by simp [interpretPrivate, hn]
    simp only [hnode]
    have hpc : (applyCodec pcall0 codec).c =
        pcall0.c (AbstractProtocol3.codec3 codec) := rfl
    have hpn : (interpretPrivate st).nodes = st.nodes := rfl
    have hpcm : (interpretPrivate st).commit = st.extra.c.priv := rfl
    simp only [hpc, hpn, hpcm]
    by_cases hach : AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec3 codec)
        (EphemeralBroadcastAPI.checkViewProof u)
          (pcall0.c (AbstractProtocol3.codec3 codec))
        st.extra.c.priv (computeCommitSend st.nodes) st.nodes.length
          n.c id msg sigs
    · have hach' := hach
      obtain ⟨hs, ⟨hdec, -, -, -, -⟩, hvp, hrecv, -, hval⟩ := hach'
      rw [ite_eq_left hach]
      simp only [true_and]
      refine ⟨fun _ => hach, fun _ =>
          ⟨decode3_isSome codec msg hdec, hs, hval, ?_, ?_⟩⟩
      · intro hnone
        exfalso
        simp only [interpretNodeHelper] at hnone
        rw [hni.vproofEq, Option.isNone_iff_eq_none] at hnone
        rw [hnone] at hvp
        exact absurd hvp (by simp)
      · exact hrecv
    · rw [ite_eq_right hach]
      simp only [false_and, and_false]
      exact ⟨False.elim, fun h => hach h⟩
  | interrupt => simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk]
  | timeout t => simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk]

theorem queryValid_nowCommit {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧
      ¬ ast.nodes[id]!.get!.retired →
      AbstractEphemeralBroadcast.NowCommitOk (avv codec) crypto codec ast id evt
        ast.nodes[id]!.get! query.nowCommit := by
  obtain ⟨hinv, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  intro avv ast query ⟨hj, hjs, hnret⟩ u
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
  have hacs : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  have hlen : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hpriv : ast.extra.priv = interpretPrivate st := rfl
  have h3len : (AbstractProtocol3.state3 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes3_spec st.nodes).symm
  have h3n : (AbstractProtocol3.state3 st).nodes[id]! = some n.c := by
    show (AbstractProtocol3.nodes3 st.nodes)[id]! = _
    rw [getElem!_nodes3, hn]; rfl
  have hcr : ¬ n.c.retired = true := by
    intro h
    rw [hnode] at hnret
    apply hnret
    simp only [interpretNodeHelper, decide_eq_true_eq]
    exact Or.inr (Or.inr h)
  have hnsm := AbstractEphemeralVote.nowSendableMessageOkAt_old.1
    (AbstractEphemeralVote.queryValid_sendable_old hc
      (fun ⟨_, _, h⟩ => hcr (by rw [h3n] at h; exact h))
      (EphemeralBroadcastAPI.checkViewProof u))
  have h3send :
      AbstractEphemeralVote.computeSend (AbstractProtocol3.state3 st).nodes =
      computeCommitSend st.nodes := computeSend_nodes3 st.nodes
  simp only [h3len, h3n, h3send, Option.isSome_some, Option.get!_some,
      true_and, hj'] at hnsm
  have hcrt :=
      commitReceiveTransitionOk_iff pcall0 codec u st hinv.nodes id n hj' hn evt
  show AbstractEphemeralBroadcast.NowCommitOkAt codec (avv codec)
    (AbstractEphemeralBroadcast.proxy u (avv codec) crypto ast
        ast.nodes[id]!.get!) id evt
    (EphemeralBroadcastImplementation.nowCommit qy.c.nowSendableMessage
      (EphemeralBroadcastAPI.checkViewProof u)) u
  unfold AbstractEphemeralBroadcast.NowCommitOkAt
    AbstractEphemeralBroadcast.proxy AbstractEphemeralBroadcast.summarize
      EphemeralBroadcastImplementation.nowCommit
  simp only [hacs, hlen, hpriv, hnode]
  have hcrt' :
      AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u (avv codec)
      (computeCommitSend st.nodes) st.nodes.length (interpretPrivate st)
        (interpretNodeHelper n)
      id evt ↔ _ := hcrt
  rw [hcrt']
  generalize hm :
      qy.c.nowSendableMessage (EphemeralBroadcastAPI.checkViewProof u) =
      m at hnsm
  obtain ⟨hiff, hval⟩ := hnsm
  by_cases hms : m.isSome
  · have hacc := hiff.1 hms
    have hcs : (computeCommitSend st.nodes).isSome := by
      cases evt with
      | message msg sigs => exact hacc.1
      | _ => exact hacc.elim
    have hp : (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).isSome →
        ast.extra.send.isSome ∧
        (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).get! =
          ast.extra.send.get!.1 :=
      commit_send_is_proposal codec st hinv
    rw [hacs] at hp
    obtain ⟨hs, heq⟩ := hp hcs
    rw [ite_eq_left hms]
    simp only [Option.isSome_some, true_iff, Option.get!_some, forall_const]
    exact ⟨hacc, hcs, (hval hms).1, hs, by rw [(hval hms).1, heq]⟩
  · rw [ite_eq_right hms]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff,
        false_implies, and_true]
    exact fun h => hms (hiff.2 h)

theorem queryValid_certificates_are_proposals {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    AbstractEphemeralBroadcast.CommitCertificatesAreProposals ast := by
  intro ast nid
  refine (AbstractEphemeralBroadcast.commitCertificateIsProposalAt_iff _ _).2 ?_
  rintro ⟨hj, hjs, hjc⟩
  have hok' : Sane st :=
    (queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1).1
  have hacs : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  have hp : (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).get! =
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
    have hctx := (hok'.ctxNodes nid ⟨hj', by simp [hn]⟩).cRecvQuorum
    simp only [hn, Option.get!_some] at hctx
    obtain ⟨hcs, hceq⟩ := hctx hjc
    obtain ⟨hs, heq⟩ := hp hcs
    exact ⟨hs, by rw [← hceq, heq]⟩

theorem queryValid_phase_commit {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      AbstractEphemeralBroadcast.PhaseCommitAccepted (avv codec) crypto
        codec ast id evt ast.nodes[id]!.get! := by
  intro avv ast ⟨hj, hjs⟩ u
  have hok' : Sane st :=
    (queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1).1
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
  have hacs : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  have hlen : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hpriv : ast.extra.priv = interpretPrivate st := rfl
  have hcrt :=
      commitReceiveTransitionOk_iff pcall0 codec u st hok'.nodes id n hj' hn evt
  dsimp only [AbstractEphemeralBroadcast.proxy]
  simp only [AbstractEphemeralBroadcast.summarize, hacs, hlen, hpriv, hnode]
  have hcrt' :
      AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u (avv codec)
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
    rw [ite_eq_left hcond] at hph
    by_cases hach : AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec3 codec)
        (EphemeralBroadcastAPI.checkViewProof u) (applyCodec pcall0 codec).c
        (interpretPrivate st).commit
          (computeCommitSend (interpretPrivate st).nodes)
        (interpretPrivate st).nodes.length
          (interpretPrivate st).nodes[id]!.get!.c id msg sigs
    · have hnode' : (interpretPrivate st).nodes[id]!.get! =
          n := by simp [interpretPrivate, hn]
      rw [hnode'] at hach
      exact hach
    · rw [ite_eq_right hach] at hph
      exact hph.elim
  | _ => intro h; exact h.elim

theorem queryValid_get_prepare_certificate {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    (¬ (id < ast.nodes.length ∧ ast.nodes[id]!.isSome) →
      (query.getPrepareCertificate ()).isNone) ∧
    (id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      query.getPrepareCertificate () = ast.nodes[id]!.get!.pcert) :=
          by
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨-, -, hnone, hsome, -⟩ := hp
  replace hnone := AbstractEphemeralVote.not_exists_honest_old hnone
  replace hsome := (forall_honestNode_iff_get! _ _ _).1 hsome
  simp only [AbstractProtocol3.state2, ← AbstractProtocol3.nodes2_spec,
    getElem!_nodes2, Option.isSome_map] at hnone hsome
  simp only [ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes, Option.isSome_map,
      EphemeralBroadcastImplementation.interface]
  refine ⟨fun h => (hnone h).1, fun h => ?_⟩
  rw [(hsome h).1]
  cases hn : st.nodes[id]! with
  | none => simp [hn] at h
  | some n =>
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]

theorem queryValid_prepare_send {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let send :=
        AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes2 st.nodes)
    send = computePrepareSend st.nodes ∧
    (Sane st ∧ send.isSome → send =
        (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none)) :=
        by
  intro ast send
  have hsend : send = computePrepareSend st.nodes := computeSend_nodes2 st.nodes
  refine ⟨hsend, fun ⟨hok, hs⟩ => ?_⟩
  rw [hsend] at hs ⊢
  obtain ⟨k, hk, hks, hkp⟩ := computePrepareSend_isSome_node st.nodes hs
  have hni := hok.nodes k ⟨hk, hks⟩
  have hctx := hok.ctxNodes k ⟨hk, hks⟩
  have hps : st.nodes[k]!.get!.p.send.isSome := by rw [hkp]; exact hs
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
      interpretExtraState, interpretSend]
  by_cases hpp : st.extra.pp.send.isSome
  · simp only [hpp, ite_true, Option.isSome_some, Option.get!_some]
    have hlc := hok.ppSendLeader hpp
    rw [← hkp, ← Option.some_get! _ hps, hctx.pSendProposal ⟨hlc, hpp, hps⟩]
  · have hl : ¬ LeaderOkA st := fun ha =>
      hpp (hni.pSendProposed ⟨hps, (leaderOkC_iff_a st hok).2 ha⟩)
    simp only [hpp, Bool.false_eq_true, hl, hs, not_false_eq_true,
      and_self, ↓reduceIte, Option.isSome_some, Option.get!_some]
    exact (Option.some_get! _ hs).symm

theorem queryValid_checkPrepareCertificateSecure
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.CheckPrepareCertificateSecure ast.extra
      query.checkPrepareCertificate
      (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none) := by
  have hps :=
      queryValid_prepare_send pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨hinv, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hp.2.2.2.2.2.1
  intro avv ast query cert hcert
  have hc := hsec cert hcert
  refine ⟨?_, ?_⟩
  · simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.ppPView]; exact hc.1
  · have h2 := hc.2
    dsimp only [AbstractProtocol3.state2] at h2
    show qy.p.checkCertificate cert () = _
    rw [h2]
    exact hps.2 ⟨hinv, by rw [← h2]; exact hcert⟩

theorem queryValid_checkCommitCertificateSecure {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.CheckCommitCertificateSecure ast.extra
      query.checkCommitCertificate
      (if ast.extra.send.isSome then some ast.extra.send.get!.1 else none)
      (AbstractEphemeralBroadcast.computeCommitSend ast.nodes) := by
  obtain ⟨hinv, -, -, hc3⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hc3.2.2.2.2.2.1
  intro ast query cert hcert
  have hc := hsec cert hcert
  have hacs : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  refine ⟨?_, ?_⟩
  · simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.ppCView]; exact hc.1
  · have h2 := hc.2
    dsimp only [AbstractProtocol3.state3] at h2
    rw [computeSend_nodes3] at h2
    show qy.c.checkCertificate cert () = _ ∧ _ = qy.c.checkCertificate cert ()
    rw [h2, hacs]
    refine ⟨?_, rfl⟩
    have hcs : (computeCommitSend st.nodes).isSome := by rw [← h2]; exact hcert
    have hp : (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).isSome →
        ast.extra.send.isSome ∧
        (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).get! =
          ast.extra.send.get!.1 :=
      commit_send_is_proposal codec st hinv
    rw [hacs] at hp
    obtain ⟨hs, heq⟩ := hp hcs
    rw [ite_eq_left hs, ← heq]
    exact (Option.some_get! _ hcs).symm

theorem queryValid_checkPrepareCertificateCorrect
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.CheckPrepareCertificateCorrect
        (avv codec).certx ast := by
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hcor :=
      (AbstractEphemeralVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  intro avv ast query
  refine (AbstractEphemeralBroadcast.checkPrepareCertificateCorrect_iff _ _).2
      ?_
  intro j ⟨hj, hjs, hjc⟩
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[j]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hr : n.p.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    have hlen : j < (AbstractProtocol3.nodes2 st.nodes).length := by
      rw [← AbstractProtocol3.nodes2_spec]; exact hj
    have h2 : (AbstractProtocol3.state2 st).nodes[j]! = some n.p := by
      show (AbstractProtocol3.nodes2 st.nodes)[j]! = _
      rw [getElem!_nodes2, hn]; rfl
    have := hcor j ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hr⟩
    simp only [h2, Option.get!_some] at this
    exact this

theorem queryValid_checkCommitCertificateCorrect
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    AbstractEphemeralBroadcast.CheckCommitCertificateCorrect
        (avv codec).ccertx ast := by
  obtain ⟨-, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hcor :=
      (AbstractEphemeralVote.checkCertificateCorrect_iff _ _).1 hc.2.2.2.2.2.2.1
  intro avv ast
  refine (AbstractEphemeralBroadcast.checkCommitCertificateCorrect_iff _ _).2 ?_
  intro j ⟨hj, hjs, hjc⟩
  simp only [ast, ProofBuilder.semiInterpretStateExtra,
             ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes] at hj hjs hjc ⊢
  cases hn : st.nodes[j]! with
  | none => simp [hn] at hjs
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some, interpretNodeHelper]
        at hjc ⊢
    have hlen : j < (AbstractProtocol3.nodes3 st.nodes).length := by
      rw [← AbstractProtocol3.nodes3_spec]; exact hj
    have h2 : (AbstractProtocol3.state3 st).nodes[j]! = some n.c := by
      show (AbstractProtocol3.nodes3 st.nodes)[j]! = _
      rw [getElem!_nodes3, hn]; rfl
    have := hcor j ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hjc⟩
    simp only [h2, Option.get!_some] at this
    exact this

theorem queryValid_checkPrepareCertificateLocalizes
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.CheckPrepareCertificateLocalizes ast.extra.priv
      query.checkPrepareCertificate (avv codec).certx := by
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  exact hp.2.2.2.2.2.2.2.1

theorem queryValid_check_commit_certificate_localizes
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.CheckPrepareCertificateLocalizes ast.extra.priv
      query.checkCommitCertificate (avv codec).ccertx := by
  obtain ⟨-, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  exact hc.2.2.2.2.2.2.2.1

theorem acceptVoteHelper_codec2_iff {M1 M2 M3 Private : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pf : EphemeralVoteAPI.CheckViewProofQ)
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (priv : Private) (size : NodeID) (node : AbstractEphemeralVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec2 codec) pf
        vv priv size node id msg sigs ↔
      (match codec.dec msg with | some (.prepare _) => true | _ => false) =
        true ∧
      AbstractEphemeralVote.AcceptVoteHelper codec pf vv priv size node
        id msg sigs := by
  unfold AbstractEphemeralVote.AcceptVoteHelper
  show (AbstractProtocol3.decode2 codec.dec msg).isSome = true ∧ _ ↔ _
  unfold AbstractProtocol3.decode2
  rcases codec.dec msg with _ | (m | m | m) <;> simp

theorem acceptVoteHelper_codec3_iff {M1 M2 M3 Private : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pf : EphemeralVoteAPI.CheckViewProofQ)
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (priv : Private) (size : NodeID) (node : AbstractEphemeralVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec3 codec) pf
        vv priv size node id msg sigs ↔
      (match codec.dec msg with | some (.commit _) => true | _ => false) =
        true ∧
      AbstractEphemeralVote.AcceptVoteHelper codec pf vv priv size node
        id msg sigs := by
  unfold AbstractEphemeralVote.AcceptVoteHelper
  show (AbstractProtocol3.decode3 codec.dec msg).isSome = true ∧ _ ↔ _
  unfold AbstractProtocol3.decode3
  rcases codec.dec msg with _ | (m | m | m) <;> simp

theorem acceptMessage_codec1_decodes {M1 M2 M3 Private : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (u : PreprepareAPI.UnsealQ)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (lok : Bool) (node : AbstractPreprepare.Node) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : AbstractPreprepare.AcceptMessage (AbstractProtocol3.codec1 codec) u
      priv ex lok node id (.message msg sigs)) : (codec.dec msg).isSome ∧
      (match codec.dec msg with | some (.preprepare _) => true | _ => false) =
        true := by
  have h1 := h.1
  revert h1
  show (AbstractProtocol3.decode1 codec.dec msg).isSome = true → _
  unfold AbstractProtocol3.decode1
  rcases codec.dec msg with _ | (m | m | m) <;> simp

theorem robustNodes_of_sane {P1 P2 P3 : Type} (st : State P1 P2 P3)
    (h1 : Sane st) : RobustNodes st := by
  intro id hid h
  rw [← (h1.nodes id hid).vproofEq]; exact h

theorem queryValid_nowEnterView {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      AbstractEphemeralBroadcast.NowEnterViewOk (avv codec) crypto
        codec ast id evt ast.nodes[id]!.get! query.nowEnterView := by
  obtain ⟨hinv, hpp, hp, hc⟩ :=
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
  have hrob := robustNodes_of_sane st hinv id ⟨hj', by simp [hn]⟩
  simp only [hn, Option.get!_some] at hrob
  have h1len : (AbstractProtocol3.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes1_spec st.nodes).symm
  have h2len : (AbstractProtocol3.state2 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes2_spec st.nodes).symm
  have h3len : (AbstractProtocol3.state3 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes3_spec st.nodes).symm
  have h1n : (AbstractProtocol3.state1 st).nodes[id]! = some n.pp := by
    show (AbstractProtocol3.nodes1 st.nodes)[id]! = _
    rw [getElem!_nodes1, hn]; rfl
  have h2n : (AbstractProtocol3.state2 st).nodes[id]! = some n.p := by
    show (AbstractProtocol3.nodes2 st.nodes)[id]! = _
    rw [getElem!_nodes2, hn]; rfl
  have h3n : (AbstractProtocol3.state3 st).nodes[id]! = some n.c := by
    show (AbstractProtocol3.nodes3 st.nodes)[id]! = _
    rw [getElem!_nodes3, hn]; rfl
  have hleader : AbstractPreprepare.leader (AbstractProtocol3.state1 st) =
      EphemeralBroadcastRestriction.leader st := by
    simp only [AbstractPreprepare.leader, EphemeralBroadcastRestriction.leader,
        h1len]; rfl
  have hlok' : decide (LeaderOkC st) = decide
      (LeaderOkNodes (EphemeralBroadcastRestriction.leader st) st.nodes) := rfl
  have hP := hp.2.1 u
  have hC := hc.2.1 u
  have hPP := hpp.1 u
  have hGV := (((forall_honestNode_iff_get! _ _ _).1 hp.2.2.2.1
      ⟨by rw [h2len]; exact hj', by rw [h2n]; rfl⟩).2)
  replace hP := AbstractEphemeralVote.nowEnterViewOkAt_old.1 hP
  replace hC := AbstractEphemeralVote.nowEnterViewOkAt_old.1 hC
  unfold AbstractPreprepare.NowSendableMessageOkAt at hPP
  simp only [h2len, h2n, h3len, h3n, Option.isSome_some, Option.get!_some,
      true_and, hj'] at hP hC
  rw [leaderok_state1] at hPP
  simp only [exists_honestNode_iff_get!, h1len, h1n, hlok', Option.isSome_some,
    Option.get!_some, true_and, hj'] at hPP
  simp only [h2n, Option.get!_some] at hGV
  have hex1 : (AbstractProtocol3.state1 st).extra = st.extra.pp := rfl
  rw [hex1] at hPP
  dsimp only [AbstractEphemeralBroadcast.proxy]
  unfold AbstractEphemeralBroadcast.NowEnterViewOkAt
      AbstractEphemeralBroadcast.nextMessageViewProof
  simp only [hnode]
  have hq :
      query.nowEnterView u cto = EphemeralBroadcastImplementation.nowEnterView
      qy.p.getViewProof qy.pp.nowSendableMessage qy.p.nowEnterView
        qy.c.nowEnterView u cto := rfl
  rw [hq]
  unfold EphemeralBroadcastImplementation.nowEnterView
  dsimp only
  generalize hpv : qy.p.nowEnterView u = pview at hP ⊢
  generalize hcv : qy.c.nowEnterView u = cview at hC ⊢
  generalize hppv : qy.pp.nowSendableMessage u () = ppview at hPP ⊢
  rw [hGV]
  cases evt with
  | message msg sigs =>
    dsimp only at hP hC hPP ⊢
    have hA : (interpretNodeHelper n).vproof = n.p.vproof := rfl
    have hvpd : (avv codec).vproof u ast.extra.priv id msg sigs =
        interpretViewProofHelper codec
        (applyCodec pcall0 codec) u (interpretPrivate st) id msg sigs := rfl
    have hppd : (avv codec).pproof u ast.extra.priv id msg sigs =
        interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u
          (interpretPrivate st) id msg sigs := rfl
    rw [hA, hvpd, hppd]
    unfold interpretViewProofHelper interpretPreprepareProofHelper
    have hpn : (interpretPrivate st).nodes = st.nodes := rfl
    have hpp' : (interpretPrivate st).prepare = st.extra.p.priv := rfl
    have hpc' : (interpretPrivate st).commit = st.extra.c.priv := rfl
    have hpx' : (interpretPrivate st).ppextra = st.extra.pp := rfl
    have hpl' : (interpretPrivate st).leader =
        EphemeralBroadcastRestriction.leader st := rfl
    have hac : applyCodec pcall0 codec =
        ⟨pcall0.pp (AbstractProtocol3.codec1 codec),
        pcall0.p (AbstractProtocol3.codec2 codec),
          pcall0.c (AbstractProtocol3.codec3 codec)⟩ := rfl
    have hs2 : (AbstractProtocol3.state2 st).extra.priv = st.extra.p.priv := rfl
    have hs3 : (AbstractProtocol3.state3 st).extra.priv = st.extra.c.priv := rfl
    rw [hs2, acceptVoteHelper_codec2_iff] at hP
    rw [hs3, acceptVoteHelper_codec3_iff] at hC
    simp only [hpn, hpp', hpc', hpx', hpl', hac, hn, hj', Option.isSome_some,
      Option.get!_some, and_true]
    by_cases hA : n.p.vproof.isNone = true
    swap
    · have hvs : n.p.vproof.isSome = true := by
        cases h : n.p.vproof with
        | none => simp [h] at hA
        | some _ => rfl
      have hcvs := hrob hvs
      have hpn : pview = none := by
        cases h : pview with
        | none => rfl
        | some _ => exact absurd (hP.1.1 (by simp [h])).1 hA
      have hcn : cview = none := by
        cases h : cview with
        | none => rfl
        | some _ =>
          have := (hC.1.1 (by simp [h])).1
          cases hx : n.c.vproof <;> simp_all
      simp [hpn, hcn, hA, hvs]
    · have hvn : n.p.vproof = none := by simpa using hA
      simp only [hvn, Bool.true_and, and_true, Option.isSome_none,
        Bool.false_eq_true, ite_false, Option.isNone_none, Bool.and_true]
      have hppdec := fun h => acceptMessage_codec1_decodes codec u _ _ _ _ _ msg
          sigs (hPP.1.1 h)
      have hppe := hPP.2
      have hpp1 := hPP.1
      clear hPP
      rcases hd : codec.dec msg with _ | (m | m | m)
      ·
        have hpn : pview = none := by
          cases h : pview with
          | none => rfl
          | some _ => have := (hP.1.1 (by simp [h])).2.1; simp [hd] at this
        have hcn : cview = none := by
          cases h : cview with
          | none => rfl
          | some _ => have := (hC.1.1 (by simp [h])).2.1; simp [hd] at this
        have hppn : ppview = none := by
          cases h : ppview with
          | none => rfl
          | some _ => have := (hppdec (by simp [h])).1; simp [hd] at this
        simp [hpn, hcn, hppn]
      ·
        simp only [hd] at hP hC
        have hpn : pview = none := by
          cases h : pview with
          | none => rfl
          | some _ => have := (hP.1.1 (by simp [h])).2.1; simp at this
        have hcn : cview = none := by
          cases h : cview with
          | none => rfl
          | some _ => have := (hC.1.1 (by simp [h])).2.1; simp at this
        simp only [hpn, hcn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, false_and, and_self]
        by_cases hpps : ppview.isSome = true
        · have ham := hpp1.1 hpps
          have hu := ham.2.2.2.1
          have hpe := hppe hpps
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hpps
          rw [hx] at hpe
          simp only [Option.get!_some] at hpe
          by_cases hcto : cto () = true
          · simp [hcto, hx]
          · simp only [ham, hu, hcto, hx, ↓reduceIte, Option.isSome_some,
              Bool.not_false,
              Bool.and_self, Bool.false_eq_true, not_false_eq_true, and_self,
              Option.get!_some, true_and, forall_const]
            rw [hpe]
        · have ham : ¬ AbstractPreprepare.AcceptMessage
              (AbstractProtocol3.codec1 codec) u
              (pcall0.pp (AbstractProtocol3.codec1 codec)) st.extra.pp
              (decide (LeaderOkNodes (EphemeralBroadcastRestriction.leader st)
                  st.nodes)) n.pp id
              (Runtime.Event.message msg sigs) := fun h => hpps (hpp1.2 h)
          have hpn' : ppview = none := by simpa using hpps
          simp only [ham, hpn', ↓reduceIte, Option.isSome_none, Bool.false_and,
            false_and, Bool.false_eq_true, false_implies, and_true]
      ·
        simp only [hd] at hP hC hppdec
        have hcn : cview = none := by
          cases h : cview with
          | none => rfl
          | some _ => have := (hC.1.1 (by simp [h])).2.1; simp at this
        have hppn : ppview = none := by
          cases h : ppview with
          | none => rfl
          | some _ => have := (hppdec (by simp [h])).2; simp at this
        simp
          only [hcn, hppn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, Bool.false_and, true_and]
        by_cases hps : pview.isSome = true
        · have hav := (hP.1.1 hps).2.2
          obtain ⟨e1, eu, e2, e3⟩ := hP.2 hps
          have hpr := (hav.2.2.2.2 hA).1
          simp only [hps, hav, hpr, eu, ↓reduceIte, Option.isSome_some,
            true_and, and_self, Option.get!_some, forall_const]
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hps
          rw [hx] at e1 e2 e3 ⊢
          simp only [Option.get!_some] at e1 e2 e3 ⊢
          rw [Prod.ext_iff, Prod.ext_iff]
          exact ⟨e1, e2, e3⟩
        · have hav : ¬ AbstractEphemeralVote.AcceptVoteHelper codec
              (EphemeralBroadcastAPI.checkViewProof u)
                (pcall0.p (AbstractProtocol3.codec2 codec))
              st.extra.p.priv st.nodes.length n.p id msg sigs :=
            fun h => hps (hP.1.2 ⟨hA, trivial, h⟩)
          have hpn' : pview = none := by simpa using hps
          simp only [hav, hpn', ↓reduceIte, Option.isSome_none,
            false_and, Bool.false_eq_true, false_implies, and_true]
      ·
        simp only [hd] at hP hC hppdec
        have hpn : pview = none := by
          cases h : pview with
          | none => rfl
          | some _ => have := (hP.1.1 (by simp [h])).2.1; simp at this
        have hppn : ppview = none := by
          cases h : ppview with
          | none => rfl
          | some _ => have := (hppdec (by simp [h])).2; simp at this
        simp
          only [hpn, hppn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, Bool.false_and, true_and]
        by_cases hcv0 : n.c.vproof.isNone = true
        swap
        ·
          have hcn : cview = none := by
            cases h : cview with
            | none => rfl
            | some _ => exact absurd (hC.1.1 (by simp [h])).1 hcv0
          simp only [hcv0, hcn, false_and, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true, false_implies, and_true]
        simp only [hcv0, true_and]
        by_cases hcs : cview.isSome = true
        · have hav := (hC.1.1 hcs).2.2
          obtain ⟨e1, eu, e2, e3⟩ := hC.2 hcs
          have hpr := (hav.2.2.2.2 hcv0).1
          simp only [hcs, hav, hpr, eu, ↓reduceIte, Option.isSome_some,
            true_and, and_self, Option.get!_some, forall_const, false_and]
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hcs
          rw [hx] at e1 e2 e3 ⊢
          simp only [Option.get!_some] at e1 e2 e3 ⊢
          rw [Prod.ext_iff, Prod.ext_iff]
          exact ⟨e1, e2, e3⟩
        · have hav : ¬ AbstractEphemeralVote.AcceptVoteHelper codec
              (EphemeralBroadcastAPI.checkViewProof u)
                (pcall0.c (AbstractProtocol3.codec3 codec))
              st.extra.c.priv st.nodes.length n.c id msg sigs :=
            fun h => hcs (hC.1.2 ⟨hcv0, trivial, h⟩)
          have hcn' : cview = none := by simpa using hcs
          simp only [hav, hcn', ↓reduceIte, Option.isSome_none,
            false_and, Bool.false_eq_true, false_implies, and_true]
  | interrupt =>
    have hpn : pview = none := by simpa using hP.1
    have hcn : cview = none := by simpa using hC.1
    have hppn :
        ppview = none := by simpa [AbstractPreprepare.AcceptMessage] using hPP.1
    simp [hpn, hcn, hppn]
  | timeout t =>
    have hpn : pview = none := by simpa using hP.1
    have hcn : cview = none := by simpa using hC.1
    have hppn :
        ppview = none := by simpa [AbstractPreprepare.AcceptMessage] using hPP.1
    simp [hpn, hcn, hppn]

theorem queryValid_certificate_current_view {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.CheckPrepareCertificateCurrentView
      (avv codec).certx ast.extra.priv ast.extra.params.view ∧
    (id < ast.nodes.length ∧ ast.nodes[id]!.isSome ∧
      ast.nodes[id]!.get!.pcert.isSome →
      ast.nodes[id]!.get!.pcert.get!.1.view = ast.extra.params.view) := by
  obtain ⟨hinv, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hsec := hp.2.2.2.2.2.1
  have hcor :=
      (AbstractEphemeralVote.checkCertificateCorrect_iff _ _).1 hp.2.2.2.2.2.2.1
  have hloc := hp.2.2.2.2.2.2.2.1
  intro avv ast query
  have hview : AbstractEphemeralBroadcast.CheckPrepareCertificateCurrentView
      (avv codec).certx ast.extra.priv ast.extra.params.view := by
    intro cert hc
    have hc' :
        (qy.p.checkCertificate cert ()).isSome := by rw [hloc cert]; exact hc
    have := (hsec cert hc').1
    simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtraState]
    rw [hinv.ppPView]; exact this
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
    have hr : n.p.recv.isSome := by
      by_contra hr; simp [hr] at hjc
    have hlen : id < (AbstractProtocol3.nodes2 st.nodes).length := by
      rw [← AbstractProtocol3.nodes2_spec]; exact hj
    have h2 : (AbstractProtocol3.state2 st).nodes[id]! = some n.p := by
      show (AbstractProtocol3.nodes2 st.nodes)[id]! = _
      rw [getElem!_nodes2, hn]; rfl
    have := hcor id ⟨hlen, by rw [h2]; rfl, by rw [h2]; exact hr⟩
    simp only [h2, Option.get!_some] at this
    show ((pcall0.p (AbstractProtocol3.codec2 codec)).certx
      (AbstractProtocol3.state2 st).extra.priv n.p.recv.get!.1).isSome
    rw [this]; rfl

theorem checkViewProofEquivalence_of_unseal (u u' : PreprepareAPI.UnsealQ)
    (h : AbstractEphemeralBroadcast.UnsealEquivalence u u') :
    AbstractEphemeralVote.CheckViewProofEquivalence
      (EphemeralBroadcastAPI.checkViewProof u)
      (EphemeralBroadcastAPI.checkViewProof u') := by
  intro pf
  show (u pf ()).isSome = (u' pf ()).isSome
  rw [h pf]

theorem acceptVoteHelper_congr {Private Message : Type}
    (codec : Codec.Bytes Message)
    (check check' : EphemeralVoteAPI.CheckViewProofQ)
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (priv : Private) (size : NodeID) (node : AbstractEphemeralVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hacc : AbstractEphemeralVote.AcceptEquivalence vv.Accept)
    (heq : AbstractEphemeralVote.CheckViewProofEquivalence check check') :
    AbstractEphemeralVote.AcceptVoteHelper codec check vv priv size
      node id msg sigs ↔
      AbstractEphemeralVote.AcceptVoteHelper codec check' vv priv size node
        id msg sigs := by
  unfold AbstractEphemeralVote.AcceptVoteHelper
  have heq2 : ∀ pf, check pf () = check' pf () := heq
  rw [hacc check check' priv id msg sigs heq]
  simp only [heq2]

theorem acceptCertificateHelper_congr {Private Message : Type}
    (codec : Codec.Bytes Message)
    (check check' : EphemeralVoteAPI.CheckViewProofQ)
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (priv : Private) (send : Option ViewValue)
    (size : NodeID) (node : AbstractEphemeralVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hacc : AbstractEphemeralVote.AcceptEquivalence vv.Accept)
    (heq : AbstractEphemeralVote.CheckViewProofEquivalence check check') :
    AbstractEphemeralVote.AcceptCertificateHelper codec check vv priv send size
      node id msg sigs ↔
      AbstractEphemeralVote.AcceptCertificateHelper codec check' vv priv send
        size node id msg sigs := by
  unfold AbstractEphemeralVote.AcceptCertificateHelper
  rw [acceptVoteHelper_congr codec check check' vv priv size node id
      msg sigs hacc heq]

theorem queryValid_viewProof_equivalence {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let _ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.PrivateCallViewProofEquivalence
        (avv codec).vproof := by
  obtain ⟨-, -, hp, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have haccp := hp.2.2.2.2.2.2.2.2.1
  have haccc := hc.2.2.2.2.2.2.2.2.1
  intro avv ast query u u' xpriv xid xmsg xsigs hu
  have heq := checkViewProofEquivalence_of_unseal u u' hu
  show interpretViewProofHelper codec (applyCodec pcall0 codec) u xpriv
    xid xmsg xsigs = interpretViewProofHelper codec (applyCodec pcall0 codec) u'
      xpriv xid xmsg xsigs
  unfold interpretViewProofHelper
  simp only [acceptVoteHelper_congr codec _ _ (applyCodec pcall0 codec).p _ _ _
    _ _ _ haccp heq,
    acceptVoteHelper_congr codec _ _ (applyCodec pcall0 codec).c _ _ _
      _ _ _ haccc heq]

theorem queryValid_preprepare_proof_equivalence {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let _ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.PrivateCallViewProofEquivalence
        (avv codec).pproof := by
  obtain ⟨-, hpp, -, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hacc := hpp.2.2
  intro avv ast query u u' xpriv xid xmsg xsigs hu
  show interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u xpriv
    xid xmsg xsigs =
    interpretPreprepareProofHelper codec (applyCodec pcall0 codec) u'
      xpriv xid xmsg xsigs
  unfold interpretPreprepareProofHelper AbstractPreprepare.AcceptMessage
  have hu' : ∀ pay, u pay () = u' pay () := hu
  have hacc' :
      ∀ priv id evt, (applyCodec pcall0 codec).pp.Accept u priv id evt ↔
      (applyCodec pcall0 codec).pp.Accept u' priv id evt :=
    fun priv id evt => hacc u u' priv id evt hu'
  simp only [hacc', hu']
  congr

theorem queryValid_phase_equivalence {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let avv := interpretPrivateCall pcall0
    let _ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let _query := EphemeralBroadcastImplementation.interface codec evt qy
    AbstractEphemeralBroadcast.PrivateCallPhaseEquivalence
        (avv codec).phase := by
  obtain ⟨-, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have haccc := hc.2.2.2.2.2.2.2.2.1
  intro avv ast query check check' xpriv xid xmsg xsigs heq
  have heq' : AbstractEphemeralVote.CheckViewProofEquivalence check check' :=
      heq
  show interpretPhaseHelper codec (applyCodec pcall0 codec) check xpriv
    xid xmsg xsigs = interpretPhaseHelper codec (applyCodec pcall0 codec) check'
      xpriv xid xmsg xsigs
  unfold interpretPhaseHelper
  simp only [acceptCertificateHelper_congr _ _ _
    (applyCodec pcall0 codec).c _ _ _ _ _ _ _ haccc heq']

theorem queryValid_sendProofHeld {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    AbstractEphemeralBroadcast.NoneRetiredNodes ast.nodes →
      AbstractEphemeralBroadcast.SendProofHeld ast := by
  intro avv ast hnr
  rw [AbstractEphemeralBroadcast.noneRetiredNodes_iff] at hnr
  refine (AbstractEphemeralBroadcast.sendProofHeld_iff _).2 ?_
  rintro ⟨hs, hs2⟩
  have hsane : Sane st := h1.1
  have hsend : ast.extra.send = interpretSend st := rfl
  rw [hsend] at hs hs2 ⊢
  unfold interpretSend at hs hs2 ⊢
  by_cases hpp : st.extra.pp.send.isSome
  · simp [hpp] at hs2
  · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hs hs2 ⊢
    by_cases hc : ¬ LeaderOkA st ∧ (computePrepareSend st.nodes).isSome
    · simp only [hc, not_false_eq_true, and_self, ↓reduceIte, Option.get!_some]
          at hs hs2 ⊢
      obtain ⟨k, hk, hks, hkp⟩ := computePrepareSend_isSome_node st.nodes hc.2
      have hni := hsane.nodes k ⟨hk, hks⟩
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
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hks
      simp only [hn, Option.get!_some] at hni hkp hret
      obtain ⟨hr, hpr⟩ := hni.pSendRecv hret (by rw [hkp]; exact hc.2)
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

theorem queryValid_is_committed {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy) :
    let _avv := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let query := EphemeralBroadcastImplementation.interface codec evt qy
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome →
      query.isCommitted () = ast.nodes[id]!.get!.ccert.isSome ∧
      query.getCommitCertificate () = ast.nodes[id]!.get!.ccert := by
  obtain ⟨-, -, -, hc⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  obtain ⟨-, -, -, hsome, hhas, -⟩ := hc
  replace hsome := (forall_honestNode_iff_get! _ _ _).1 hsome
  simp only [AbstractProtocol3.state3, ← AbstractProtocol3.nodes3_spec,
    getElem!_nodes3, Option.isSome_map] at hsome
  simp only [ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec,
    getElem!_interpretNodes, Option.isSome_map,
      EphemeralBroadcastImplementation.interface]
  intro h
  have hg := (hsome h).1
  cases hn : st.nodes[id]! with
  | none => simp [hn] at h
  | some n =>
    simp only [hn, Option.map_some, Option.get!_some] at hg
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
    exact ⟨by rw [hhas, hg], hg⟩

theorem decode2_isSome {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (msg : Runtime.Message)
    (h : ((AbstractProtocol3.codec2 codec).dec msg).isSome) :
    (codec.dec msg).isSome := by
  revert h
  show (AbstractProtocol3.decode2 codec.dec msg).isSome → _
  unfold AbstractProtocol3.decode2
  cases codec.dec msg <;> simp

theorem queryValid_retirementOk {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (hs : Sane st) : AbstractEphemeralBroadcast.RetirementOk
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes := by
  rw [AbstractEphemeralBroadcast.retirementOk_iff]
  intro id hid
  have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
    have hl := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
    refine ⟨by simpa [ProofBuilder.semiInterpretStateExtra, hl] using hid.1, ?_⟩
    have := hid.2
    simp only [ProofBuilder.semiInterpretStateExtra] at this
    rw [getElem!_interpretNodes] at this
    simpa using this
  have hni := hs.nodes id hid'
  have hco := hs.ctxNodes id hid'
  have e : (ProofBuilder.semiInterpretStateExtra codec
      interpretExtraState interpretNode
      st).nodes[id]!.get! = interpretNodeHelper st.nodes[id]!.get! := by
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.get! = _
    rw [getElem!_interpretNodes]
    cases h : st.nodes[id]! with
    | none => rw [h] at hid'; simp at hid'
    | some n => rfl
  rw [e]
  generalize st.nodes[id]!.get! = n at hni hco
  constructor
  · intro hr hcs
    have hr' : ¬ RetiredAt n := fun h => hr (by
      show decide (RetiredAt n) = true; exact decide_eq_true h)
    show n.c.send = _
    cases hc : n.c.send with
    | none => simp [interpretNodeHelper, hc] at hcs
    | some v =>
      obtain ⟨hpr, hpv⟩ := hni.cSendRecv hr' (by rw [hc]; rfl)
      obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hpr
      rw [hc, hr0] at hpv
      simp only [Option.get!_some] at hpv
      simp [interpretNodeHelper, hr0, hc, hpv]
  · intro hr
    have hr' : RetiredAt n := of_decide_eq_true hr
    obtain ⟨a, b, c⟩ := hni.retiredReset hr'
    have d := hco.retiredNoCert hr'
    refine ⟨b, ?_, d, a⟩
    exact c

theorem reachable_queryValid {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (evt : Event) (qy : Query) :

    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let _ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩

    let _eqvctx :=
        AbstractProtocol3.Equivalence spec1.Eqvctx spec2.Eqvctx spec3.Eqvctx
    let _eqvqy :=
        AbstractProtocol3.Equivalence spec1.Eqvqy spec2.Eqvqy spec3.Eqvqy

    let _init := AbstractProtocol3.And_ (spec1.Init pcall0.pp
        (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 cparams)))
        (spec2.Init pcall0.p
        (JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 cparams)))
        (spec3.Init pcall0.c (JoinNetwork2.computeParams1 cparams))

    let _tickp := AbstractProtocol3.And_ spec1.Tickp spec2.Tickp spec3.Tickp
    let qyp := AbstractProtocol3.QueryOk
        (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
        (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
        (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)

    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar qyp
      (AbstractEphemeralBroadcast.QueryValid (interpretPrivateCall pcall0 codec)
          crypto codec) interpretExtraState
      interpretNode EphemeralBroadcastImplementation.interface st
        id evt qy := by
  intro spec1 spec2 spec3 ctx0 eqvctx eqvqy init tickp qyp ⟨hinv, hq⟩
  have h1 : QueryValidPre pcall0 crypto cparams codec st id evt qy := ⟨hinv, hq⟩
  obtain ⟨-, -, hp, -⟩ :=
      queryValidPre_unfold pcall0 crypto cparams codec st id evt qy h1
  have hgp := queryValid_get_prepare_certificate pcall0 crypto cparams codec
      st id evt qy h1
  have hcv := queryValid_certificate_current_view pcall0 crypto cparams codec
      st id evt qy h1
  have hnc := queryValid_nowCommit pcall0 crypto cparams codec st id evt qy h1
  have hph :=
      queryValid_phase_commit pcall0 crypto cparams codec st id evt qy h1
  have hcp := queryValid_certificates_are_proposals pcall0 crypto cparams codec
      st id evt qy h1
  have hic :=
      queryValid_is_committed pcall0 crypto cparams codec st id evt qy h1
  have hnev :=
      queryValid_nowEnterView pcall0 crypto cparams codec st id evt qy h1
  refine ⟨fun hno => hgp.1 (fun hg => hno ⟨_, honestNode_of_guard hg⟩),
    fun node hn => ?_,
    queryValid_checkPrepareCertificateSecure pcall0 crypto cparams codec
      st id evt qy h1,
    queryValid_checkCommitCertificateSecure pcall0 crypto cparams codec
      st id evt qy h1,
    queryValid_sendProofHeld pcall0 crypto cparams codec st id evt qy h1,
    queryValid_retirementOk codec st hinv,
    queryValid_checkPrepareCertificateCorrect pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_checkCommitCertificateCorrect pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_checkPrepareCertificateLocalizes pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_check_commit_certificate_localizes pcall0 crypto cparams codec
        st id evt qy h1,
    hcv.1,
    queryValid_viewProof_equivalence pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_preprepare_proof_equivalence pcall0 crypto cparams codec
        st id evt qy h1,
    queryValid_phase_equivalence pcall0 crypto cparams codec st id evt qy h1,
        ?_⟩
  · obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 hn
    have hid := And.intro hl hs
    refine ⟨hgp.2 hid, ?_, fun hr => hnc ⟨hid.1, hid.2, hr⟩,
      hph ⟨hid.1, hid.2⟩, hcp, (hic hid).1, (hic hid).2, hnev hid⟩
    intro hres
    exact hcv.2 ⟨hid.1, hid.2, hres⟩
  · intro cert hc
    exact decode2_isSome codec _ (hp.2.2.2.2.2.2.2.2.2.2 cert hc)

end EphemeralBroadcastRestriction
