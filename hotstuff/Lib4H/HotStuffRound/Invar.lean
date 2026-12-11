import Lib4H.HotStuffRound.Defs
import Framework.Std.Lemmas
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem getElem!_ofFn_option {A : Type} (n : Nat)
    (f : Fin n → Option A) (i : Nat) :
    (List.ofFn f)[i]! = if h : i < n then f ⟨i, h⟩ else none := by
  by_cases h : i < n
  · simp [h]
  · simp [h]; rfl

theorem getElem!_nodes1 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3)))
    (i : Nat) : (AbstractProtocol3.nodes1 nodes)[i]! =
      (nodes[i]!).map (·.pp) := by
  unfold AbstractProtocol3.nodes1 Dafny.Seq.gen
  rw [getElem!_ofFn_option]
  by_cases h : i < nodes.length
  · simp only [h, dite_true, getElem!_pos nodes i h]; cases nodes[i] <;> rfl
  · simp [h]; rfl

theorem getElem!_nodes2 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3)))
    (i : Nat) : (AbstractProtocol3.nodes2 nodes)[i]! =
      (nodes[i]!).map (·.p) := by
  unfold AbstractProtocol3.nodes2 Dafny.Seq.gen
  rw [getElem!_ofFn_option]
  by_cases h : i < nodes.length
  · simp only [h, dite_true, getElem!_pos nodes i h]; cases nodes[i] <;> rfl
  · simp [h]; rfl

theorem getElem!_nodes3 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3)))
    (i : Nat) : (AbstractProtocol3.nodes3 nodes)[i]! =
      (nodes[i]!).map (·.c) := by
  unfold AbstractProtocol3.nodes3 Dafny.Seq.gen
  rw [getElem!_ofFn_option]
  by_cases h : i < nodes.length
  · simp only [h, dite_true, getElem!_pos nodes i h]; cases nodes[i] <;> rfl
  · simp [h]; rfl

theorem getElem!_sumNodes1 {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes1 nodes)[i]! =
      (nodes[i]!).map (·.first) := by
        exact AbstractProtocol2Sum.nodes1_getElem! nodes i

theorem getElem!_sumNodes2 {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes2 nodes)[i]! =
      (nodes[i]!).map (·.second) := by
        exact AbstractProtocol2Sum.nodes2_getElem! nodes i

theorem getElem!_semiInterpretNodes {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (i : Nat) : (ProofBuilder.semiInterpretNodes refn codec st)[i]! =
      (st.nodes[i]!).map (refn codec st i) := by
  unfold ProofBuilder.semiInterpretNodes Dafny.Seq.gen
  rw [getElem!_ofFn_option]
  by_cases h : i < st.nodes.length
  · simp only [h, dite_true, getElem!_pos st.nodes i h]; cases st.nodes[i] <;>
        rfl
  · simp [h]; rfl

theorem seqHonest_eq_gen {T : Type} (nodes : List (Option T)) :
    AbstractHotStuffRound.seqHonest nodes = Dafny.Seq.gen nodes.length
        (fun i : Fin nodes.length => nodes[i].isSome) :=
  Dafny.Seq.map_isSome_eq_gen nodes

theorem gen_congr_getElem! {A B : Type} [Inhabited A] [Inhabited B] {C : Type}
    (l1 : List A) (l2 : List B) (f : A → C) (g : B → C)
    (hlen : l1.length = l2.length)
    (h : ∀ i, i < l1.length → f l1[i]! = g l2[i]!) :
    Dafny.Seq.gen l1.length (fun i : Fin l1.length => f l1[i]) =
      Dafny.Seq.gen l2.length (fun i : Fin l2.length => g l2[i]) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [Dafny.Seq.gen, List.getElem_ofFn]
    have hi : i < l1.length := by simpa using h1
    have := h i hi
    rwa [getElem!_pos l1 i hi, getElem!_pos l2 i (hlen ▸ hi)] at this

theorem seqHonest_nodes1 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    EnumeratedNetwork.honestNodes (AbstractProtocol3.nodes1 nodes) =
      AbstractHotStuffRound.seqHonest nodes := by
  unfold AbstractHotStuffRound.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol3.nodes1_spec nodes).symm
    (fun i _ => by rw [getElem!_nodes1]; simp)

theorem seqHonest_nodes2 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractRelayedVote.seqHonest (AbstractProtocol3.nodes2 nodes) =
      AbstractHotStuffRound.seqHonest nodes := by
  unfold AbstractRelayedVote.seqHonest AbstractHotStuffRound.seqHonest
      EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol3.nodes2_spec nodes).symm
    (fun i _ => by rw [getElem!_nodes2]; simp)

theorem seqHonest_nodes3 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractRelayedVote.seqHonest (AbstractProtocol3.nodes3 nodes) =
      AbstractHotStuffRound.seqHonest nodes := by
  unfold AbstractRelayedVote.seqHonest AbstractHotStuffRound.seqHonest
      EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol3.nodes3_spec nodes).symm
    (fun i _ => by rw [getElem!_nodes3]; simp)

theorem seqHonest_sumNodes1 {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    EnumeratedNetwork.honestNodes (AbstractProtocol2Sum.nodes1 nodes) =
      AbstractHotStuffRound.seqHonest nodes := by
  unfold AbstractHotStuffRound.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol2Sum.nodes1_spec nodes).symm
    (fun i _ => by rw [getElem!_sumNodes1]; simp)

theorem seqHonest_sumNodes2 {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    EnumeratedNetwork.honestNodes (AbstractProtocol2Sum.nodes2 nodes) =
      AbstractHotStuffRound.seqHonest nodes := by
  unfold AbstractHotStuffRound.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol2Sum.nodes2_spec nodes).symm
    (fun i _ => by rw [getElem!_sumNodes2]; simp)

theorem seqHonest_semiInterpretNodes {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1) :
    AbstractHotStuffRound.seqHonest
      (ProofBuilder.semiInterpretNodes refn codec st) =
      AbstractHotStuffRound.seqHonest st.nodes := by
  unfold AbstractHotStuffRound.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (ProofBuilder.semiInterpretNodes_spec refn codec st)
    (fun i _ => by rw [getElem!_semiInterpretNodes]; simp)

theorem nodesSends_nodes2 (nodes : List (Option Node)) :
    AbstractRelayedVote.nodesSends
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)) =
      nodesPrepareSends nodes := by
  unfold AbstractRelayedVote.nodesSends nodesPrepareSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractRelayedVote.Node) =>
      if x.isSome then x.get!.send else none)
    (fun (x : Option Node) =>
        match x with | some n => n.second.pp.send | none => none)
    (by rw
         [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec])
    (fun i _ => ?_)
  rw [getElem!_nodes1, getElem!_sumNodes2]; cases nodes[i]! <;> rfl

theorem nodesSends_nodes3 (nodes : List (Option Node)) :
    AbstractRelayedVote.nodesSends
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)) =
      nodesPrecommitSends nodes := by
  unfold AbstractRelayedVote.nodesSends nodesPrecommitSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractRelayedVote.Node) =>
      if x.isSome then x.get!.send else none)
    (fun (x : Option Node) =>
        match x with | some n => n.second.p.send | none => none)
    (by rw
         [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec])
    (fun i _ => ?_)
  rw [getElem!_nodes2, getElem!_sumNodes2]; cases nodes[i]! <;> rfl

theorem nodesSends_nodes4 (nodes : List (Option Node)) :
    AbstractRelayedVote.nodesSends
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)) =
      nodesCommitSends nodes := by
  unfold AbstractRelayedVote.nodesSends nodesCommitSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractRelayedVote.Node) =>
      if x.isSome then x.get!.send else none)
    (fun (x : Option Node) =>
        match x with | some n => n.second.c.send | none => none)
    (by rw
         [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec])
    (fun i _ => ?_)
  rw [getElem!_nodes3, getElem!_sumNodes2]; cases nodes[i]! <;> rfl

theorem computeSend_nodes2 (nodes : List (Option Node)) :
    AbstractRelayedVote.computeSend
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)) =
      computePrepareSend nodes := by
  unfold computePrepareSend
  simp only [AbstractRelayedVote.computeSend_eq]
  simp only [AbstractRelayedVote.seqHonest, seqHonest_nodes1,
    seqHonest_sumNodes2, nodesSends_nodes2, ← AbstractProtocol3.nodes1_spec,
    ← AbstractProtocol2Sum.nodes2_spec, getElem!_nodes1, getElem!_sumNodes2]
  generalize SeqUtil.find _ = k
  cases nodes[k]! <;> simp

theorem computeSend_nodes3 (nodes : List (Option Node)) :
    AbstractRelayedVote.computeSend
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)) =
      computePrecommitSend nodes := by
  unfold computePrecommitSend
  simp only [AbstractRelayedVote.computeSend_eq]
  simp only [AbstractRelayedVote.seqHonest, seqHonest_nodes2,
    seqHonest_sumNodes2, nodesSends_nodes3, ← AbstractProtocol3.nodes2_spec,
    ← AbstractProtocol2Sum.nodes2_spec, getElem!_nodes2, getElem!_sumNodes2]
  generalize SeqUtil.find _ = k
  cases nodes[k]! with
  | none => simp
  | some n => cases hs : n.second.p.send <;> simp [hs]

theorem computeSend_nodes4 (nodes : List (Option Node)) :
    AbstractRelayedVote.computeSend
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)) =
      computeCommitSend nodes := by
  unfold computeCommitSend
  simp only [AbstractRelayedVote.computeSend_eq]
  simp only [AbstractRelayedVote.seqHonest, seqHonest_nodes3,
    seqHonest_sumNodes2, nodesSends_nodes4, ← AbstractProtocol3.nodes3_spec,
    ← AbstractProtocol2Sum.nodes2_spec, getElem!_nodes3, getElem!_sumNodes2]
  generalize SeqUtil.find _ = k
  cases nodes[k]! with
  | none => simp
  | some n => cases hs : n.second.c.send <;> simp [hs]

theorem getElem!_interpretNodes {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      (st.nodes[i]!).map interpretNodeHelper := by
  rw [getElem!_semiInterpretNodes]; rfl

theorem nodesPrepareSends_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.nodesPrepareSends
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesPrepareSends st.nodes := by
  unfold AbstractHotStuffRound.nodesPrepareSends nodesPrepareSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractHotStuffRound.Node) =>
        if x.isSome then x.get!.pvote else none)
    (fun (x : Option Node) => match x with
      | some n => n.second.pp.send | none => none)
    (ProofBuilder.semiInterpretNodes_spec _ _ _) (fun i _ => ?_)
  rw [getElem!_interpretNodes]
  cases st.nodes[i]! <;> simp [interpretNodeHelper]

theorem nodesPrecommitSends_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.nodesPrecommitSends
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesPrecommitSends st.nodes := by
  unfold AbstractHotStuffRound.nodesPrecommitSends nodesPrecommitSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractHotStuffRound.Node) =>
        if x.isSome then x.get!.pcvote else none)
    (fun (x : Option Node) => match x with
      | some n => n.second.p.send | none => none)
    (ProofBuilder.semiInterpretNodes_spec _ _ _) (fun i _ => ?_)
  rw [getElem!_interpretNodes]
  cases st.nodes[i]! <;> simp [interpretNodeHelper]

theorem nodesCommitSends_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.nodesCommitSends
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesCommitSends st.nodes := by
  unfold AbstractHotStuffRound.nodesCommitSends nodesCommitSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractHotStuffRound.Node) =>
        if x.isSome then x.get!.cvote else none)
    (fun (x : Option Node) =>
        match x with | some n => n.second.c.send | none => none)
    (ProofBuilder.semiInterpretNodes_spec _ _ _) (fun i _ => ?_)
  rw [getElem!_interpretNodes]
  cases st.nodes[i]! <;> simp [interpretNodeHelper]

theorem computePrepareSend_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.computePrepareSend
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      computePrepareSend st.nodes := by
  rw [AbstractHotStuffRound.computePrepareSend_eq]
  unfold computePrepareSend
  simp only [seqHonest_semiInterpretNodes, nodesPrepareSends_interpret codec st,
    ProofBuilder.semiInterpretNodes_spec, getElem!_interpretNodes]
  generalize SeqUtil.find _ = k
  by_cases hk : k < st.nodes.length
  · cases hn : st.nodes[k]! with
    | none => simp
    | some n => simp [interpretNodeHelper, hk]
  · simp [hk]

theorem computePrecommitSend_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.computePrecommitSend
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      computePrecommitSend st.nodes := by
  rw [AbstractHotStuffRound.computePrecommitSend_eq]
  unfold computePrecommitSend
  simp only [seqHonest_semiInterpretNodes,
    nodesPrecommitSends_interpret codec st,
    ProofBuilder.semiInterpretNodes_spec, getElem!_interpretNodes]
  generalize SeqUtil.find _ = k
  by_cases hk : k < st.nodes.length
  · cases hn : st.nodes[k]! with
    | none => simp
    | some n =>
      simp only [Option.map_some, interpretNodeHelper, Option.isSome_some,
        Option.get!_some, true_and, hk]
      cases hs : n.second.p.send <;> simp
  · simp [hk]

theorem computeCommitSend_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.computeCommitSend
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      computeCommitSend st.nodes := by
  rw [AbstractHotStuffRound.computeCommitSend_eq]
  unfold computeCommitSend
  simp only [seqHonest_semiInterpretNodes, nodesCommitSends_interpret codec st,
    ProofBuilder.semiInterpretNodes_spec, getElem!_interpretNodes]
  generalize SeqUtil.find _ = k
  by_cases hk : k < st.nodes.length
  · cases hn : st.nodes[k]! with
    | none => simp
    | some n =>
      simp only [Option.map_some, interpretNodeHelper, Option.isSome_some,
        Option.get!_some, true_and, hk]
      cases hs : n.second.c.send <;> simp
  · simp [hk]

theorem computePrepareSend_isSome_node (nodes : List (Option Node))
    (h : (computePrepareSend nodes).isSome) :
    ∃ k, k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.second.pp.send = computePrepareSend nodes := by
  unfold computePrepareSend at h ⊢
  dsimp only at h ⊢
  generalize SeqUtil.find _ = k at h ⊢
  by_cases hk : k < nodes.length ∧ nodes[k]!.isSome
  · exact ⟨k, hk.1, hk.2, (ite_eq_left hk).symm⟩
  · rw [ite_eq_right hk] at h; exact absurd h (by simp)

theorem computePrecommitSend_isSome_node (nodes : List (Option Node))
    (h : (computePrecommitSend nodes).isSome) :
    ∃ k, k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.second.p.send = computePrecommitSend nodes := by
  unfold computePrecommitSend at h ⊢
  dsimp only at h ⊢
  generalize SeqUtil.find _ = k at h ⊢
  by_cases hk : k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.second.p.send.isSome
  · refine ⟨k, hk.1, hk.2.1, ?_⟩
    rw [ite_eq_left hk]
    exact (Option.some_get! _ hk.2.2).symm
  · rw [ite_eq_right hk] at h; exact absurd h (by simp)

theorem computeCommitSend_isSome_node (nodes : List (Option Node))
    (h : (computeCommitSend nodes).isSome) :
    ∃ k, k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.second.c.send = computeCommitSend nodes := by
  unfold computeCommitSend at h ⊢
  dsimp only at h ⊢
  generalize SeqUtil.find _ = k at h ⊢
  by_cases hk : k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.second.c.send.isSome
  · refine ⟨k, hk.1, hk.2.1, ?_⟩
    rw [ite_eq_left hk]
    exact (Option.some_get! _ hk.2.2).symm
  · rw [ite_eq_right hk] at h; exact absurd h (by simp)

theorem next_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    (next pcall crypto codec ctx0 st tr qy).nodes = st.nodes ∧
    (next pcall crypto codec ctx0 st tr qy).extra = st.extra := by
  unfold next
  rw [h]
  cases g <;> by_cases hc : TickOk st <;> simp [hc]

theorem next_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (h : tr.base = .local_ d c l) :
    next pcall crypto codec ctx0 st tr qy =
      { st with extra := nextExtra crypto codec ctx0 pcall st tr qy
                  (nextNodes crypto codec ctx0 pcall st tr qy),
                nodes := nextNodes crypto codec ctx0 pcall st tr qy } := by
  unfold next
  rw [h]
  simp

theorem nextExtra_noop {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (nodes' : List (Option Node))
    (h : ¬ ((match tr.base with
      | .local_ d _ _ => d < st.nodes.length ∧ st.nodes[d]!.isSome
      | .global _ => False) ∧ qy.isSome)) :
    nextExtra crypto codec ctx0 pcall st tr qy nodes' = st.extra := by
  unfold nextExtra
  split
  next _ _ d _ _ _ hb =>
    rw [hb] at h; simp only [Option.isSome_some, and_true] at h
    exact ite_eq_right h
  · rfl

theorem nextNodes_noop {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (h : ¬ (match tr.base with
      | .local_ d _ _ => d < st.nodes.length ∧ st.nodes[d]!.isSome
      | .global _ => False)) :
    nextNodes crypto codec ctx0 pcall st tr qy = st.nodes := by
  unfold nextNodes
  split
  next d _ _ hb =>
    rw [hb] at h
    exact ite_eq_right h
  · rfl

theorem nextNodes_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    nextNodes crypto codec ctx0 pcall st tr qy = st.nodes.set d (some ⟨
        _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
          pcall.first st.extra.first (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 qy) st.nodes[d]!.get!.first,
        ⟨AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
          (codecP codec) (computePrepareSend st.nodes)
            st.extra.second.pp st.nodes.length
          st.time (transition2 crypto codec tr ctx0 qy)
            st.nodes[d]!.get!.second.pp,
        AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
          (codecPC codec) (computePrecommitSend st.nodes)
            st.extra.second.p st.nodes.length
          st.time (transition3 crypto codec tr ctx0 qy)
            st.nodes[d]!.get!.second.p,
        AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
          (codecC codec) (computeCommitSend st.nodes)
            st.extra.second.c st.nodes.length
          st.time (transition4 crypto codec tr ctx0 qy)
            st.nodes[d]!.get!.second.c⟩⟩) := by
  unfold nextNodes
  rw [h]
  exact ite_eq_left hd

theorem nextNodes_length {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    (nextNodes crypto codec ctx0 pcall st tr qy).length = st.nodes.length := by
  unfold nextNodes
  split
  · split <;> simp
  · rfl

theorem nextNodes_getElem!_ne {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (h : match tr.base with | .local_ d _ _ => d ≠ i | .global _ => True) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]! = st.nodes[i]! := by
  unfold nextNodes
  split
  next d _ _ hb =>
    rw [hb] at h
    split
    · simp only [getElem!_def, List.getElem?_set_ne h]
    · rfl
  · rfl

theorem nextNodes_isSome {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.isSome =
      st.nodes[i]!.isSome := by
  unfold nextNodes
  split
  next d _ _ hb =>
    split
    next hd =>
      by_cases hi : d = i
      · subst hi
        simp only [getElem!_def, List.getElem?_set_self hd.1,
            Option.isSome_some]
        simpa [getElem!_def] using hd.2
      · simp only [getElem!_def, List.getElem?_set_ne hi]
    · rfl
  · rfl

theorem preprepare_nextExtra_params {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) :
    (_root_.AbstractPreprepare.nextExtra ex stable time delay
      newsend delivered' deadline
      interrupt retiring leaderRetiring).params = ex.params := by
  unfold _root_.AbstractPreprepare.nextExtra
  dsimp only
  split_ifs <;> rfl

theorem leader_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    (next pcall crypto codec ctx0 st tr qy).extra.first.params =
      st.extra.first.params ∧
    (next pcall crypto codec ctx0 st tr qy).extra.second.pp.params =
      st.extra.second.pp.params ∧
    (next pcall crypto codec ctx0 st tr qy).extra.second.p.params =
      st.extra.second.p.params ∧
    (next pcall crypto codec ctx0 st tr qy).extra.second.c.params =
      st.extra.second.c.params ∧
    (next pcall crypto codec ctx0 st tr qy).nodes.length = st.nodes.length ∧
    leader (next pcall crypto codec ctx0 st tr qy) = leader st := by
  have key : (next pcall crypto codec ctx0 st tr qy).extra.first.params =
      st.extra.first.params ∧
      (next pcall crypto codec ctx0 st tr qy).extra.second.pp.params =
        st.extra.second.pp.params ∧
      (next pcall crypto codec ctx0 st tr qy).extra.second.p.params =
        st.extra.second.p.params ∧
      (next pcall crypto codec ctx0 st tr qy).extra.second.c.params =
        st.extra.second.c.params ∧
      (next pcall crypto codec ctx0 st tr qy).nodes.length =
        st.nodes.length := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · obtain ⟨h1, h2⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
      simp [h1, h2]
    · rw [next_local pcall crypto codec ctx0 st tr qy d c l hb]
      simp only [nextNodes_length, and_true]
      unfold nextExtra
      split
      · split
        · exact ⟨preprepare_nextExtra_params .., rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2, ?_⟩
  unfold leader
  rw [key.1, key.2.2.2.2]

theorem next_nodes_extra {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : (next pcall crypto codec ctx0 st tr qy).nodes =
      nextNodes crypto codec ctx0 pcall st tr qy ∧
    (next pcall crypto codec ctx0 st tr qy).extra =
      nextExtra crypto codec ctx0 pcall st tr qy
        (nextNodes crypto codec ctx0 pcall st tr qy) ∧
    (next pcall crypto codec ctx0 st tr qy).delay = st.delay := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨h1, h2⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    have hn : nextNodes crypto codec ctx0 pcall st tr qy = st.nodes := by
      unfold nextNodes; rw [hb]
    have he : ∀ nodes', nextExtra crypto codec ctx0 pcall st tr qy nodes' =
        st.extra := by intro nodes'; unfold nextExtra; rw [hb]
    refine ⟨h1.trans hn.symm, h2.trans (he _).symm, ?_⟩
    unfold next; rw [hb]; cases g <;> (by_cases hc : TickOk st <;> simp [hc])
  · rw [next_local pcall crypto codec ctx0 st tr qy d c l hb]
    exact ⟨rfl, rfl, rfl⟩

theorem seqHonest_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : AbstractHotStuffRound.seqHonest
      (next pcall crypto codec ctx0 st tr qy).nodes =
      AbstractHotStuffRound.seqHonest st.nodes := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1]
  unfold AbstractHotStuffRound.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i)

theorem queryValidity_local
    {Message ExtraState1 Node1 Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (qok : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID → Event →
        Query1 → Prop) (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (base : EnumeratedNetwork.Transition Context2 Nonce) (qy : Option Query1)
    (d : Nat) (c : Context2) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : base = .local_ d c l)
    (h : ProofBuilder.QueryValidity crypto codec qok st base qy) :
    (d < st.nodes.length ∧ st.nodes[d]!.isSome →
      ∃ q, qy = some q ∧ qok st d
          (EnumeratedNetwork.transitionEvent crypto base) q) ∧
    (¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none) := by
  subst hb
  obtain ⟨h1, h2⟩ := h
  simp only at h1
  constructor
  · intro hd
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (h1.mp hd)
    exact ⟨q, hq, h2 q hq⟩
  · intro hd
    cases hq : qy with
    | none => rfl
    | some q => exact absurd (h1.mpr (by simp [hq])) hd

theorem queryValidity_some
    {Message ExtraState1 Node1 Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (qok : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID → Event →
        Query1 → Prop) (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (base : EnumeratedNetwork.Transition Context2 Nonce) (qy : Option Query1)
    (h : ProofBuilder.QueryValidity crypto codec qok st base qy) :
    ∀ d c l, base = .local_ d c l → d < st.nodes.length ∧ st.nodes[d]!.isSome →
      ∃ q, qy = some q := fun d c l hb hd =>
  let ⟨q, hq, _⟩ :=
      (queryValidity_local crypto codec qok st base qy d c l hb h).1 hd
  ⟨q, hq⟩

def nodesSendsBy (f : Node → Option ViewValue) (nodes : List (Option Node)) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => f n
    | none => none)

noncomputable def computeSendBy (f : Node → Option ViewValue)
    (nodes : List (Option Node)) : Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffRound.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesSendsBy f nodes))
  if id < nodes.length ∧ nodes[id]!.isSome then f nodes[id]!.get! else none

theorem nodesPrepareSends_by (nodes : List (Option Node)) :
    nodesPrepareSends nodes = nodesSendsBy (·.second.pp.send) nodes := rfl

theorem nodesPrecommitSends_by (nodes : List (Option Node)) :
    nodesPrecommitSends nodes = nodesSendsBy (·.second.p.send) nodes := rfl

theorem nodesCommitSends_by (nodes : List (Option Node)) :
    nodesCommitSends nodes = nodesSendsBy (·.second.c.send) nodes := rfl

theorem computePrepareSend_by (nodes : List (Option Node)) :
    computePrepareSend nodes = computeSendBy (·.second.pp.send) nodes := rfl

theorem computeCommitSend_by_at (nodes : List (Option Node)) (k : Nat) :
    (if k < nodes.length ∧ nodes[k]!.isSome ∧
        nodes[k]!.get!.second.c.send.isSome then
      some nodes[k]!.get!.second.c.send.get! else none) =
    (if k < nodes.length ∧
        nodes[k]!.isSome then nodes[k]!.get!.second.c.send else none) := by
  by_cases h1 : k < nodes.length ∧ nodes[k]!.isSome
  · obtain ⟨ha, hb⟩ := h1
    simp only [ha, hb, true_and, and_self, ↓reduceIte]
    cases h : nodes[k]!.get!.second.c.send <;> simp
  · rw [ite_eq_right (fun h => absurd ⟨h.1, h.2.1⟩ h1), ite_eq_right h1]

theorem computePrecommitSend_by_at (nodes : List (Option Node)) (k : Nat) :
    (if k < nodes.length ∧ nodes[k]!.isSome ∧
        nodes[k]!.get!.second.p.send.isSome then
      some nodes[k]!.get!.second.p.send.get! else none) =
    (if k < nodes.length ∧
        nodes[k]!.isSome then nodes[k]!.get!.second.p.send else none) := by
  by_cases h1 : k < nodes.length ∧ nodes[k]!.isSome
  · obtain ⟨ha, hb⟩ := h1
    simp only [ha, hb, true_and, and_self, ↓reduceIte]
    cases h : nodes[k]!.get!.second.p.send <;> simp
  · rw [ite_eq_right (fun h => absurd ⟨h.1, h.2.1⟩ h1), ite_eq_right h1]

theorem computePrecommitSend_by (nodes : List (Option Node)) :
    computePrecommitSend nodes = computeSendBy (·.second.p.send) nodes :=
      computePrecommitSend_by_at nodes _

theorem computeCommitSend_by (nodes : List (Option Node)) :
    computeCommitSend nodes = computeSendBy (·.second.c.send) nodes :=
  computeCommitSend_by_at nodes _

theorem nodesSendsBy_length (f : Node → Option ViewValue)
    (nodes : List (Option Node)) : (nodesSendsBy f nodes).length =
      nodes.length := by
  simp [nodesSendsBy]

theorem nodesSendsBy_at (f : Node → Option ViewValue)
    (nodes : List (Option Node)) (i : Nat) (hi : i < nodes.length) :
    (nodesSendsBy f nodes)[i]! =
      if nodes[i]!.isSome then f nodes[i]!.get! else none := by
  rw [getElem!_pos _ i (by simpa [nodesSendsBy] using hi),
      getElem!_pos nodes i hi]
  simp only [nodesSendsBy, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  cases nodes[i] <;> simp

theorem seqMatch_sub_honest_by (f : Node → Option ViewValue)
    (nodes : List (Option Node)) (v : Option ViewValue) (hv : v.isSome) :
    Partition.sub_ (SpecLibrary.seqMatch (nodesSendsBy f nodes) v)
      (AbstractHotStuffRound.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, nodesSendsBy,
              AbstractHotStuffRound.seqHonest, EnumeratedNetwork.honestNodes],
    fun i h h' hi => ?_⟩
  simp only [SpecLibrary.seqMatch, nodesSendsBy, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, decide_eq_true_eq] at hi
  simp only [seqHonest_eq_gen, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split at hi
  · rename_i heq; simp [heq]
  · subst hi; simp at hv

theorem honestMajorities_unpack {V : Type} (honest : Nat)
    (sends : List (Option V)) (i : Nat) (hi : i < sends.length)
    (h : (SpecLibrary.honestMajorities honest sends)[i]! = true) :
    sends[i]!.isSome ∧ Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[i]!)) := by
  rw [getElem!_pos _ i (by simpa [SpecLibrary.honestMajorities] using hi)] at h
  rw [getElem!_pos sends i hi]
  simpa [SpecLibrary.honestMajorities] using h

theorem honestMajorities_pack {V : Type} (honest : Nat)
    (sends : List (Option V)) (i : Nat)
    (hi : i < sends.length) (h1 : sends[i]!.isSome)
    (h2 : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[i]!))) :
    (SpecLibrary.honestMajorities honest sends)[i]! = true := by
  rw [getElem!_pos _ i (by simpa [SpecLibrary.honestMajorities] using hi)]
  rw [getElem!_pos sends i hi] at h1 h2
  simp [SpecLibrary.honestMajorities, h1, h2]

theorem sends_unique_by (f : Node → Option ViewValue)
    (nodes : List (Option Node)) (j : Nat) (h1 : j < nodes.length)
    (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractHotStuffRound.seqHonest nodes))
      (nodesSendsBy f nodes))[j]!) (h3 : (nodesSendsBy f nodes)[j]!.isSome) :
    computeSendBy f nodes = (nodesSendsBy f nodes)[j]! := by
  set hpart := AbstractHotStuffRound.seqHonest nodes with hhpart
  set sends := nodesSendsBy f nodes with hsends
  set hm := SpecLibrary.honestMajorities (Partition.count hpart) sends with hhm
  have hlen : sends.length = nodes.length := nodesSendsBy_length f nodes
  have hmlen : hm.length =
      nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
  have hkj : SeqUtil.find hm ≤ j :=
      SeqUtil.find_le_of_getElem! hm j (by omega) h2
  set k := SeqUtil.find hm with hk
  have hkl : k < nodes.length := by omega
  have hmk : hm[k]! = true := by
    rw [getElem!_pos hm k (by omega)]; exact (SeqUtil.find_spec hm).2 (by omega)
  obtain ⟨hsk, mk⟩ := honestMajorities_unpack _ sends k (by omega) hmk
  obtain ⟨-, mj⟩ := honestMajorities_unpack _ sends j (by omega) h2
  obtain ⟨i, hi, hij, hik⟩ :=
    Partition.majorities_intersect _ _ _ (seqMatch_sub_honest_by f nodes _ h3)
    (seqMatch_sub_honest_by f nodes _ hsk) mj mk
  have match_at : ∀ v, (SpecLibrary.seqMatch sends v)[i]! = true →
      sends[i]! = v := by
    intro v hv
    have hil : i < sends.length := by simpa [SpecLibrary.seqMatch] using hi
    rw [getElem!_pos _ i (by simpa [SpecLibrary.seqMatch] using hil)] at hv
    rw [getElem!_pos sends i hil]
    simpa [SpecLibrary.seqMatch] using hv
  have hjk : sends[j]! = sends[k]! :=
      (match_at _ hij).symm.trans (match_at _ hik)
  rw [hjk]
  rw [hsends, nodesSendsBy_at f nodes k hkl] at hsk ⊢
  have hks : nodes[k]!.isSome := by
    by_contra hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hsk
  simp only [computeSendBy, ← hhpart, ← hsends, ← hhm, ← hk, hkl, hks,
      and_self, ↓reduceIte]

theorem computeSendBy_monotone (f : Node → Option ViewValue)
    (nodes nodes' : List (Option Node)) (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length → nodes[i]!.isSome →
      (f nodes[i]!.get!).isSome → f nodes'[i]!.get! = f nodes[i]!.get!)
    (hc : (computeSendBy f nodes).isSome) :
    computeSendBy f nodes' = computeSendBy f nodes := by
  have hhon : AbstractHotStuffRound.seqHonest nodes' =
      AbstractHotStuffRound.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractHotStuffRound.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractHotStuffRound.seqHonest,
            EnumeratedNetwork.honestNodes] using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractHotStuffRound.seqHonest,
          EnumeratedNetwork.honestNodes] using this
  have hpers : ∀ i, i < nodes.length → (nodesSendsBy f nodes)[i]!.isSome →
      (nodesSendsBy f nodes')[i]! = (nodesSendsBy f nodes)[i]! := by
    intro i hi hs
    rw [nodesSendsBy_at f nodes i hi] at hs ⊢
    rw [nodesSendsBy_at f nodes' i (by omega), h2 i hi]
    by_cases hn : nodes[i]!.isSome
    · simp only [hn, ↓reduceIte] at hs ⊢; exact h3 i hi hn hs
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hs
  set honest :=
      Partition.count (AbstractHotStuffRound.seqHonest nodes) with hhonest
  set sends := nodesSendsBy f nodes with hsends
  set sends' := nodesSendsBy f nodes' with hsends'
  set hm := SpecLibrary.honestMajorities honest sends with hhm
  set id := SeqUtil.find hm with hid
  have hlen : sends.length = nodes.length := nodesSendsBy_length f nodes
  have hlen' : sends'.length = nodes.length :=
      (nodesSendsBy_length f nodes').trans h1
  have hcs : computeSendBy f nodes =
      if id < nodes.length ∧
        nodes[id]!.isSome then f nodes[id]!.get! else none := rfl
  rw [hcs] at hc ⊢
  split at hc
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have hidl := hcond.1
    have hsid : sends[id]! = f nodes[id]!.get! := by
      rw [hsends, nodesSendsBy_at f nodes id hidl]; simp
          only [hcond.2, ↓reduceIte]
    have hmlen : hm.length =
        nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
    have hmid : hm[id]! = true := by
      rw [getElem!_pos hm id (by omega)]; exact
          (SeqUtil.find_spec hm).2 (by omega)
    have hmaj := (honestMajorities_unpack _ sends id (by omega) hmid).2
    have hsid' : sends'[id]! = sends[id]! :=
        hpers id hidl (by rw [hsid]; exact hc)
    have hsub : Partition.sub_ (SpecLibrary.seqMatch sends sends[id]!)
        (SpecLibrary.seqMatch sends' sends'[id]!) = true := by
      rw [Partition.sub_iff]
      refine ⟨by simp [SpecLibrary.seqMatch, hlen, hlen'], fun i h h' hi => ?_⟩
      have hil :
          i < nodes.length := by simpa [SpecLibrary.seqMatch, hlen] using h
      simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, Fin.getElem_fin,
        decide_eq_true_eq] at hi ⊢
      rw [← getElem!_pos sends i (by omega)] at hi
      rw [← getElem!_pos sends' i (by omega), hsid',
          hpers i hil (by rw [hi, hsid]; exact hc), hi]
    have hmaj' : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends' sends'[id]!)) = true := by
      have hle := Partition.less_eq _ _ hsub
      simp only [Quorum.majority, decide_eq_true_eq] at hmaj ⊢
      omega
    have hm' : (SpecLibrary.honestMajorities
        (Partition.count (AbstractHotStuffRound.seqHonest nodes'))
          sends')[id]! = true := by
      rw [hhon, ← hhonest]
      exact honestMajorities_pack _ _ id (by omega)
          (by rw [hsid', hsid]; exact hc) hmaj'
    have := sends_unique_by f nodes' id (by rw [h1]; exact hidl) hm'
        (by rw [hsid', hsid]; exact hc)
    rw [this, hsid', hsid]
  · simp at hc

theorem vote_nextNodeLocal_active {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr) :
    AbstractRelayedVote.nextNodeLocal vv crypto codec send ex
      size time tr node =
      AbstractRelayedVote.nextNodeActive vv crypto codec send ex
        size time tr node (ex.ctxok &&
          ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
          tr.abs.ctxok)) := by
  have hr : AbstractRelayedVote.RetireOk node tr := by
    unfold AbstractRelayedVote.Broken at hk
    unfold AbstractRelayedVote.RetireOk
    split
    · rename_i hb; rw [hb] at hk; simp only [true_and, not_or, not_not] at hk
      unfold AbstractRelayedVote.RetireOk at hk; rw [hb] at hk; exact hk.2
    · trivial
  unfold AbstractRelayedVote.nextNodeLocal
  simp only [hr, ↓reduceIte, hk, decide_false, Bool.not_false]

theorem retireOk_of_not_broken {Private Nonce : Type}
    (ex : AbstractRelayedVote.ExtraState Private)
    (node : AbstractRelayedVote.Node)
    (tr : AbstractRelayedVote.Transition Private Nonce)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr) :
      AbstractRelayedVote.RetireOk node tr := by
  unfold AbstractRelayedVote.Broken at hk
  unfold AbstractRelayedVote.RetireOk
  split
  · rename_i hb; rw [hb] at hk; simp only [true_and, not_or, not_not] at hk
    unfold AbstractRelayedVote.RetireOk at hk; rw [hb] at hk; exact hk.2
  · trivial

theorem vote_nextNodeLocal_send {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr) (h : node.send.isSome) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).send = node.send := by
  have hns : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk
    split
    · rintro ⟨-, h2, -⟩
      cases hs : node.send <;> simp_all
    · exact id
  rw [vote_nextNodeLocal_active vv crypto codec send ex size time tr node hk]
  unfold AbstractRelayedVote.nextNodeActive
  by_cases hret : AbstractRelayedVote.Retiring time tr
  · simp only [hret, ↓reduceIte]
  simp only [hret, hns, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩ <;>
    simp only [EnumeratedNetwork.transitionEvent,
                        apply_ite AbstractRelayedVote.Node.send, ite_self]
  all_goals generalize ctx.interrupt () = ctrl
  all_goals cases ctrl <;> simp only [ite_self]

theorem nextNodes_getElem! {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]! = st.nodes[i]! ∨
    ∃ c l, tr.base = .local_ i c l ∧ i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]! = some ⟨
        _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
          pcall.first st.extra.first (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 qy) st.nodes[i]!.get!.first,
        ⟨AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
          (codecP codec) (computePrepareSend st.nodes)
            st.extra.second.pp st.nodes.length
          st.time (transition2 crypto codec tr ctx0 qy)
            st.nodes[i]!.get!.second.pp,
        AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
          (codecPC codec) (computePrecommitSend st.nodes)
            st.extra.second.p st.nodes.length
          st.time (transition3 crypto codec tr ctx0 qy)
            st.nodes[i]!.get!.second.p,
        AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
          (codecC codec) (computeCommitSend st.nodes)
            st.extra.second.c st.nodes.length
          st.time (transition4 crypto codec tr ctx0 qy)
            st.nodes[i]!.get!.second.c⟩⟩ := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · left; exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy i
        (by rw [hb]; trivial)
  · by_cases hdi : d = i
    · subst hdi
      by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
      · right
        refine ⟨c, l, rfl, hd.1, hd.2, ?_⟩
        rw [nextNodes_local pcall crypto codec ctx0 st tr qy d c l hb
          hd, getElem!_def, List.getElem?_set_self hd.1]
      · left; rw [nextNodes_noop pcall crypto codec ctx0 st tr qy
            (by rw [hb]; exact hd)]
    · left; exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy i
          (by rw [hb]; exact hdi)

theorem nextNodes_p_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hk : ∀ c l, tr.base = .local_ i c l →
      ¬ AbstractRelayedVote.Broken st.extra.second.pp
        st.nodes[i]!.get!.second.pp (transition2 crypto codec tr ctx0 qy))
    (h : st.nodes[i]!.get!.second.pp.send.isSome) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.second.pp.send =
      st.nodes[i]!.get!.second.pp.send := by
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      i with he | ⟨c, l, hb, -, -, he⟩
  · rw [he]
  · rw [he]; exact vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ (hk c l hb) h

theorem nextNodes_pc_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hk : ∀ c l, tr.base = .local_ i c l →
      ¬ AbstractRelayedVote.Broken st.extra.second.p
        st.nodes[i]!.get!.second.p (transition3 crypto codec tr ctx0 qy))
    (h : st.nodes[i]!.get!.second.p.send.isSome) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.second.p.send =
      st.nodes[i]!.get!.second.p.send := by
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      i with he | ⟨c, l, hb, -, -, he⟩
  · rw [he]
  · rw [he]; exact vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ (hk c l hb) h

theorem nextNodes_c_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (i : Nat)
    (hk : ∀ c l, tr.base = .local_ i c l →
      ¬ AbstractRelayedVote.Broken st.extra.second.c
        st.nodes[i]!.get!.second.c (transition4 crypto codec tr ctx0 qy))
    (h : st.nodes[i]!.get!.second.c.send.isSome) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.second.c.send =
      st.nodes[i]!.get!.second.c.send := by
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      i with he | ⟨c, l, hb, -, -, he⟩
  · rw [he]
  · rw [he]; exact vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ (hk c l hb) h

theorem computePrepareSend_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hk : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.pp.send.isSome →
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.second.pp.send =
        st.nodes[i]!.get!.second.pp.send)
    (h : (computePrepareSend st.nodes).isSome) :
    computePrepareSend (next pcall crypto codec ctx0 st tr qy).nodes =
      computePrepareSend st.nodes := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
    computePrepareSend_by, computePrepareSend_by]
  rw [computePrepareSend_by] at h
  exact computeSendBy_monotone _ _ _
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i)
    (fun i hi hn hs => hk i hi hn hs) h

theorem computePrecommitSend_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hk : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.p.send.isSome →
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.second.p.send =
        st.nodes[i]!.get!.second.p.send)
    (h : (computePrecommitSend st.nodes).isSome) :
    computePrecommitSend (next pcall crypto codec ctx0 st tr qy).nodes =
      computePrecommitSend st.nodes := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
    computePrecommitSend_by, computePrecommitSend_by]
  rw [computePrecommitSend_by] at h
  exact computeSendBy_monotone _ _ _
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i)
    (fun i hi hn hs => hk i hi hn hs) h

theorem computeCommitSend_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hk : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.c.send.isSome →
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.second.c.send =
        st.nodes[i]!.get!.second.c.send)
    (h : (computeCommitSend st.nodes).isSome) :
    computeCommitSend (next pcall crypto codec ctx0 st tr qy).nodes =
      computeCommitSend st.nodes := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
    computeCommitSend_by, computeCommitSend_by]
  rw [computeCommitSend_by] at h
  exact computeSendBy_monotone _ _ _
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i)
    (fun i hi hn hs => hk i hi hn hs) h

theorem preprepare_nextNodeLocal_recv {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node) (h : node.recv.isSome)
    (hr : ¬ _root_.AbstractPreprepare.Retiring time tr)
    (hl : _root_.AbstractPreprepare.RetireOk node tr) :
    _root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node = node := by
  unfold _root_.AbstractPreprepare.nextNodeLocal
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  refine ite_eq_right fun hm => ?_
  unfold _root_.AbstractPreprepare.MessageTransitionOk at hm
  split at hm
  · unfold _root_.AbstractPreprepare.AcceptMessage at hm
    dsimp only at hm
    split at hm
    · obtain ⟨-, -, -, -, h5, -⟩ := hm
      cases hr : node.recv <;> simp_all
    · exact hm
  · exact hm

theorem vote_nextExtra_deadline {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (hc : ex.ctxok = true) (hr : retiring = false ∨ ex.deadline = none) (h :
      (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
      ctxstep perturb send send' delivered' retiring latchbreak leaderHonest certok
        tr).deadline.isSome) : send'.isSome := by
  unfold AbstractRelayedVote.nextExtra at h
  simp only [hc] at h
  rcases hr with hr | hr
  · simp only [hr] at h
    split_ifs at h <;> simp_all [Option.isSome_iff_ne_none]
  · split_ifs at h <;> simp_all [Option.isSome_iff_ne_none]

theorem transition1_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition1 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol2Sum.lockstep1 codec
        (.local_ d (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l))
            tr.abs.first := by
  simp only [transition1, hb]

theorem transition2_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition2 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l)))
      tr.abs.second.pp := by
  simp only [transition2, hb]

theorem transition3_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition3 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l)))
      tr.abs.second.p := by
  simp only [transition3, hb]

theorem transition4_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition4 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l)))
      tr.abs.second.c := by
  simp only [transition4, hb]

theorem lockstep1_local {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
        (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol3.lockstep1 codec (.local_ d ctx l) =
      .local_ d ctx.pp l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol3.lockstep1
  cases l with
  | message => dsimp only; split_ifs <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

theorem lockstep2_local {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
        (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol3.lockstep2 codec (.local_ d ctx l) =
      .local_ d ctx.p l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol3.lockstep2
  cases l with
  | message => dsimp only; split_ifs <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

theorem lockstep3_local {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
        (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol3.lockstep3 codec (.local_ d ctx l) =
      .local_ d ctx.c l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol3.lockstep3
  cases l with
  | message => dsimp only; split_ifs <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

theorem sumLockstep1_local {M1 M2 C1 C2 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 C2)
        (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol2Sum.lockstep1 codec (.local_ d ctx l) =
      .local_ d ctx.first l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol2Sum.lockstep1
  cases l with
  | message _ _ msg _ => dsimp only; split <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

theorem sumLockstep2_local {M1 M2 C1 C2 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 C2)
        (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l) =
      .local_ d ctx.second l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol2Sum.lockstep2
  cases l with
  | message _ _ msg _ => dsimp only; split <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

def RetiringStep {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l => ctx.retire () = true ∧
      (match l with | .timeout t => t ≤ st.time | _ => True)
  | .global _ => False

theorem transition1_retiring {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3 P4) (hb : tr.base = .local_ d c l) :
    _root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [_root_.AbstractPreprepare.Retiring, RetiringStep, hb,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.preprepareContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep1_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    rw [h1]
    simp only [_root_.AbstractPreprepare.Retiring, RetiringStep, hb]
    rcases hl1 with h | h <;>  subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.preprepareContext]

theorem transition2_retiring {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3 P4) (hb : tr.base = .local_ d c l) :
    AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition2_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [AbstractRelayedVote.Retiring, RetiringStep, hb,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.prepareContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    obtain ⟨l2, h2, hl2⟩ :=
        lockstep1_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h1, h2]
    simp only [AbstractRelayedVote.Retiring, RetiringStep, hb]
    rcases hl1 with h | h <;> rcases hl2 with h' | h' <;> subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.prepareContext]

theorem transition3_retiring {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3 P4) (hb : tr.base = .local_ d c l) :
    AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition3_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [AbstractRelayedVote.Retiring, RetiringStep, hb,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.precommitContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    obtain ⟨l2, h2, hl2⟩ :=
        lockstep2_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h1, h2]
    simp only [AbstractRelayedVote.Retiring, RetiringStep, hb]
    rcases hl1 with h | h <;> rcases hl2 with h' | h' <;> subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.precommitContext]

theorem transition4_retiring {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3 P4) (hb : tr.base = .local_ d c l) :
    AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition4_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [AbstractRelayedVote.Retiring, RetiringStep, hb,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.commitContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    obtain ⟨l2, h2, hl2⟩ :=
        lockstep3_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h1, h2]
    simp only [AbstractRelayedVote.Retiring, RetiringStep, hb]
    rcases hl1 with h | h <;> rcases hl2 with h' | h' <;> subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.commitContext]

theorem transition1_retireOk {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : _root_.AbstractPreprepare.Node) (hb : tr.base = .local_ d c l) :
    _root_.AbstractPreprepare.RetireOk node
      (transition1 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [_root_.AbstractPreprepare.RetireOk, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.preprepareContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep1_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    rw [h1]
    simp only [_root_.AbstractPreprepare.RetireOk]
    rcases hl1 with h | h <;>  subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.preprepareContext]

theorem transition2_retireOk {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractRelayedVote.Node) (hb : tr.base = .local_ d c l) :
    AbstractRelayedVote.RetireOk node
      (transition2 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition2_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [AbstractRelayedVote.RetireOk, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.prepareContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    obtain ⟨l2, h2, hl2⟩ :=
        lockstep1_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h1, h2]
    simp only [AbstractRelayedVote.RetireOk]
    rcases hl1 with h | h <;> rcases hl2 with h' | h' <;> subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.prepareContext]

theorem transition3_retireOk {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractRelayedVote.Node) (hb : tr.base = .local_ d c l) :
    AbstractRelayedVote.RetireOk node
      (transition3 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition3_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [AbstractRelayedVote.RetireOk, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.precommitContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    obtain ⟨l2, h2, hl2⟩ :=
        lockstep2_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h1, h2]
    simp only [AbstractRelayedVote.RetireOk]
    rcases hl1 with h | h <;> rcases hl2 with h' | h' <;> subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.precommitContext]

theorem transition4_retireOk {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractRelayedVote.Node) (hb : tr.base = .local_ d c l) :
    AbstractRelayedVote.RetireOk node
      (transition4 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition4_local crypto codec tr ctx0 q d c l hb]
  cases l with
  | timeout t | interrupt =>
    simp [AbstractRelayedVote.RetireOk, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2,
      AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.commitContext]
  | message cr src msg ps =>
    obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c)
      (.message cr src msg ps)
    obtain ⟨l2, h2, hl2⟩ :=
        lockstep3_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h1, h2]
    simp only [AbstractRelayedVote.RetireOk]
    rcases hl1 with h | h <;> rcases hl2 with h' | h' <;> subst_vars <;>
      simp [HotStuffRoundImplementation.context,
        HotStuffRoundImplementation.commitContext]

theorem pNodeAt_local {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    pNodeAt st tr = st.nodes[d]!.get!.second.pp := by
  unfold pNodeAt; rw [hb]; exact ite_eq_left hd

theorem pcNodeAt_local {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    pcNodeAt st tr = st.nodes[d]!.get!.second.p := by
  unfold pcNodeAt; rw [hb]; exact ite_eq_left hd

theorem cNodeAt_local {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    cNodeAt st tr = st.nodes[d]!.get!.second.c := by
  unfold cNodeAt; rw [hb]; exact ite_eq_left hd

theorem latchStep_local {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : LatchStep st tr)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hr : RetiredAt st.nodes[d]!.get!) : c.retire () = true := by
  unfold LatchStep at hl; rw [hb] at hl; exact hl ⟨hd.1, hd.2, hr⟩

theorem latchStep_children {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : LatchStep st tr) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    _root_.AbstractPreprepare.RetireOk st.nodes[d]!.get!.first
      (transition1 crypto codec tr ctx0 (some q)) ∧
    AbstractRelayedVote.RetireOk st.nodes[d]!.get!.second.pp
      (transition2 crypto codec tr ctx0 (some q)) ∧
    AbstractRelayedVote.RetireOk st.nodes[d]!.get!.second.p
      (transition3 crypto codec tr ctx0 (some q)) ∧
    AbstractRelayedVote.RetireOk st.nodes[d]!.get!.second.c
      (transition4 crypto codec tr ctx0 (some q)) := by
  refine
    ⟨(transition1_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_,
    (transition2_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_,
    (transition3_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_,
    (transition4_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_⟩ <;>
    exact latchStep_local st tr d c l hl hb hd
      (by unfold RetiredAt; simp only [h, true_or, or_true])

theorem not_broken_children {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (ctx0 : Context) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hs : Sane st) (hl : LatchStep st tr) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    ¬ AbstractRelayedVote.Broken st.extra.second.pp st.nodes[d]!.get!.second.pp
        (transition2 crypto codec tr ctx0 (some q)) ∧
    ¬ AbstractRelayedVote.Broken st.extra.second.p st.nodes[d]!.get!.second.p
        (transition3 crypto codec tr ctx0 (some q)) ∧
    ¬ AbstractRelayedVote.Broken st.extra.second.c st.nodes[d]!.get!.second.c
        (transition4 crypto codec tr ctx0 (some q)) := by
  obtain ⟨-, h2, h3, h4⟩ :=
      latchStep_children crypto codec st tr ctx0 q d c l hl hb hd
  obtain ⟨-, hp, hpc, hc, -⟩ := hs
  unfold AbstractRelayedVote.Broken
  refine ⟨?_, ?_, ?_⟩ <;> rintro (h | ⟨-, h⟩)
  · exact hp h
  · exact h h2
  · exact hpc h
  · exact h h3
  · exact hc h
  · exact h h4

theorem vote_nextNodeActive_retiring {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (ctxok : Bool) (hr : AbstractRelayedVote.Retiring time tr) :
    AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time
      tr node ctxok =
      { node with vproof := none, recv := none, retired := node.retired ||
                   node.send.isSome } := by
  unfold AbstractRelayedVote.nextNodeActive
  exact ite_eq_left hr

theorem vote_nextNodeActive_retired {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (ctxok : Bool) (hnr : ¬ AbstractRelayedVote.Retiring time tr) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node ctxok).retired = node.retired := by
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩ <;>
    simp only [EnumeratedNetwork.transitionEvent,
                        apply_ite AbstractRelayedVote.Node.retired, ite_self]
  all_goals generalize ctx.interrupt () = ctrl
  all_goals cases ctrl <;> simp only [ite_self]

theorem preprepare_nextNodeLocal_retiring {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node)
    (d : Nat) (c : PreprepareAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hr : _root_.AbstractPreprepare.Retiring time tr)
    (hl : _root_.AbstractPreprepare.RetireOk node tr) :
    _root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node =
      { recv := none, retired := node.retired ||
          (decide (d = leader) && ex.send.isSome) } := by
  unfold _root_.AbstractPreprepare.nextNodeLocal
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte, hb]

theorem preprepare_nextNodeLocal_retired {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node)
    (hr : ¬ _root_.AbstractPreprepare.Retiring time tr)
    (hl : _root_.AbstractPreprepare.RetireOk node tr) :
    (_root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node).retired = node.retired := by
  unfold _root_.AbstractPreprepare.nextNodeLocal
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  split_ifs
  · split <;> rfl
  · rfl

theorem nextNodes_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hs : Sane st) (hl : LatchStep st tr) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let n := st.nodes[d]!.get!
    let tr1 := transition1 crypto codec tr ctx0 (some q)
    let tr2 := transition2 crypto codec tr ctx0 (some q)
    let tr3 := transition3 crypto codec tr ctx0 (some q)
    let tr4 := transition4 crypto codec tr ctx0 (some q)
    (nextNodes crypto codec ctx0 pcall st tr (some q))[d]! = some ⟨
      _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
        pcall.first st.extra.first
        (decide (LeaderOkC st)) (leader st) st.time tr1 n.first,
      ⟨AbstractRelayedVote.nextNodeActive pcall.second.pp crypto
        (codecP codec) (computePrepareSend st.nodes)
          st.extra.second.pp st.nodes.length
        st.time tr2 n.second.pp
        (st.extra.second.pp.ctxok && ((st.extra.second.pp.ctxok &&
          decide (AbstractRelayedVote.ContextStepOk n.second.pp tr2)) ||
            tr2.abs.ctxok)),
      AbstractRelayedVote.nextNodeActive pcall.second.p crypto
        (codecPC codec) (computePrecommitSend st.nodes)
          st.extra.second.p st.nodes.length
        st.time tr3 n.second.p
        (st.extra.second.p.ctxok && ((st.extra.second.p.ctxok &&
          decide (AbstractRelayedVote.ContextStepOk n.second.p tr3)) ||
            tr3.abs.ctxok)),
      AbstractRelayedVote.nextNodeActive pcall.second.c crypto
        (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
          st.nodes.length
        st.time tr4 n.second.c
        (st.extra.second.c.ctxok && ((st.extra.second.c.ctxok &&
          decide (AbstractRelayedVote.ContextStepOk n.second.c tr4)) ||
            tr4.abs.ctxok))⟩⟩ := by
  intro n tr1 tr2 tr3 tr4
  obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hl hb hd
  rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb
    hd, getElem!_def,
    List.getElem?_set_self hd.1, vote_nextNodeLocal_active _ _ _
      _ _ _ _ _ _ hk2,
    vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk3,
    vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk4]

theorem nextNodes_dest_retired {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hs : Sane st) (hl : LatchStep st tr) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let n := st.nodes[d]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get!
    (RetiringStep st tr → n'.first.recv = none ∧ n'.first.retired =
        (n.first.retired ||
          (decide (d = leader st) && st.extra.first.send.isSome)) ∧
      n'.second.pp =
        { n.second.pp with vproof := none, recv := none,
                           retired := n.second.pp.retired ||
                             n.second.pp.send.isSome } ∧
      n'.second.p =
        { n.second.p with vproof := none, recv := none,
                          retired := n.second.p.retired ||
                            n.second.p.send.isSome } ∧
      n'.second.c =
        { n.second.c with vproof := none, recv := none,
                          retired := n.second.c.retired ||
                            n.second.c.send.isSome }) ∧
    (¬ RetiringStep st tr → n'.first.retired = n.first.retired ∧
        n'.second.pp.retired = n.second.pp.retired ∧
        n'.second.p.retired = n.second.p.retired ∧
        n'.second.c.retired = n.second.c.retired) ∧
    (n.second.pp.send.isSome → n'.second.pp.send = n.second.pp.send) ∧
    (n.second.p.send.isSome → n'.second.p.send = n.second.p.send) ∧
    (n.second.c.send.isSome → n'.second.c.send = n.second.c.send) := by
  intro n n'
  obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hl hb hd
  obtain ⟨hl1, -, -, -⟩ :=
      latchStep_children crypto codec st tr ctx0 q d c l hl hb hd
  have e := nextNodes_dest pcall crypto codec ctx0 st tr q d c l hs hl hb hd
  simp only at e
  have hn' : n' = (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! :=
      rfl
  rw [e, Option.get!_some] at hn'
  have hb1 : (transition1 crypto codec tr ctx0 (some q)).base =
      AbstractProtocol2Sum.lockstep1 codec
        (.local_ d (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l) := by
    rw [transition1_local crypto codec tr ctx0 q d c l hb]
  obtain ⟨l1, hl1', -⟩ :=
    sumLockstep1_local codec d (HotStuffRoundImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  rw [hl1'] at hb1
  refine ⟨fun hr => ?_, fun hr => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · have h1 := (transition1_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    have h2 := (transition2_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    have h3 := (transition3_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    have h4 := (transition4_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    rw [hn']
    simp only [preprepare_nextNodeLocal_retiring _ _ _ _ _ _ _ _ _ d
      _ l1 hb1 h1 hl1, vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ _ h2,
      vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ _ h3,
      vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ _ h4]
    exact ⟨trivial, rfl, rfl, rfl, rfl⟩
  · have h1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have h2 : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have h3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have h4 : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    rw [hn']
    exact ⟨preprepare_nextNodeLocal_retired _ _ _ _ _ _ _ _ _ h1 hl1,
      vote_nextNodeActive_retired _ _ _ _ _ _ _ _ _ _ h2,
      vote_nextNodeActive_retired _ _ _ _ _ _ _ _ _ _ h3,
      vote_nextNodeActive_retired _ _ _ _ _ _ _ _ _ _ h4⟩
  · have := vote_nextNodeLocal_send pcall.second.pp crypto (codecP codec)
      (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
        st.time _ n.second.pp hk2 hp
    rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk2] at this
    rw [hn']; exact this
  · have := vote_nextNodeLocal_send pcall.second.p crypto (codecPC codec)
      (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
        st.time _ n.second.p hk3 hp
    rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk3] at this
    rw [hn']; exact this
  · have := vote_nextNodeLocal_send pcall.second.c crypto (codecC codec)
      (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
        st.time _ n.second.c hk4 hp
    rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk4] at this
    rw [hn']; exact this

theorem nextNodes_node_facts {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q)
    (id : Nat) (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let n := st.nodes[id]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr qy)[id]!.get!
    (n.second.pp.send.isSome → n'.second.pp.send = n.second.pp.send) ∧
    (n.second.p.send.isSome → n'.second.p.send = n.second.p.send) ∧
    (n.second.c.send.isSome → n'.second.c.send = n.second.c.send) ∧
    (RetiredAt n → RetiredAt n') ∧
    (¬ RetiringStep st tr → (RetiredAt n' ↔ RetiredAt n)) := by
  intro n n'
  have hsame : (nextNodes crypto codec ctx0 pcall st tr qy)[id]! =
      st.nodes[id]! →
      (n.second.pp.send.isSome → n'.second.pp.send = n.second.pp.send) ∧
      (n.second.p.send.isSome → n'.second.p.send = n.second.p.send) ∧
      (n.second.c.send.isSome → n'.second.c.send = n.second.c.send) ∧
      (RetiredAt n → RetiredAt n') ∧
      (¬ RetiringStep st tr → (RetiredAt n' ↔ RetiredAt n)) := by
    intro he
    have : n' =
        n := by show (nextNodes crypto codec ctx0 pcall st tr qy)[id]!.get! =
                 _; rw [he]
    rw [this]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => h,
      fun _ => Iff.rfl⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · exact hsame (nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; trivial))
  by_cases hdi : d = id
  · subst hdi
    obtain ⟨q, rfl⟩ := hq d c l hb hid
    obtain ⟨hr, hnr, hp, hpc, hc⟩ :=
      nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs hl hb hid
    refine ⟨hp, hpc, hc, fun h => ?_, fun h => ?_⟩
    · by_cases hrs : RetiringStep st tr
      · obtain ⟨-, h1, h2, h3, h4⟩ := hr hrs
        unfold RetiredAt at h ⊢
        show n'.first.retired = true ∨ n'.second.pp.retired = true ∨
          n'.second.p.retired = true ∨ n'.second.c.retired = true
        rw [h1, h2, h3, h4]
        rcases h with h | h | h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (Or.inl
              (by show (n.second.pp.retired || n.second.pp.send.isSome) = true
                  rw [h]; rfl))
        · exact Or.inr (Or.inr (Or.inl
              (by show (n.second.p.retired || n.second.p.send.isSome) = true
                  rw [h]; rfl)))
        · exact Or.inr (Or.inr (Or.inr
              (by show (n.second.c.retired || n.second.c.send.isSome) = true
                  rw [h]; rfl)))
      · obtain ⟨h1, h2, h3, h4⟩ := hnr hrs
        unfold RetiredAt at h ⊢
        show n'.first.retired = true ∨ n'.second.pp.retired = true ∨
          n'.second.p.retired = true ∨ n'.second.c.retired = true
        rw [h1, h2, h3, h4]; exact h
    · obtain ⟨h1, h2, h3, h4⟩ := hnr h
      unfold RetiredAt
      show (n'.first.retired = true ∨ n'.second.pp.retired = true ∨
          n'.second.p.retired = true ∨ n'.second.c.retired = true) ↔ _
      rw [h1, h2, h3, h4]
  · exact hsame (nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact hdi))

theorem sends_durable_core {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) :
    let st' := next pcall crypto codec ctx0 st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length → st'.nodes[id]!.isSome =
        st.nodes[id]!.isSome) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.second.pp.send.isSome →
        st'.nodes[id]!.get!.second.pp.send =
          st.nodes[id]!.get!.second.pp.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.second.p.send.isSome →
        st'.nodes[id]!.get!.second.p.send = st.nodes[id]!.get!.second.p.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.second.c.send.isSome →
        st'.nodes[id]!.get!.second.c.send = st.nodes[id]!.get!.second.c.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      RetiredAt st.nodes[id]!.get! → RetiredAt st'.nodes[id]!.get!) ∧
    (¬ RetiringStep st tr →
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome →
        (RetiredAt st'.nodes[id]!.get! ↔ RetiredAt st.nodes[id]!.get!)) ∧
    (SomeRetired st.nodes → SomeRetired st'.nodes) ∧
    (¬ RetiringStep st tr →
        (SomeRetired st'.nodes ↔ SomeRetired st.nodes)) := by
  intro st'
  have hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy :=
    (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  have hlen := nextNodes_length pcall crypto codec ctx0 st tr qy
  have hsome := nextNodes_isSome pcall crypto codec ctx0 st tr qy
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  rw [hN]
  refine ⟨hlen, fun id _ => hsome id, fun id h => (F id ⟨h.1, h.2.1⟩).1 h.2.2,
    fun id h => (F id ⟨h.1, h.2.1⟩).2.1 h.2.2,
    fun id h => (F id ⟨h.1, h.2.1⟩).2.2.1 h.2.2, fun id h =>
      (F id ⟨h.1, h.2.1⟩).2.2.2.1 h.2.2,
    fun hr id h => (F id h).2.2.2.2 hr, ?_, fun hr => ⟨?_, ?_⟩⟩
  · rintro ⟨id, h1, h2, h3⟩
    exact ⟨id, hlen ▸ h1, (hsome id).trans h2, (F id ⟨h1, h2⟩).2.2.2.1 h3⟩
  · rintro ⟨id, h1, h2, h3⟩
    have h1' : id < st.nodes.length := hlen ▸ h1
    have h2' : st.nodes[id]!.isSome := (hsome id).symm.trans h2
    exact ⟨id, h1', h2', ((F id ⟨h1', h2'⟩).2.2.2.2 hr).1 h3⟩
  · rintro ⟨id, h1, h2, h3⟩
    exact ⟨id, hlen ▸ h1, (hsome id).trans h2,
      ((F id ⟨h1, h2⟩).2.2.2.2 hr).2 h3⟩

theorem interruptWake_not_send (ctrl : HotStuffRoundAPI.InterruptR)
    (u : PreprepareAPI.UnsealQ) (v : ViewValue) (pf : ViewProof) :
    HotStuffRoundImplementation.interruptWake ctrl u ≠ .send v pf := by
  unfold HotStuffRoundImplementation.interruptWake
  cases ctrl <;> dsimp only <;> (try split) <;> simp

theorem prepareInterruptHelper_send (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof) (h : HotStuffRoundImplementation.prepareInterruptHelper q c
        evt = .send v pf) : (q.first.nowSendableMessage c.unseal_ ()).isSome ∧
    pf = (q.first.nowSendableMessage c.unseal_ ()).get!.2.2 := by
  unfold HotStuffRoundImplementation.prepareInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · simp at h
    · split at h
      · split at h
        · rename_i heq
          split at h
          · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
            rw [heq]; exact ⟨rfl, h.2.symm⟩
          · simp at h
        · simp at h
      · simp at h

theorem prepareInterruptHelper_send_mayVote (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof) (h : HotStuffRoundImplementation.prepareInterruptHelper q c
        evt = .send v pf) : AbstractHotStuffRound.MayVoteOk c pf := by
  unfold HotStuffRoundImplementation.prepareInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · simp at h
    · split at h
      · rename_i hst
        split at h
        · split at h
          · rename_i hmv
            simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
            rw [← h.2]
            exact ⟨hmv, by simpa using hst⟩
          · simp at h
        · simp at h
      · simp at h

theorem precommitInterruptHelper_send (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof)
    (h : HotStuffRoundImplementation.precommitInterruptHelper q c
        evt = .send v pf) : (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome ∧
    pf = (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.2.1 := by
  unfold HotStuffRoundImplementation.precommitInterruptHelper
    HotStuffRoundImplementation.laterInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · rename_i heq
      split at heq
      · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
        rw [heq]; exact ⟨rfl, h.2.symm⟩
      · simp at heq
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp at h

theorem commitInterruptHelper_send (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof) (h : HotStuffRoundImplementation.commitInterruptHelper q c
        evt = .send v pf) : (q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome ∧
    pf = (q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.2.1 := by
  unfold HotStuffRoundImplementation.commitInterruptHelper
    HotStuffRoundImplementation.laterInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · rename_i heq
      split at heq
      · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
        rw [heq]; exact ⟨rfl, h.2.symm⟩
      · simp at heq
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp at h

theorem contextStepOk_lockstep2 {M1 M2 M3 M4 C1 C2 C3 Private Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 (JoinProgram3.U3 M2 M3 M4)))
    (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 RelayedVoteAPI.Context C2 C3))
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractRelayedVote.ExtraTransition Private)
    (node : AbstractRelayedVote.Node) (h : ¬ ctx.second.pp.retire () = true →
        AbstractRelayedVote.ValidSendContext ctx.second.pp)
    (hr : node.retired = true → ctx.second.pp.retire () = true) :
    AbstractRelayedVote.ContextStepOk node
      ({ base := AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)), abs :=
          a } :
        AbstractRelayedVote.Transition Private Nonce) := by
  obtain ⟨l1, h1, -⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l2, h2, -⟩ :=
    lockstep1_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  unfold AbstractRelayedVote.ContextStepOk AbstractRelayedVote.RetireOk
  simp only [h1, h2]
  exact ⟨fun hh => h hh.2, hr⟩

theorem contextStepOk_lockstep3 {M1 M2 M3 M4 C1 C2 C3 Private Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 (JoinProgram3.U3 M2 M3 M4)))
    (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 RelayedVoteAPI.Context C3))
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractRelayedVote.ExtraTransition Private)
    (node : AbstractRelayedVote.Node) (h : ¬ ctx.second.p.retire () = true →
        AbstractRelayedVote.ValidSendContext ctx.second.p)
    (hr : node.retired = true → ctx.second.p.retire () = true) :
    AbstractRelayedVote.ContextStepOk node
      ({ base := AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)), abs :=
          a } :
        AbstractRelayedVote.Transition Private Nonce) := by
  obtain ⟨l1, h1, -⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l2, h2, -⟩ :=
    lockstep2_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  unfold AbstractRelayedVote.ContextStepOk AbstractRelayedVote.RetireOk
  simp only [h1, h2]
  exact ⟨fun hh => h hh.2, hr⟩

theorem contextStepOk_lockstep4 {M1 M2 M3 M4 C1 C2 C3 Private Nonce : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 (JoinProgram3.U3 M2 M3 M4)))
    (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 RelayedVoteAPI.Context))
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractRelayedVote.ExtraTransition Private)
    (node : AbstractRelayedVote.Node) (h : ¬ ctx.second.c.retire () = true →
        AbstractRelayedVote.ValidSendContext ctx.second.c)
    (hr : node.retired = true → ctx.second.c.retire () = true) :
    AbstractRelayedVote.ContextStepOk node
      ({ base := AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)), abs :=
          a } :
        AbstractRelayedVote.Transition Private Nonce) := by
  obtain ⟨l1, h1, -⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l2, h2, -⟩ :=
    lockstep3_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  unfold AbstractRelayedVote.ContextStepOk AbstractRelayedVote.RetireOk
  simp only [h1, h2]
  exact ⟨fun hh => h hh.2, hr⟩

theorem vote_contextStepOk_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (q : Query) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : st.extra.second.pp.ctxok) (hl : LatchStep st tr) (h2 :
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
          tr.base (some q))
    (hb : tr.base = .local_ d c l) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let tr2 := transition2 crypto codec tr ctx0 (some q)
    let tr3 := transition3 crypto codec tr ctx0 (some q)
    let tr4 := transition4 crypto codec tr ctx0 (some q)
    let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
    let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
    AbstractRelayedVote.ContextStepOk (pNodeAt st tr) tr2 ∧
      (ValidPrepareContext st.nodes
        (HotStuffRoundImplementation.prepareContext q c evt2)
        → AbstractRelayedVote.ContextStepOk (pcNodeAt st tr) tr3) ∧
      (st.extra.second.p.ctxok → ValidPrecommitContext st.nodes
        (HotStuffRoundImplementation.precommitContext q c evt3)
        → AbstractRelayedVote.ContextStepOk (cNodeAt st tr) tr4) := by
  intro spec1 spec2 spec3 spec4 ctx0 tr2 tr3 tr4 evt2 evt3
  obtain ⟨hv1, hv2⟩ :=
      queryValidity_local crypto codec _ st tr.base (some q) d c l hb h2
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
    by_contra hn; exact absurd (hv2 hn) (by simp)
  obtain ⟨q', hq', hok⟩ := hv1 hd
  cases hq'
  obtain ⟨hok1, hok2, hok3, _⟩ := hok
  have hpp := AbstractPreprepare.nowSendable_old (hok1.1 c.unseal_)
  have hnode :
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes[d]!.get!
        = st.nodes[d]!.get!.second.pp := by
    show (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes))[d]!.get! = _
    rw [getElem!_nodes1, getElem!_sumNodes2]; cases st.nodes[d]! <;> rfl
  have hnode3 :
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes[d]!.get!
        = st.nodes[d]!.get!.second.p := by
    show (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes))[d]!.get! = _
    rw [getElem!_nodes2, getElem!_sumNodes2]; cases st.nodes[d]! <;> rfl
  have hlat : RetiredAt st.nodes[d]!.get! → c.retire () = true :=
    latchStep_local st tr d c l hl hb hd
  have hp : ¬ c.retire () = true → _ := fun hnr =>
    AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (AbstractRelayedVote.queryValid_sendable_old hok2
          ⟨h1, fun ⟨_, _, hret⟩ => hnr (hlat (by
        unfold RetiredAt; rw [hnode] at hret; exact Or.inr (Or.inl hret)))⟩
        (HotStuffRoundAPI.checkViewProof c.unseal_))
  have hp3 : st.extra.second.p.ctxok → ¬ c.retire () = true → _ :=
    fun hpcc hnr =>
    AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (AbstractRelayedVote.queryValid_sendable_old hok3
          ⟨hpcc, fun ⟨_, _, hret⟩ => hnr (hlat (by
        unfold RetiredAt; rw [hnode3] at hret
        exact Or.inr (Or.inr (Or.inl hret))))⟩
        (HotStuffRoundAPI.checkViewProof c.unseal_))
  generalize hevt : EnumeratedNetwork.transitionEvent crypto tr.base = evt
      at hpp hp hp3
  have htr2 : tr2 = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d (HotStuffRoundImplementation.context codec evt q c) l)))
        tr.abs.second.pp := by
    simp only [tr2, transition2, hb, ← hevt]
  have htr3 : tr3 = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d (HotStuffRoundImplementation.context codec evt q c) l)))
        tr.abs.second.p := by
    simp only [tr3, transition3, hb, ← hevt]
  have htr4 : tr4 = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d (HotStuffRoundImplementation.context codec evt q c) l)))
        tr.abs.second.c := by
    simp only [tr4, transition4, hb, ← hevt]
  rw [pNodeAt_local st tr d c l hb hd, pcNodeAt_local st tr d c l hb hd,
    cNodeAt_local st tr d c l hb hd]
  refine ⟨?_, fun hvp => ?_, fun hpcc hvpc => ?_⟩
  · rw [htr2]
    apply contextStepOk_lockstep2
    · intro _
      show AbstractRelayedVote.ValidSendContext
        (HotStuffRoundImplementation.prepareContext q c evt)
      unfold AbstractRelayedVote.ValidSendContext
      split
      next v pf heq =>
        obtain ⟨hs, hpf⟩ := prepareInterruptHelper_send q c evt v pf heq
        have hacc := (hpp.1.mp hs).2.2
        have hget := hpp.2 hs
        cases evt with
        | message msg sigs =>
          show (c.unseal_ pf ()).isSome
          rw [hpf, hget]; exact hacc.2.2.2.1
        | _ => simp only [_root_.AbstractPreprepare.AcceptMessage] at hacc
      · trivial
    · intro h; exact hlat (by unfold RetiredAt; exact Or.inr (Or.inl h))
  · rw [htr3]
    apply contextStepOk_lockstep3
    · intro hnr
      have hp := hp hnr
      show AbstractRelayedVote.ValidSendContext
        (HotStuffRoundImplementation.precommitContext q c evt)
      unfold AbstractRelayedVote.ValidSendContext
      split
      next v pf heq =>
        obtain ⟨hs, hpf⟩ := precommitInterruptHelper_send q c evt v pf heq
        have hacc := hp.1.mp hs
        have hget := (hp.2 hs).2.1
        cases evt with
        | message msg sigs =>
          rw [hnode] at hget
          show (c.unseal_ pf ()).isSome
          rw [hpf, hget]
          by_cases hvs : st.nodes[d]!.get!.second.pp.vproof.isSome
          · simp only [hvs, ↓reduceIte]
            exact hvp d hd hvs
          · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
            rcases hacc.2.2 with hc | hc
            · rw [hnode] at hc; exact absurd hc.2.2.1 hvs
            · rw [hnode] at hc
              have hex : AbstractRelayedVote.DecodeExclusive
                  (pcall0.second.pp (codecP codec)) :=
                hok2.2.2.2.2.2.2.2.2.2.2.2.1
              have hdc := hc.2.1.2.1
              have hnd : (AbstractRelayedVote.PrivateCall.decode
                  (pcall0.second.pp (codecP codec)) msg sigs).isSome
                    = false := by
                cases hh : (AbstractRelayedVote.PrivateCall.decode
                    (pcall0.second.pp (codecP codec)) msg sigs).isSome
                · rfl
                · have := hex msg sigs hh
                  rw [Option.isNone_iff_eq_none] at this
                  rw [this] at hdc; cases hdc
              unfold AbstractRelayedVote.messageProof
              simp only [hnd, Bool.false_eq_true, ↓reduceIte]
              rcases hc.2.1.2.2.2.2.1 with hv | ⟨-, hchk⟩
              · exact absurd hv hvs
              · exact hchk
        | _ => simp only [and_false] at hacc
      · trivial
    · intro h; exact hlat
          (by unfold RetiredAt; exact Or.inr (Or.inr (Or.inl h)))
  · rw [htr4]
    apply contextStepOk_lockstep4
    · intro hnr
      have hp := hp3 hpcc hnr
      show AbstractRelayedVote.ValidSendContext
        (HotStuffRoundImplementation.commitContext q c evt)
      unfold AbstractRelayedVote.ValidSendContext
      split
      next v pf heq =>
        obtain ⟨hs, hpf⟩ := commitInterruptHelper_send q c evt v pf heq
        have hacc := hp.1.mp hs
        have hget := (hp.2 hs).2.1
        cases evt with
        | message msg sigs =>
          rw [hnode3] at hget
          show (c.unseal_ pf ()).isSome
          rw [hpf, hget]
          by_cases hvs : st.nodes[d]!.get!.second.p.vproof.isSome
          · simp only [hvs, ↓reduceIte]
            exact hvpc d hd hvs
          · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
            rcases hacc.2.2 with hc | hc
            · rw [hnode3] at hc; exact absurd hc.2.2.1 hvs
            · rw [hnode3] at hc
              have hex : AbstractRelayedVote.DecodeExclusive
                  (pcall0.second.p (codecPC codec)) :=
                hok3.2.2.2.2.2.2.2.2.2.2.2.1
              have hdc := hc.2.1.2.1
              have hnd : (AbstractRelayedVote.PrivateCall.decode
                  (pcall0.second.p (codecPC codec)) msg sigs).isSome
                    = false := by
                cases hh : (AbstractRelayedVote.PrivateCall.decode
                    (pcall0.second.p (codecPC codec)) msg sigs).isSome
                · rfl
                · have := hex msg sigs hh
                  rw [Option.isNone_iff_eq_none] at this
                  rw [this] at hdc; cases hdc
              unfold AbstractRelayedVote.messageProof
              simp only [hnd, Bool.false_eq_true, ↓reduceIte]
              rcases hc.2.1.2.2.2.2.1 with hv | ⟨-, hchk⟩
              · exact absurd hv hvs
              · exact hchk
        | _ => simp only [and_false] at hacc
      · trivial
    · intro h
      exact hlat (by unfold RetiredAt; exact Or.inr (Or.inr (Or.inr h)))

theorem vote_nextNodeLocal_recv_char {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr) (hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv = node.recv ∨
    (node.recv = none ∧ ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx
      (.message cr src lmsg ps) ∧
      AbstractRelayedVote.AcceptCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∧
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let vote := (vv.decode lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := vote.raw,
          voters := vv.newCertificate ex.priv d vote.src vote.raw sigs }
      vv.certx ex.priv cert = some vote.val ∧
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, vote.val)) ∨
    (node.recv = none ∧ ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx
      (.message cr src lmsg ps) ∧
      AbstractRelayedVote.AcceptRelayedCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∧
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let dc := (vv.decodeCert lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := dc.1, voters := dc.2.1 }
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, send.get!)) := by
  generalize hR :
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = R
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk] at hR
  unfold AbstractRelayedVote.nextNodeActive at hR
  simp only [hnr, ↓reduceIte] at hR
  simp only [hok, ↓reduceIte] at hR
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩
  · left
    simpa [AbstractRelayedVote.InterruptWakeOk,
      AbstractRelayedVote.InterruptSendOk,
      AbstractRelayedVote.MessageVoteDormantOk,
      AbstractRelayedVote.MessageCertificateDormantOk] using hR.symm
  all_goals simp
      only [EnumeratedNetwork.transitionEvent,
          apply_ite AbstractRelayedVote.Node.recv]
      at hR
  all_goals generalize ctx.interrupt () = ctrl at hR
  all_goals cases ctrl
  all_goals simp only [ite_self] at hR
  all_goals try (left; exact hR.symm)
  all_goals split_ifs at hR with h1 h2 h3 h4 h5 h6
  all_goals try (left; exact hR.symm)
  all_goals first
    | (right; left
       obtain ⟨hr1, hr2⟩ := h4
       exact ⟨by simpa [Option.isNone_iff_eq_none] using hr1.2.2.2.1, _, _, _,
         _, _, _, rfl, hr1, hr2, hR.symm⟩)
    | (right; right
       exact ⟨by simpa [Option.isNone_iff_eq_none] using h6.2.2.1, _, _, _,
         _, _, _, rfl, h6, hR.symm⟩)

theorem vote_nextNodeLocal_recv_fresh_vproof {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr) (hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true) (h0 : node.recv = none)
    (h : (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv.isSome) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).vproof.isSome := by
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk] at h ⊢
  unfold AbstractRelayedVote.nextNodeActive at h ⊢
  simp only [hnr, ↓reduceIte] at h ⊢
  simp only [hok, ↓reduceIte] at h ⊢
  by_cases hw : AbstractRelayedVote.InterruptWakeOk node tr
  · simp only [hw, ↓reduceIte] at h ⊢
    split at h <;> (try split at h) <;> simp_all
  by_cases hs : AbstractRelayedVote.InterruptSendOk node tr
  · simp only [hw, hs, ↓reduceIte] at h ⊢
    split at h <;> (try split at h) <;> simp_all
  simp only [hw, hs, ↓reduceIte] at h ⊢
  by_cases hm : AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr
  · simp only [hm, ↓reduceIte] at h ⊢
    split at h
    · rename_i hb he
      dsimp only at h ⊢
      split_ifs at h with hr
      · have hv : node.vproof.isSome := by
          have := hr.1
          unfold AbstractRelayedVote.MessageVoteReceiveOk at this
          simp only [hb] at this
          exact this.2.2.1
        simp [hv]
      · simp_all
    · simp_all
  simp only [hm, ↓reduceIte] at h ⊢
  by_cases hmc : AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec
      ex size node tr
  · simp only [hmc, ↓reduceIte] at h ⊢
    split at h
    · dsimp only
      split <;> simp_all
    · simp_all
  · simp only [hmc, ↓reduceIte] at h
    simp_all

theorem vote_nextNodeLocal_recv {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (hc : ex.ctxok = true) (hs : AbstractRelayedVote.ContextStepOk node tr)
    (h : node.recv.isSome) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv.isSome := by
  have hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true := by simp [hc, hs]
  rcases vote_nextNodeLocal_recv_char vv crypto codec send ex size time tr node
      hk hnr hok with h' | ⟨h0, -⟩ | ⟨h0, -⟩
  · rw [h']; exact h
  · rw [h0] at h; cases h
  · rw [h0] at h; cases h

theorem next_global_time {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    ((next pcall crypto codec ctx0 st tr qy).time = st.time ∨
      (TickOk st ∧ (next pcall crypto codec ctx0 st tr qy).time =
          st.time + 1)) ∧
    ((next pcall crypto codec ctx0 st tr qy).stable = st.stable ∨
      (next pcall crypto codec ctx0 st tr qy).stable = true) := by
  unfold next
  rw [h]
  cases g <;> by_cases hc : TickOk st <;> simp [hc]

theorem next_local_time {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l) :
    (next pcall crypto codec ctx0 st tr qy).time = st.time ∧
    (next pcall crypto codec ctx0 st tr qy).stable = st.stable := by
  rw [next_local pcall crypto codec ctx0 st tr qy d c l h]
  exact ⟨rfl, rfl⟩

theorem nextExtra_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    nextExtra crypto codec ctx0 pcall st tr (some q) nodes' =
      let leader := HotStuffRoundRestriction.leader st
      let leaderok :=
        decide (leader < st.nodes.length ∧ st.nodes[leader]!.isSome)
      let psend0 := computePrepareSend st.nodes
      let psend0' := computePrepareSend nodes'
      let psend := if ReadyPrepare st.extra.second.pp.params st.nodes
        then psend0 else none
      let psend' := if ReadyPrepare st.extra.second.pp.params nodes'
        then psend0' else none
      let pcsend0 := computePrecommitSend st.nodes
      let pcsend0' := computePrecommitSend nodes'
      let pcsend := if ReadyPrecommit st.extra.second.p.params st.nodes
        then pcsend0 else none
      let pcsend' := if ReadyPrecommit st.extra.second.p.params nodes'
        then pcsend0' else none
      let csend0 := computeCommitSend st.nodes
      let csend0' := computeCommitSend nodes'
      let csend := if ReadyCommit st.extra.second.c.params st.nodes
        then csend0 else none
      let csend' := if ReadyCommit st.extra.second.c.params nodes'
        then csend0' else none
      let tr1 := transition1 crypto codec tr ctx0 (some q)
      let tr2 := transition2 crypto codec tr ctx0 (some q)
      let tr3 := transition3 crypto codec tr ctx0 (some q)
      let tr4 := transition4 crypto codec tr ctx0 (some q)
      let evt1 := EnumeratedNetwork.transitionEvent crypto tr1.base
      let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
      let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
      let evt4 := EnumeratedNetwork.transitionEvent crypto tr4.base
      let st2 := AbstractProtocol2Sum.state2 st
      ⟨{ _root_.AbstractPreprepare.nextExtra st.extra.first
          st.stable st.time st.delay
          (decide (_root_.AbstractPreprepare.InterruptTransitionOk leader
              leaderok st.extra.first tr1))
          (decide (AllPreprepareDelivered nodes')) tr.abs.first.deadline
          (HotStuffRoundImplementation.preprepareInterrupt c evt1)
          (decide (_root_.AbstractPreprepare.Retiring st.time tr1))
          (decide (_root_.AbstractPreprepare.Retiring st.time tr1 ∧
            d = leader)) with
        priv := tr.abs.first.priv },
       ⟨AbstractRelayedVote.nextExtra pcall.second.pp.certx st.stable st.time
        st.delay st.extra.second.pp (decide (True → ValidPrepareContext
          st.nodes (HotStuffRoundImplementation.prepareContext q c evt2)))
        (decide (AbstractRelayedVote.ContextStepOk (pNodeAt st tr) tr2))
        (decide (PerturbPrepareProtocolStable st nodes' tr2))
        psend psend' (decide (AllPrepareDelivered nodes'))
        (decide (AbstractRelayedVote.Retiring st.time tr2))
        (decide (¬ AbstractRelayedVote.RetireOk (pNodeAt st tr) tr2))
        (decide (AbstractRelayedVote.LeaderHonest
          (AbstractProtocol3.state1 st2)))
        (decide (AbstractRelayedVote.CertAtLeader st.extra.second.pp.params
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes'))))
          tr.abs.second.pp,
       AbstractRelayedVote.nextExtra pcall.second.p.certx st.stable st.time
        st.delay st.extra.second.p (decide (True → ValidPrecommitContext
          st.nodes (HotStuffRoundImplementation.precommitContext q c evt3)))
        (decide (AbstractRelayedVote.ContextStepOk (pcNodeAt st tr) tr3))
        (decide (PerturbPrecommitProtocolStable st nodes' tr3))
        pcsend pcsend' (decide (AllPrecommitDelivered nodes'))
        (decide (AbstractRelayedVote.Retiring st.time tr3))
        (decide (¬ AbstractRelayedVote.RetireOk (pcNodeAt st tr) tr3))
        (decide (AbstractRelayedVote.LeaderHonest
          (AbstractProtocol3.state2 st2)))
        (decide (AbstractRelayedVote.CertAtLeader st.extra.second.p.params
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes'))))
          tr.abs.second.p,
       AbstractRelayedVote.nextExtra pcall.second.c.certx st.stable st.time
        st.delay st.extra.second.c (decide (True → ValidCommitContext
          st.nodes (HotStuffRoundImplementation.commitContext q c evt4)))
        (decide (AbstractRelayedVote.ContextStepOk (cNodeAt st tr) tr4))
        (decide (PerturbCommitProtocolStable st nodes' tr4))
        csend csend' (decide (AllCommitDelivered nodes'))
        (decide (AbstractRelayedVote.Retiring st.time tr4))
        (decide (¬ AbstractRelayedVote.RetireOk (cNodeAt st tr) tr4))
        (decide (AbstractRelayedVote.LeaderHonest
          (AbstractProtocol3.state3 st2)))
        (decide (AbstractRelayedVote.CertAtLeader st.extra.second.c.params
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes'))))
          tr.abs.second.c⟩⟩ := by
  unfold nextExtra
  split
  next d' c' l' q' hb hq =>
    rw [hb] at h
    cases h
    cases hq
    rw [ite_eq_left hd]
    simp only [hd, and_self]
  next hn => exact (hn d c l q h rfl).elim

theorem preprepare_nextExtra_facts {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false)
    (hns : newsend = true → ex.send.isNone) :
    let ex' := _root_.AbstractPreprepare.nextExtra ex stable time
      delay newsend delivered' deadline interrupt retiring leaderRetiring
    (ex.send.isSome → ex'.send = ex.send) ∧
    (ex'.send.isSome → ex.send.isSome ∨ newsend = true) ∧
    (ex'.deadline.isSome → stable = true ∧ delivered' = false ∧
      (ex'.deadline = ex.deadline ∨
        (time ≤ ex'.deadline.get! + 1 ∧ ex'.deadline.get! ≤ time + delay))) ∧
    (ex'.send.isNone → ex.deadline.isNone → ex'.deadline.isNone) := by
  intro ex'
  have hex : ex' = _root_.AbstractPreprepare.nextExtra ex stable
      time delay newsend
    delivered' deadline interrupt retiring leaderRetiring := rfl
  clear_value ex'
  unfold _root_.AbstractPreprepare.nextExtra at hex
  dsimp only at hex
  simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hex
  have key : ∀ (b : Bool) (sv : Option (ViewValue × ViewProof)),
      (b = true → sv.isSome ∧ newsend = true) →
      ex' = (if (!stable || delivered') = true then
        { ex with send := (if b then sv else ex.send), deadline := none }
      else if b then
        { ex with
          send := (if b then sv else ex.send),
          deadline := (if stable then some (time + delay) else none) }
      else if (stable && ex.deadline.isSome && !retiring) =
            true then
        { ex with send := (if b then sv else ex.send) }
      else if (if b then sv else ex.send).isSome then
        { ex with
          send := (if b then sv else ex.send),
          deadline := (if deadline.isSome = true ∧ time ≤ deadline.get! + 1 ∧
              deadline.get! ≤ time + delay ∧
              (ex.deadline.isSome = true → deadline.get! ≤ ex.deadline.get!)
            then deadline
            else none) }
      else ex) →
      (ex.send.isSome → ex'.send = ex.send) ∧
      (ex'.send.isSome → ex.send.isSome ∨ newsend = true) ∧
      (ex'.deadline.isSome → stable = true ∧ delivered' = false ∧
        (ex'.deadline = ex.deadline ∨
          (time ≤ ex'.deadline.get! + 1 ∧ ex'.deadline.get! ≤ time + delay))) ∧
      (ex'.send.isNone → ex.deadline.isNone → ex'.deadline.isNone) := by
    intro b sv hb he
    subst he
    have hsd : ¬(!stable || delivered') = true → stable = true ∧
        delivered' = false := by cases stable <;> cases delivered' <;> simp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h3 h4 h5
      · exact ⟨fun _ => rfl, fun h => Or.inl h,
            fun h => by simp at h, fun _ _ => rfl⟩
      · exact ⟨fun _ => rfl, fun h => Or.inl h, fun _ =>
          ⟨(hsd h1).1, (hsd h1).2, Or.inl rfl⟩, fun _ hd => hd⟩
      · refine ⟨fun _ => rfl, fun h => Or.inl h, fun _ =>
          ⟨(hsd h1).1, (hsd h1).2, ?_⟩, fun h hd => ?_⟩
        · right; exact ⟨h5.2.1, h5.2.2.1⟩
        · simp only [Option.isNone_iff_eq_none] at h; simp [h] at h4
      · exact ⟨fun _ => rfl, fun h => Or.inl h,
            fun h => by simp at h, fun _ _ => rfl⟩
      · exact ⟨fun _ => rfl, fun h => Or.inl h, fun _ =>
          ⟨(hsd h1).1, (hsd h1).2, Or.inl rfl⟩, fun _ hd => hd⟩
    · obtain ⟨hsv, hn⟩ := hb rfl
      have hsn := hns hn
      simp only [↓reduceIte]
      split_ifs with h1 h2
      · refine ⟨fun h => ?_, fun _ => Or.inr hn,
            fun h => by simp at h, fun _ _ => rfl⟩
        simp [Option.isNone_iff_eq_none.1 hsn] at h
      · refine ⟨fun h => ?_, fun _ => Or.inr hn, fun _ =>
          ⟨h2, (hsd h1).2, Or.inr ?_⟩, fun h _ => ?_⟩
        · simp [Option.isNone_iff_eq_none.1 hsn] at h
        · simp only [Option.get!_some]; unfold Time; omega
        · simp only [Option.isNone_iff_eq_none] at h; simp [h] at hsv
      · refine ⟨fun h => ?_, fun _ => Or.inr hn,
            fun h => by simp at h, fun _ _ => rfl⟩
        simp [Option.isNone_iff_eq_none.1 hsn] at h
  cases hi : interrupt () with
  | send v p o =>
    simp only [hi, Bool.and_true] at hex
    exact key newsend (some (v, p)) (fun h => ⟨rfl, h⟩) hex
  | noop =>
    simp only [hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hex
    exact key false none (fun h => absurd h (by simp)) (by simpa using hex)

private theorem nextDeadline_some_bound {Private : Type} (pstable' : Bool)
    (time delay : Time) (deadline : Option Time)
    (send : Option ViewValue) (newsend delivered' : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (h : (AbstractRelayedVote.nextDeadline pstable' time delay deadline send
      newsend delivered' tr).isSome = true) :
    let d := (AbstractRelayedVote.nextDeadline pstable' time delay
      deadline send newsend delivered' tr).get!
    (deadline.isSome ∧ d = deadline.get!) ∨ (time ≤ d ∧
          (d ≤ time + (3 * delay + 3) ∨
          (deadline.isSome ∧ d ≤ deadline.get!))) := by
  intro d
  have hd : d = (AbstractRelayedVote.nextDeadline pstable' time delay
      deadline send newsend delivered' tr).get! := rfl
  clear_value d
  subst hd
  unfold Time at *
  have hacq :
      time ≤ (if AbstractRelayedVote.ValidAcquireDeadline time delay tr then
        tr.deadline.get! else time) ∧
      (if AbstractRelayedVote.ValidAcquireDeadline time delay tr then
        tr.deadline.get! else time) ≤ time + (3 * delay + 3) := by
    split_ifs with v
    · exact ⟨v.2.1, by rw [← Nat.add_assoc]; exact v.2.2⟩
    · exact ⟨le_refl _, Nat.le_add_right _ _⟩
  unfold AbstractRelayedVote.nextDeadline at h ⊢
  by_cases c1 : delivered' = true
  · simp [c1] at h
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c2 : (send.isSome && deadline.isSome && pstable') = true
  · have hdS : deadline.isSome = true := by
      simp only [Bool.and_eq_true] at c2; exact c2.1.2
    simp only [c2, ↓reduceIte, Option.get!_some]
    split_ifs with c
    · exact Or.inr ⟨c.2.1, Or.inr ⟨hdS, c.2.2⟩⟩
    · exact Or.inl ⟨hdS, rfl⟩
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c3 : (pstable' && newsend) = true
  · simp only [c3, ↓reduceIte, Option.get!_some]
    generalize (if AbstractRelayedVote.ValidAcquireDeadline time delay tr then
      tr.deadline.get! else time) = t0 at hacq ⊢
    exact Or.inr ⟨hacq.1, Or.inl hacq.2⟩
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c4 : tr.deadline.isSome = true
  · simp only [c4, ↓reduceIte] at h ⊢
    generalize (if AbstractRelayedVote.ValidAcquireDeadline time delay tr then
      tr.deadline.get! else time) = t0 at h hacq ⊢
    split_ifs with c5
    · exact Or.inl ⟨c5.1, rfl⟩
    · simp only [Option.get!_some]
      exact Or.inr ⟨hacq.1, Or.inl hacq.2⟩
  · simp [c4] at h

theorem vote_nextExtra_facts {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (hc : ex.ctxok = true) (hs : ctxstep = true) (hr : retiring = false) :
    let ex' := AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep perturb send send' delivered' retiring latchbreak
      leaderHonest certok tr
    ex'.ctxok = true ∧
    (delivered' = true → ex'.deadline = none) ∧
    (ex'.deadline.isSome → send'.isSome ∧
      ((ex.deadline.isSome ∧ ex'.deadline.get! = ex.deadline.get!) ∨
        (time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ time + (3 * delay + 3) ∨
          (ex.deadline.isSome ∧ ex'.deadline.get! ≤ ex.deadline.get!))))) := by
  intro ex'
  have hex : ex' = AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep
      perturb send send' delivered' retiring latchbreak leaderHonest certok tr := rfl
  clear_value ex'
  subst hs
  unfold AbstractRelayedVote.nextExtra at hex
  simp only [hc, hr, Bool.true_and, Bool.true_or, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hex
  subst hex
  refine ⟨rfl, fun hd => ?_, fun h => ?_⟩
  · dsimp only
    split_ifs <;>
        first | rfl | (unfold AbstractRelayedVote.nextDeadline; simp [hd])
  · dsimp only at h ⊢
    split_ifs at h ⊢ with h1
    all_goals first
      | (simp at h)
      | (refine ⟨by simpa [Option.isNone_iff_eq_none,
            ← Option.isSome_iff_ne_none] using h1, ?_⟩
         exact nextDeadline_some_bound _ _ _ _ _ _ _ _ h)

theorem sane_frame {P1 P2 P3 P4 : Type} (st st' : State P1 P2 P3 P4)
    (h : Sane st) (hn : st'.nodes = st.nodes) (he : st'.extra = st.extra)
    (hd : st'.delay = st.delay)
    (ht : st'.time = st.time ∨ (TickOk st ∧ st'.time = st.time + 1))
    (hs : st'.stable = st.stable ∨ st'.stable = true) : Sane st' := by
  obtain ⟨hni, hpb, hpcb, hcb, hpctx, hv1, hv2, hv3, hl1, hl2, hl3, hppl, hppd,
      hlr, hppdl, hsm, hpdl, hpdel, hppdel⟩ := h
  have hL : leader st' = leader st := by unfold leader; rw [hn, he]
  have hni' : NodesInvar st' := by
    intro id; have := hni id; unfold NodeInvar LeaderOkC
               at this ⊢; rw [hL, hn, he]; exact this
  unfold Sane LeaderOkA
  unfold LeaderOkA at hppl
  simp only [hL, hn, he, hd]
  refine ⟨hni', hpb, hpcb, hcb, hpctx, hv1, hv2, hv3, hl1, hl2, hl3, hppl,
    hppd, hlr, fun h => ?_, hsm, fun h => ?_, hpdel, hppdel⟩
  · obtain ⟨a, b, c, e⟩ := hppdl h
    refine ⟨?_, ?_, ?_, e⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.1 h; unfold Time at *; omega
    · rcases
          ht with ht
                   | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega
    · rcases hs with hs | hs <;> rw [hs]; exact c
  · obtain ⟨a, b, e⟩ := hpdl h
    refine ⟨?_, ?_, e⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.2.1 h; unfold Time at *; omega
    · rcases
          ht with ht
                   | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega

theorem invar_frame {P1 P2 P3 P4 Message Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st st' : State P1 P2 P3 P4)
    (h : Invar crypto codec st) (hn : st'.nodes = st.nodes)
    (he : st'.extra = st.extra) (hd : st'.delay = st.delay)
    (ht : st'.time = st.time ∨ (TickOk st ∧ st'.time = st.time + 1))
    (hs : st'.stable = st.stable ∨ st'.stable = true) :
    Invar crypto codec st' := sane_frame st st' h hn he hd ht hs

theorem interruptTransitionOk_leaderok {Private Nonce : Type} (leader : NodeID)
    (leaderok : Bool) (ex : _root_.AbstractPreprepare.ExtraState Private)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (h : _root_.AbstractPreprepare.InterruptTransitionOk leader leaderok ex
      tr) : leaderok = true ∧ ex.send.isNone := by
  unfold _root_.AbstractPreprepare.InterruptTransitionOk at h
  split at h
  · exact ⟨h.2.1, h.2.2.2.1⟩
  · exact h.elim

theorem nextExtra_local_pp {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlr : ¬ (_root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ∧ d = leader st)) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').first
    (st.extra.first.send.isSome → ex'.send = st.extra.first.send) ∧
    (ex'.send.isSome → st.extra.first.send.isSome ∨
      (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) ∧
    (ex'.deadline.isSome → st.stable = true ∧ ¬ AllPreprepareDelivered nodes' ∧
      (ex'.deadline = st.extra.first.deadline ∨
        (st.time ≤ ex'.deadline.get! + 1 ∧ ex'.deadline.get! ≤
            st.time + st.delay))) ∧
    (ex'.send.isNone → st.extra.first.deadline.isNone → ex'.deadline.isNone) ∧
    ex'.params = st.extra.first.params := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram2Sum.X2.first
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  have hns : decide (_root_.AbstractPreprepare.InterruptTransitionOk (leader st)
      (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
        st.extra.first
      (transition1 crypto codec tr ctx0 (some q))) = true →
        st.extra.first.send.isNone := by
    intro hi; exact
        (interruptTransitionOk_leaderok _ _ _ _ (of_decide_eq_true hi)).2
  obtain ⟨a, b, e, f⟩ :=
    preprepare_nextExtra_facts st.extra.first st.stable st.time st.delay _
    (decide (AllPreprepareDelivered nodes')) tr.abs.first.deadline _ _ _
      (decide_eq_false hlr) hns
  refine ⟨a, fun hs => ?_, fun hs => ?_, f, preprepare_nextExtra_params ..⟩
  · rcases b hs with b | b
    · exact Or.inl b
    · exact Or.inr (of_decide_eq_true
        (interruptTransitionOk_leaderok _ _ _ _ (of_decide_eq_true b)).1)
  · obtain ⟨e1, e2, e3⟩ := e hs
    exact ⟨e1, of_decide_eq_false e2, e3⟩

theorem nextExtra_local_pp_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').first
    (_root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ∧
      d = leader st → ex'.send = none ∧ ex'.deadline = none) ∧
    (d ≠ leader st ∨ ((∃ t, l = .timeout t) ∧ ¬ RetiringStep st tr) →
      ex'.send = st.extra.first.send) := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram2Sum.X2.first
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  constructor
  · intro hlr
    unfold _root_.AbstractPreprepare.nextExtra
    simp only [decide_eq_true hlr, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · intro hne
    have hni : ¬ _root_.AbstractPreprepare.InterruptTransitionOk (leader st)
        (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
          st.extra.first
        (transition1 crypto codec tr ctx0 (some q)) := by
      rw [transition1_local crypto codec tr ctx0 q d c l h]
      obtain ⟨l', hl', -⟩ :=
        sumLockstep1_local codec d (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
      unfold _root_.AbstractPreprepare.InterruptTransitionOk
      simp only [hl']
      rcases hne with hne | ⟨⟨t, rfl⟩, -⟩
      · exact fun hh => hne hh.2.2.1
      · rintro ⟨hh, -⟩
        unfold AbstractProtocol2Sum.lockstep1 at hl'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hl'
        rw [← hl'.2.2] at hh; exact hh
    have hnl : ¬ (_root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) ∧ d = leader st) := by
      rintro ⟨hh, rfl⟩
      rcases hne with hne | ⟨-, hnr⟩
      · exact hne rfl
      · exact hnr
            ((transition1_retiring crypto codec tr ctx0 q _ c l st h).1 hh)
    unfold _root_.AbstractPreprepare.nextExtra
    simp only [decide_eq_false hni, decide_eq_false hnl, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

theorem nextExtra_local_p {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hc : st.extra.second.pp.ctxok)
    (hs : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q)))
    (hr : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q))) :
    let ex' :=
      (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').second.pp
    ex'.ctxok = true ∧
    (AllPrepareDelivered nodes' → ex'.deadline = none) ∧
    (ex'.deadline.isSome → (computePrepareSend nodes').isSome ∧
      AbstractRelayedVote.Ready st.extra.second.pp.params
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes'))
        (computePrepareSend nodes') ∧
      ((st.extra.second.pp.deadline.isSome ∧ ex'.deadline.get! =
        st.extra.second.pp.deadline.get!) ∨ (st.time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ st.time + (3 * st.delay + 3) ∨
          (st.extra.second.pp.deadline.isSome ∧ ex'.deadline.get! ≤
              st.extra.second.pp.deadline.get!))))) ∧
    ex'.params = st.extra.second.pp.params := by
  intro ex'
  have hex : ex' = _ :=
    congrArg (fun x => JoinProgram3.X3.pp (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  obtain ⟨a, b, e⟩ :=
    vote_nextExtra_facts pcall.second.pp.certx st.stable st.time st.delay
    st.extra.second.pp _ _ _
    _ _ (decide (AllPrepareDelivered nodes')) _ _ _ _ tr.abs.second.pp hc
      (decide_eq_true hs) (decide_eq_false hr)
  refine ⟨a, fun hd => b (decide_eq_true hd), fun hs => ?_, rfl⟩
  obtain ⟨e1, e2⟩ := e hs
  split at e1
  · rename_i hh; exact ⟨hh.1, hh.2, e2⟩
  · simp at e1

theorem vote_nextNodeLocal_recv_cases {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (hc : ex.ctxok = true) (hs : AbstractRelayedVote.ContextStepOk node tr) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv = node.recv ∨ (node.recv = none ∧ send.isSome ∧ ∃ cert,
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, send.get!)) := by
  have hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true := by simp [hc, hs]
  rcases vote_nextNodeLocal_recv_char vv crypto codec send ex size time tr node
      hk hnr hok with
    h' | ⟨h0, d, ctx, cr, src, lmsg, ps, -, hacc, -, hr⟩ |
      ⟨h0, d, ctx, cr, src, lmsg, ps, -, hacc, hr⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h0, hacc.1, _, by rw [hr, hacc.2.2.2.2.2]⟩
  · exact Or.inr ⟨h0, hacc.1, _, hr⟩

theorem preprepare_nextNodeLocal_cases {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node)
    (hr : ¬ _root_.AbstractPreprepare.Retiring time tr)
    (hl : _root_.AbstractPreprepare.RetireOk node tr) :
    _root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node = node ∨
    (node.recv = none ∧ ∃ d ctx l msg sigs, tr.base = .local_ d ctx l ∧
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      _root_.AbstractPreprepare.AcceptMessage codec ctx.unseal_ priv ex
        leaderok node d (.message msg sigs) ∧
      (_root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
        leader time tr node).recv =
        some ((ctx.unseal_ (priv.decode msg).get! ()).get!.1,
            (priv.decode msg).get!)) := by
  unfold _root_.AbstractPreprepare.nextNodeLocal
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

theorem nextExtra_local_pc {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hc : st.extra.second.p.ctxok)
    (hs : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q)))
    (hr : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q))) :
    let ex' :=
      (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').second.p
    ex'.ctxok = true ∧
    (AllPrecommitDelivered nodes' → ex'.deadline = none) ∧
    (ex'.deadline.isSome → (computePrecommitSend nodes').isSome ∧
      AbstractRelayedVote.Ready st.extra.second.p.params
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes'))
        (computePrecommitSend nodes') ∧
      ((st.extra.second.p.deadline.isSome ∧ ex'.deadline.get! =
        st.extra.second.p.deadline.get!) ∨ (st.time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ st.time + (3 * st.delay + 3) ∨
          (st.extra.second.p.deadline.isSome ∧ ex'.deadline.get! ≤
              st.extra.second.p.deadline.get!))))) ∧
    ex'.params = st.extra.second.p.params := by
  intro ex'
  have hex : ex' = _ :=
    congrArg (fun x => JoinProgram3.X3.p (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  obtain ⟨a, b, e⟩ :=
    vote_nextExtra_facts pcall.second.p.certx st.stable st.time st.delay
    st.extra.second.p _ _ _
    _ _ (decide (AllPrecommitDelivered nodes')) _ _ _ _ tr.abs.second.p hc
      (decide_eq_true hs) (decide_eq_false hr)
  refine ⟨a, fun hd => b (decide_eq_true hd), fun hs => ?_, rfl⟩
  obtain ⟨e1, e2⟩ := e hs
  split at e1
  · rename_i hh; exact ⟨hh.1, hh.2, e2⟩
  · simp at e1

theorem nextExtra_local_c {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hc : st.extra.second.c.ctxok)
    (hs : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q)))
    (hr : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q))) :
    let ex' :=
      (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').second.c
    ex'.ctxok = true ∧
    (AllCommitDelivered nodes' → ex'.deadline = none) ∧
    (ex'.deadline.isSome → (computeCommitSend nodes').isSome ∧
      AbstractRelayedVote.Ready st.extra.second.c.params
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes'))
        (computeCommitSend nodes') ∧
      ((st.extra.second.c.deadline.isSome ∧ ex'.deadline.get! =
        st.extra.second.c.deadline.get!) ∨ (st.time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ st.time + (3 * st.delay + 3) ∨
          (st.extra.second.c.deadline.isSome ∧ ex'.deadline.get! ≤
              st.extra.second.c.deadline.get!))))) ∧
    ex'.params = st.extra.second.c.params := by
  intro ex'
  have hex : ex' = _ :=
    congrArg (fun x => JoinProgram3.X3.c (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  obtain ⟨a, b, e⟩ :=
    vote_nextExtra_facts pcall.second.c.certx st.stable st.time st.delay
    st.extra.second.c _ _ _
    _ _ (decide (AllCommitDelivered nodes')) _ _ _ _ tr.abs.second.c hc
      (decide_eq_true hs) (decide_eq_false hr)
  refine ⟨a, fun hd => b (decide_eq_true hd), fun hs => ?_, rfl⟩
  obtain ⟨e1, e2⟩ := e hs
  split at e1
  · rename_i hh; exact ⟨hh.1, hh.2, e2⟩
  · simp at e1

theorem vote_nextNodeLocal_recv_accept {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context) (cr : Time) (src : NodeID)
    (lmsg : EnumeratedNetwork.Message) (ps : List
        (EnumeratedNetwork.Message × Nonce))
    (hc : ex.ctxok = true)
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hacc : AbstractRelayedVote.AcceptCertificateHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps
            src)) (hcert :
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let vote := (vv.decode lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := vote.raw,
          voters := vv.newCertificate ex.priv d vote.src vote.raw sigs }
      vv.certx ex.priv cert = some vote.val) :
    let sigs := EnumeratedNetwork.signMessages crypto ps src
    let vote := (vv.decode lmsg sigs).get!
    let cert : ValueCertificate :=
      { view := ex.params.view, votedata := vote.raw,
        voters := vv.newCertificate ex.priv d vote.src vote.raw sigs }
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = some (cert, vote.val) := by
  intro sigs vote cert
  have hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true := by
    simp only [hc, Bool.true_and]
    have : AbstractRelayedVote.ContextStepOk node tr := by
      refine ⟨?_, retireOk_of_not_broken ex node tr hk⟩
      rw [hb]; simp
    simp [this]
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp
  have hm : AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]
    exact hacc.2.1
  have hr : AbstractRelayedVote.MessageVoteReceiveOk vv crypto codec send ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteReceiveOk; rw [hb]
    exact hacc
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hok, hw, hs, hm, ↓reduceIte]
  split
  next d' ctx' cr' src' lmsg' ps' msg sigs hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq,
        EnumeratedNetwork.LocalTransition.message.injEq] at hb'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    dsimp only
    rw [ite_eq_left ⟨hr, hcert⟩]
  next hn =>
    exfalso
    exact hn d ctx cr src lmsg ps lmsg
        (EnumeratedNetwork.signMessages crypto ps src) hb
        (by rw [hb]; rfl)

theorem vote_nextNodeLocal_recv_relayed {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context) (cr : Time) (src : NodeID)
    (lmsg : EnumeratedNetwork.Message) (ps : List
        (EnumeratedNetwork.Message × Nonce))
    (hc : ex.ctxok = true) (hs : AbstractRelayedVote.ContextStepOk node tr)
    (hex : AbstractRelayedVote.DecodeExclusive vv)
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hacc : AbstractRelayedVote.AcceptRelayedCertificateHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) :
    let sigs := EnumeratedNetwork.signMessages crypto ps src
    let dc := (vv.decodeCert lmsg sigs).get!
    let cert : ValueCertificate :=
      { view := ex.params.view, votedata := dc.1, voters := dc.2.1 }
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = some (cert, send.get!) := by
  intro sigs dc cert
  have hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true := by simp [hc, hs]
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp
  have hs' : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp
  have hnd : (vv.decode lmsg sigs).isSome = false := by
    cases hh : (vv.decode lmsg sigs).isSome
    · rfl
    · have := hex lmsg sigs hh
      have hdc := hacc.2.1.2.1
      rw [Option.isNone_iff_eq_none] at this
      rw [this] at hdc; cases hdc
  have hm : ¬ AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]
    intro hv; have := hv.2.2.2.1; rw [hnd] at this; cases this
  have hcm : AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageCertificateDormantOk; rw [hb]
    exact hacc.2.1
  have hr : AbstractRelayedVote.MessageCertificateReceiveOk vv crypto codec
      send ex size node tr := by
    unfold AbstractRelayedVote.MessageCertificateReceiveOk; rw [hb]
    exact hacc
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hok, hw, hs', hm, hcm, ↓reduceIte]
  split
  next d' ctx' cr' src' lmsg' ps' msg sigs' hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq,
        EnumeratedNetwork.LocalTransition.message.injEq] at hb'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    dsimp only
    rw [ite_eq_left hr]
  next hn =>
    exfalso
    exact hn d ctx cr src lmsg ps lmsg
        (EnumeratedNetwork.signMessages crypto ps src) hb
        (by rw [hb]; rfl)

theorem vote_nextNodeLocal_send_fresh {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (v : ViewValue) (h0 : node.send = none)
    (h : (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).send = some v) :
    ∃ d ctx pf, tr.base = .local_ d ctx .interrupt ∧
      ctx.interrupt () = .send v pf := by
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk] at h
  unfold AbstractRelayedVote.nextNodeActive at h
  simp only [hnr, ↓reduceIte] at h
  try dsimp only at h
  by_cases hw : AbstractRelayedVote.InterruptWakeOk node tr
  · simp only [hw, ↓reduceIte] at h
    split at h
    · split at h <;> simp_all
    · simp_all
  by_cases hs : AbstractRelayedVote.InterruptSendOk node tr
  · simp only [hw, hs, ↓reduceIte] at h
    split at h
    next d ctx l hb =>
      split at h
      next v' pf heq =>
        simp only [Option.some.injEq] at h
        subst h
        unfold AbstractRelayedVote.InterruptSendOk at hs
        rw [hb] at hs
        obtain ⟨hl, -, -⟩ := hs
        cases l with
        | interrupt => exact ⟨d, ctx, pf, hb, heq⟩
        | _ => exact hl.elim
      · simp_all
    · simp_all
  simp only [hw, hs, ↓reduceIte] at h
  split_ifs at h <;> (try split at h) <;> simp_all

theorem precommitInterruptHelper_send_full (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof)
    (h : HotStuffRoundImplementation.precommitInterruptHelper q c
        evt = .send v pf) : (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome ∧
    v = (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.1 ∧
    pf = (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.2.1 ∧
    ¬ c.stopped () := by
  unfold HotStuffRoundImplementation.precommitInterruptHelper
    HotStuffRoundImplementation.laterInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · rename_i heq
      split at heq
      · rename_i hst
        simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
        rw [heq]
        exact ⟨rfl, h.1.symm, h.2.symm, by simpa using hst⟩
      · simp at heq
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp at h

theorem commitInterruptHelper_send_full (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof) (h : HotStuffRoundImplementation.commitInterruptHelper q c
        evt = .send v pf) : (q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome ∧
    v = (q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.1 ∧
    pf = (q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.2.1 ∧
    ¬ c.stopped () := by
  unfold HotStuffRoundImplementation.commitInterruptHelper
    HotStuffRoundImplementation.laterInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · rename_i heq
      split at heq
      · rename_i hst
        simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
        rw [heq]
        exact ⟨rfl, h.1.symm, h.2.symm, by simpa using hst⟩
      · simp at heq
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp at h

theorem precommitInterruptHelper_message (q : Query)
    (c : HotStuffRoundAPI.Context)
    (msg : Runtime.Message) (sigs : List Signature) (s : ViewValue × ViewProof ×
      ValueCertificate) (h1 : q.second.c.nowEnterView c.unseal_ = none)
    (h2 : q.first.nowSendableMessage c.unseal_ () = none) (h3 : ¬ c.stopped ())
    (h4 : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = some s) :
    HotStuffRoundImplementation.precommitInterruptHelper q c
      (.message msg sigs) = .send s.1 s.2.1 := by
  unfold HotStuffRoundImplementation.precommitInterruptHelper
    HotStuffRoundImplementation.laterInterruptHelper
  simp [HotStuffRoundImplementation.isWakeInterrupt, h3, h4]

theorem commitInterruptHelper_message (q : Query) (c : HotStuffRoundAPI.Context)
    (msg : Runtime.Message) (sigs : List Signature) (s : ViewValue × ViewProof ×
      ValueCertificate) (h1 : q.second.pp.nowEnterView c.unseal_ = none)
    (h2 : q.first.nowSendableMessage c.unseal_ () = none) (h3 : ¬ c.stopped ())
    (h4 : q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = some s) :
    HotStuffRoundImplementation.commitInterruptHelper q c
      (.message msg sigs) = .send s.1 s.2.1 := by
  unfold HotStuffRoundImplementation.commitInterruptHelper
    HotStuffRoundImplementation.laterInterruptHelper
  simp [HotStuffRoundImplementation.isWakeInterrupt, h3, h4]

theorem vote_nextNodeLocal_send_interrupt {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context) (v : ViewValue) (pf : ViewProof)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hi : ctx.interrupt () = .send v pf) (h0 : node.send = none) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).send = some v := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp [hi]
  have hs : AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp [hi, h0]
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, ↓reduceIte]
  split
  next d' ctx' l' hb' =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    simp [hi]
  · rename_i hn; rw [hb] at hn; simp at hn

theorem decode1_preprepare {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecPP codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.first m) := by
  revert h
  show (SumCodec2.decode1 codec.dec msg).isSome → _
  unfold SumCodec2.decode1
  rcases codec.dec msg with _ | (m | m) <;> simp

theorem decode2_prepare {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecP codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.second (.preprepare m)) := by
  revert h
  show (AbstractProtocol3.decode1 (SumCodec2.decode2 codec.dec) msg).isSome → _
  unfold AbstractProtocol3.decode1 SumCodec2.decode2
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem decode3_precommit {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecPC codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.second (.prepare m)) := by
  revert h
  show (AbstractProtocol3.decode2 (SumCodec2.decode2 codec.dec) msg).isSome → _
  unfold AbstractProtocol3.decode2 SumCodec2.decode2
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem decode4_commit {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (msg : Runtime.Message)
    (h : ((codecC codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.second (.commit m)) := by
  revert h
  show (AbstractProtocol3.decode3 (SumCodec2.decode2 codec.dec) msg).isSome → _
  unfold AbstractProtocol3.decode3 SumCodec2.decode2
  rcases codec.dec msg with _ | (m | (m | m | m)) <;> simp

theorem lockstep_prepare {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M2)
    (h : codec.dec msg = some (.second (.preprepare m))) :
    let tr : EnumeratedNetwork.Transition _ Nonce :=
      .local_ d ctx (.message cr src msg ps)
    let codec2 := AbstractProtocol2Sum.codec2 codec
    AbstractProtocol2Sum.lockstep1 codec tr = .local_ d ctx.first .interrupt ∧
    AbstractProtocol3.lockstep1 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.pp (.message cr src msg ps) ∧
    AbstractProtocol3.lockstep2 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.p .interrupt ∧
    AbstractProtocol3.lockstep3 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.c .interrupt := by
  simp [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
    SumCodec2.decode2, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3, h]

theorem lockstep_precommit {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M3)
    (h : codec.dec msg = some (.second (.prepare m))) :
    let tr : EnumeratedNetwork.Transition _ Nonce :=
      .local_ d ctx (.message cr src msg ps)
    let codec2 := AbstractProtocol2Sum.codec2 codec
    AbstractProtocol2Sum.lockstep1 codec tr = .local_ d ctx.first .interrupt ∧
    AbstractProtocol3.lockstep1 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.pp .interrupt ∧
    AbstractProtocol3.lockstep2 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.p (.message cr src msg ps) ∧
    AbstractProtocol3.lockstep3 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.c .interrupt := by
  simp [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
    SumCodec2.decode2, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3, h]

theorem lockstep_commit {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M4)
    (h : codec.dec msg = some (.second (.commit m))) :
    let tr : EnumeratedNetwork.Transition _ Nonce :=
      .local_ d ctx (.message cr src msg ps)
    let codec2 := AbstractProtocol2Sum.codec2 codec
    AbstractProtocol2Sum.lockstep1 codec tr = .local_ d ctx.first .interrupt ∧
    AbstractProtocol3.lockstep1 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.pp .interrupt ∧
    AbstractProtocol3.lockstep2 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.p .interrupt ∧
    AbstractProtocol3.lockstep3 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.c (.message cr src msg ps) := by
  simp [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
    SumCodec2.decode2, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3, h]

theorem lockstep_preprepare {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M1)
    (h : codec.dec msg = some (.first m)) :
    let tr : EnumeratedNetwork.Transition _ Nonce :=
      .local_ d ctx (.message cr src msg ps)
    let codec2 := AbstractProtocol2Sum.codec2 codec
    AbstractProtocol2Sum.lockstep1 codec tr =
      .local_ d ctx.first (.message cr src msg ps) ∧
    AbstractProtocol3.lockstep1 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.pp .interrupt ∧
    AbstractProtocol3.lockstep2 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.p .interrupt ∧
    AbstractProtocol3.lockstep3 codec2 (AbstractProtocol2Sum.lockstep2 codec tr)
      = .local_ d ctx.second.c .interrupt := by
  simp [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
    AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
    SumCodec2.decode2, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3, h]

theorem queryOk_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (d : Nat)
    (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce) (h :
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
    (hb : tr.base = .local_ d c l)
      (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    ∃ q, qy = some q ∧
      _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first ∧
      AbstractRelayedVote.QueryValidHelper (pcall0.second.pp (codecP codec))
        (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp ∧
      AbstractRelayedVote.QueryValidHelper (pcall0.second.p (codecPC codec))
        (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p ∧
      AbstractRelayedVote.QueryValidHelper (pcall0.second.c (codecC codec))
        (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c := by
  obtain ⟨q, hq, hok⟩ :=
      (queryValidity_local crypto codec _ st tr.base qy d c l hb h).1 hd
  exact ⟨q, hq, hok⟩

theorem nodes2_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))[d]!.get! =
      nodes[d]!.get!.second.pp := by
  rw [getElem!_nodes1, getElem!_sumNodes2]; cases nodes[d]! <;> rfl

theorem nodes3_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))[d]!.get! =
      nodes[d]!.get!.second.p := by
  rw [getElem!_nodes2, getElem!_sumNodes2]; cases nodes[d]! <;> rfl

theorem nodes4_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))[d]!.get! =
      nodes[d]!.get!.second.c := by
  rw [getElem!_nodes3, getElem!_sumNodes2]; cases nodes[d]! <;> rfl

theorem nodes1_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol2Sum.nodes1 nodes)[d]!.get! = nodes[d]!.get!.first := by
  rw [getElem!_sumNodes1]; cases nodes[d]! <;> rfl

theorem qv2_send {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (d : Nat) (evt : Event) (q : Query)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d evt
        q.second.pp) (hpc : st.extra.second.pp.ctxok)
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true) :
    AbstractRelayedVote.NowSendableMessageOk (pcall0.second.pp (codecP codec))
      (codecP codec)
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).extra.params
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).extra.priv d
      evt q.second.pp.nowSendableMessage :=
        AbstractRelayedVote.queryValid_sendable_old hq2
    ⟨hpc, fun ⟨_, _, h⟩ => hpr (by
    have := nodes2_get st.nodes d
    simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2] at h
    rw [this] at h; exact h)⟩

theorem qv3_send {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (d : Nat) (evt : Event) (q : Query)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d evt
        q.second.p) (hpc : st.extra.second.p.ctxok)
    (hpr : ¬ st.nodes[d]!.get!.second.p.retired = true) :
    AbstractRelayedVote.NowSendableMessageOk (pcall0.second.p (codecPC codec))
      (codecPC codec)
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).extra.params
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).extra.priv d
      evt q.second.p.nowSendableMessage :=
        AbstractRelayedVote.queryValid_sendable_old hq3
    ⟨hpc, fun ⟨_, _, h⟩ => hpr (by
    have := nodes3_get st.nodes d
    simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2] at h
    rw [this] at h; exact h)⟩

theorem precommit_sendFresh_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.pp.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (v : ViewValue) (h0 : st.nodes[d]!.get!.second.p.send = none)
    (h : (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
      crypto (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).send = some v) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg sigs ∧
      (AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs) ∧
      v = (computePrepareSend st.nodes).get! ∧ ¬ c.stopped () := by
  obtain ⟨d', ctx3, pf, hb3, hint⟩ :=
      vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hk hnr v h0 h
  rw [transition3_local crypto codec tr ctx0 q d c l hb] at hb3
  obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d
    (HotStuffRoundImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  obtain ⟨l2, hl2, -⟩ :=
    lockstep2_local (AbstractProtocol2Sum.codec2 codec) d _ l1
  rw [hl1, hl2] at hb3
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hb3
  obtain ⟨-, rfl, -⟩ := hb3
  obtain ⟨hs, hv, -, hto⟩ := precommitInterruptHelper_send_full q c _ v pf hint
  have hp := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv2_send pcall0 codec st d _ q hq2 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))
  have hacc := (hp.1.mp hs).2.2
  have hval := (hp.2 hs).1
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hacc ⊢
  cases evt with
  | message msg sigs =>
    refine ⟨msg, sigs, rfl, ?_, ?_, hto⟩
    · have := hacc
      simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
        nodes2_get, computeSend_nodes2] at this
      rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
        at this
      exact this
    · rw [hv, hval]
      simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
        computeSend_nodes2]
  | _ => exact hacc.elim

theorem commit_sendFresh_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.p.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.c
      st.nodes[d]!.get!.second.c (transition4 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.second.p.retired = true)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (v : ViewValue) (h0 : st.nodes[d]!.get!.second.c.send = none)
    (h : (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.c
      crypto (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
        st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.c).send = some v) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg sigs ∧
      (AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs) ∧
      v = (computePrecommitSend st.nodes).get! ∧ ¬ c.stopped () := by
  obtain ⟨d', ctx3, pf, hb3, hint⟩ :=
      vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hk hnr v h0 h
  rw [transition4_local crypto codec tr ctx0 q d c l hb] at hb3
  obtain ⟨l1, hl1, -⟩ := sumLockstep2_local codec d
    (HotStuffRoundImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  obtain ⟨l2, hl2, -⟩ :=
    lockstep3_local (AbstractProtocol2Sum.codec2 codec) d _ l1
  rw [hl1, hl2] at hb3
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hb3
  obtain ⟨-, rfl, -⟩ := hb3
  obtain ⟨hs, hv, -, hto⟩ := commitInterruptHelper_send_full q c _ v pf hint
  have hp := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv3_send pcall0 codec st d _ q hq3 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))
  have hacc := (hp.1.mp hs).2.2
  have hval := (hp.2 hs).1
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hacc ⊢
  cases evt with
  | message msg sigs =>
    refine ⟨msg, sigs, rfl, ?_, ?_, hto⟩
    · have := hacc
      simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
        nodes3_get, computeSend_nodes3] at this
      rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
        at this
      exact this
    · rw [hv, hval]
      simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
        computeSend_nodes3]
  | _ => exact hacc.elim

theorem prepare_receive_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.pp.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.pp
      st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs) :
    ∃ cert,
      (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.pp
        crypto (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp).recv =
        some (cert, (computePrepareSend st.nodes).get!) := by
  cases l with
  | message cr src lmsg ps =>
    have he' := he
    rw [hb] at he'
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rcases hacc with hacc | hacc
    · obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hacc.2.1.2.1
      have htr := transition2_local crypto codec tr ctx0 q d c _ hb
      rw [(lockstep_prepare codec d _ cr src lmsg ps m hm).2.1] at htr
      have hnc :=
        hq2.2.2.2.2.2.2.2.2.2.1 d lmsg
            (EnumeratedNetwork.signMessages crypto ps src)
        hacc.2.1.2.2.2.1 hacc.2.2.2.2.1
      have := vote_nextNodeLocal_recv_accept
        (applyCodec pcall0 codec).second.pp crypto
        (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
          st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q))
          st.nodes[d]!.get!.second.pp hk
          hnr d _ cr src lmsg ps hpc
        (by rw [htr]) hacc hnc
      dsimp only at this
      rw [this, ← hacc.2.2.2.2.2]
      exact ⟨_, rfl⟩
    · obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hacc.2.1.1
      have htr := transition2_local crypto codec tr ctx0 q d c _ hb
      rw [(lockstep_prepare codec d _ cr src lmsg ps m hm).2.1] at htr
      have hcs := (⟨by rw [htr]; simp, retireOk_of_not_broken _ _ _ hk⟩ :
        AbstractRelayedVote.ContextStepOk _ _)
      have := vote_nextNodeLocal_recv_relayed
        (applyCodec pcall0 codec).second.pp crypto
        (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
          st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q))
          st.nodes[d]!.get!.second.pp hk
          hnr d _ cr src lmsg ps hpc hcs hq2.2.2.2.2.2.2.2.2.2.2.2.1
        (by rw [htr]) hacc
      exact ⟨_, this⟩
  | _ =>
    rw [hb] at he
    simp [EnumeratedNetwork.transitionEvent] at he

theorem precommit_receive_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.p.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs) :
    ∃ cert,
      (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
        crypto (codecPC codec) (computePrecommitSend st.nodes)
        st.extra.second.p st.nodes.length st.time
        (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).recv =
        some (cert, (computePrecommitSend st.nodes).get!) := by
  cases l with
  | message cr src lmsg ps =>
    have he' := he
    rw [hb] at he'
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rcases hacc with hacc | hacc
    · obtain ⟨m, hm⟩ := decode3_precommit codec lmsg hacc.2.1.2.1
      have htr := transition3_local crypto codec tr ctx0 q d c _ hb
      rw [(lockstep_precommit codec d _ cr src lmsg ps m hm).2.2.1] at htr
      have hnc :=
        hq3.2.2.2.2.2.2.2.2.2.1 d lmsg
            (EnumeratedNetwork.signMessages crypto ps src)
        hacc.2.1.2.2.2.1 hacc.2.2.2.2.1
      have := vote_nextNodeLocal_recv_accept
        (applyCodec pcall0 codec).second.p crypto
        (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
          st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q))
          st.nodes[d]!.get!.second.p hk
          hnr d _ cr src lmsg ps hpc
        (by rw [htr]) hacc hnc
      dsimp only at this
      rw [this, ← hacc.2.2.2.2.2]
      exact ⟨_, rfl⟩
    · obtain ⟨m, hm⟩ := decode3_precommit codec lmsg hacc.2.1.1
      have htr := transition3_local crypto codec tr ctx0 q d c _ hb
      rw [(lockstep_precommit codec d _ cr src lmsg ps m hm).2.2.1] at htr
      have hcs := (⟨by rw [htr]; simp, retireOk_of_not_broken _ _ _ hk⟩ :
        AbstractRelayedVote.ContextStepOk _ _)
      have := vote_nextNodeLocal_recv_relayed
        (applyCodec pcall0 codec).second.p crypto
        (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
          st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q))
          st.nodes[d]!.get!.second.p hk
          hnr d _ cr src lmsg ps hpc hcs hq3.2.2.2.2.2.2.2.2.2.2.2.1
        (by rw [htr]) hacc
      exact ⟨_, this⟩
  | _ =>
    rw [hb] at he
    simp [EnumeratedNetwork.transitionEvent] at he

theorem precommit_send_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.pp.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs)
    (hto : ¬ c.stopped ()) (h0 : st.nodes[d]!.get!.second.p.send = none) :
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
      crypto (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).send =
        some (computePrepareSend st.nodes).get! := by
  cases l with
  | message cr src lmsg ps =>
    have he' := he
    rw [hb] at he'
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hdec : (codec.dec lmsg).isSome := by
      rcases hacc with hacc | hacc
      · have := hacc.2.1.2.1
        revert this
        show ((codecP codec).dec lmsg).isSome → _
        intro h'; obtain ⟨m, hm⟩ := decode2_prepare codec lmsg h'; rw [hm]; rfl
      · have := hacc.2.1.1
        revert this
        show ((codecP codec).dec lmsg).isSome → _
        intro h'; obtain ⟨m, hm⟩ := decode2_prepare codec lmsg h'; rw [hm]; rfl
    obtain ⟨m, hm⟩ : ∃ m, codec.dec lmsg = some (.second (.preprepare m)) := by
      rcases hacc with hacc | hacc
      · exact decode2_prepare codec lmsg hacc.2.1.2.1
      · exact decode2_prepare codec lmsg hacc.2.1.1
    have htr := transition3_local crypto codec tr ctx0 q d c _ hb
    rw [(lockstep_prepare codec d _ cr src lmsg ps m hm).2.2.1] at htr
    have hp := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
        (qv2_send pcall0 codec st d _ q hq2 hpc hpr
        (HotStuffRoundAPI.checkViewProof c.unseal_)))
    have hvalid : d < (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes.length ∧
        (AbstractProtocol3.state1
        (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome := by
      refine ⟨by simpa [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
                ← AbstractProtocol3.nodes1_spec,
                  ← AbstractProtocol2Sum.nodes2_spec]
               using hd.1, ?_⟩
      simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
        getElem!_nodes1, getElem!_sumNodes2]
      cases hx : st.nodes[d]! with
      | none => rw [hx] at hd; exact absurd hd.2 (by simp)
      | some _ => rfl
    have hs : (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome := by
      apply hp.1.mpr
      refine ⟨hvalid.1, hvalid.2, ?_⟩
      rw [he]
      simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
          nodes2_get, computeSend_nodes2]
      rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
      exact hacc
    have hval := (hp.2 hs).1
    simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
        computeSend_nodes2] at hval
    obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
    have hint : HotStuffRoundImplementation.precommitInterruptHelper q c
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
          .send s.1 s.2.1 := by
      unfold HotStuffRoundImplementation.precommitInterruptHelper
        HotStuffRoundImplementation.laterInterruptHelper
      simp [HotStuffRoundImplementation.isWakeInterrupt, hto, hsx]
    have hint' : HotStuffRoundImplementation.precommitInterruptHelper q c
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q
              c).second.p.interrupt ()
          := by
      rw [he]; rfl
    have := vote_nextNodeLocal_send_interrupt
      (applyCodec pcall0 codec).second.p crypto
      (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length
      st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p hk
        hnr d _ s.1 s.2.1
      (by rw [htr]) (hint' ▸ hint) h0
    rw [this, ← hval, hsx]
    rfl
  | _ =>
    rw [hb] at he
    simp [EnumeratedNetwork.transitionEvent] at he

theorem commit_send_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.p.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.c
      st.nodes[d]!.get!.second.c (transition4 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.second.p.retired = true)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs)
    (hto : ¬ c.stopped ()) (h0 : st.nodes[d]!.get!.second.c.send = none) :
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.c
      crypto (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
        st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.c).send =
        some (computePrecommitSend st.nodes).get! := by
  cases l with
  | message cr src lmsg ps =>
    have he' := he
    rw [hb] at he'
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hdec : (codec.dec lmsg).isSome := by
      rcases hacc with hacc | hacc
      · have := hacc.2.1.2.1
        revert this
        show ((codecPC codec).dec lmsg).isSome → _
        intro h'; obtain ⟨m, hm⟩ :=
                   decode3_precommit codec lmsg h'; rw [hm]; rfl
      · have := hacc.2.1.1
        revert this
        show ((codecPC codec).dec lmsg).isSome → _
        intro h'; obtain ⟨m, hm⟩ :=
                   decode3_precommit codec lmsg h'; rw [hm]; rfl
    obtain ⟨m, hm⟩ : ∃ m, codec.dec lmsg = some (.second (.prepare m)) := by
      rcases hacc with hacc | hacc
      · exact decode3_precommit codec lmsg hacc.2.1.2.1
      · exact decode3_precommit codec lmsg hacc.2.1.1
    have htr := transition4_local crypto codec tr ctx0 q d c _ hb
    rw [(lockstep_precommit codec d _ cr src lmsg ps m hm).2.2.2] at htr
    have hp := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
        (qv3_send pcall0 codec st d _ q hq3 hpc hpr
        (HotStuffRoundAPI.checkViewProof c.unseal_)))
    have hvalid : d < (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes.length ∧
        (AbstractProtocol3.state2
        (AbstractProtocol2Sum.state2 st)).nodes[d]!.isSome := by
      refine ⟨by simpa [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
                ← AbstractProtocol3.nodes2_spec,
                  ← AbstractProtocol2Sum.nodes2_spec]
               using hd.1, ?_⟩
      simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
        getElem!_nodes2, getElem!_sumNodes2]
      cases hx : st.nodes[d]! with
      | none => rw [hx] at hd; exact absurd hd.2 (by simp)
      | some _ => rfl
    have hs : (q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome := by
      apply hp.1.mpr
      refine ⟨hvalid.1, hvalid.2, ?_⟩
      rw [he]
      simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
          nodes3_get, computeSend_nodes3]
      rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
      exact hacc
    have hval := (hp.2 hs).1
    simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
        computeSend_nodes3] at hval
    obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
    have hint : HotStuffRoundImplementation.commitInterruptHelper q c
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
          .send s.1 s.2.1 := by
      unfold HotStuffRoundImplementation.commitInterruptHelper
        HotStuffRoundImplementation.laterInterruptHelper
      simp [HotStuffRoundImplementation.isWakeInterrupt, hto, hsx]
    have hint' : HotStuffRoundImplementation.commitInterruptHelper q c
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q
              c).second.c.interrupt ()
          := by
      rw [he]; rfl
    have := vote_nextNodeLocal_send_interrupt
      (applyCodec pcall0 codec).second.c crypto
      (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
        st.nodes.length
      st.time (transition4 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.c hk
        hnr d _ s.1 s.2.1
      (by rw [htr]) (hint' ▸ hint) h0
    rw [this, ← hval, hsx]
    rfl
  | _ =>
    rw [hb] at he
    simp [EnumeratedNetwork.transitionEvent] at he

theorem vote_nextNodeLocal_recv_fresh {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (hc : ex.ctxok = true) (hs : AbstractRelayedVote.ContextStepOk node tr)
    (h0 : node.recv = none)
    (h : (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv.isSome) :
    ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx (.message cr src lmsg ps) ∧
      (AbstractRelayedVote.AcceptCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) := by
  have hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true := by simp [hc, hs]
  rcases vote_nextNodeLocal_recv_char vv crypto codec send ex size time tr node
      hk hnr hok with
    h' | ⟨-, d, ctx, cr, src, lmsg, ps, hb, hacc, -⟩ |
      ⟨-, d, ctx, cr, src, lmsg, ps, hb, hacc, -⟩
  · rw [h', h0] at h; cases h
  · exact ⟨d, ctx, cr, src, lmsg, ps, hb, Or.inl hacc⟩
  · exact ⟨d, ctx, cr, src, lmsg, ps, hb, Or.inr hacc⟩

theorem lockstep2_message_inv {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C2)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
        .local_ d' ctx' (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.second.pp ∧ l = .message cr src m ps := by
  obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l2, h2, hl2⟩ :=
    lockstep1_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  rw [h1, h2] at h
  simp only [EnumeratedNetwork.Transition.local_.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  rcases hl2 with h2' | h2'
  · rcases hl1 with h1' | h1'
    · exact h1'.symm.trans h2'.symm
    · rw [h1'] at h2'; cases h2'
  · cases h2'

theorem lockstep3_message_inv {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C3)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
        .local_ d' ctx' (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.second.p ∧ l = .message cr src m ps := by
  obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d ctx l
  obtain ⟨l2, h2, hl2⟩ :=
    lockstep2_local (AbstractProtocol2Sum.codec2 codec) d ctx.second l1
  rw [h1, h2] at h
  simp only [EnumeratedNetwork.Transition.local_.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  rcases hl2 with h2' | h2'
  · rcases hl1 with h1' | h1'
    · exact h1'.symm.trans h2'.symm
    · rw [h1'] at h2'; cases h2'
  · cases h2'

theorem prepare_receive_fresh_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.pp.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.pp
      st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hs : AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.pp
      (transition2 crypto codec tr ctx0 (some q)))
    (h0 : st.nodes[d]!.get!.second.pp.recv = none)
    (h : (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.pp
      crypto (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp).recv.isSome) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg sigs ∧
      (AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs) := by
  obtain ⟨d', ctx', cr, src, lmsg, ps, hb2, hacc⟩ :=
    vote_nextNodeLocal_recv_fresh _ _ _ _ _ _ _ _ _ hk hnr hpc hs h0 h
  rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
  obtain ⟨rfl, rfl, rfl⟩ :=
      lockstep2_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
  refine ⟨lmsg, EnumeratedNetwork.signMessages crypto ps src,
      by rw [hb]; rfl, hacc⟩

theorem precommit_receive_fresh_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.p.ctxok)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hs : AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.p
      (transition3 crypto codec tr ctx0 (some q)))
    (h0 : st.nodes[d]!.get!.second.p.recv = none)
    (h : (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
      crypto (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).recv.isSome) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg sigs ∧
      (AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length st.nodes[d]!.get!.second.p d msg sigs) := by
  obtain ⟨d', ctx', cr, src, lmsg, ps, hb2, hacc⟩ :=
    vote_nextNodeLocal_recv_fresh _ _ _ _ _ _ _ _ _ hk hnr hpc hs h0 h
  rw [transition3_local crypto codec tr ctx0 q d c l hb] at hb2
  obtain ⟨rfl, rfl, rfl⟩ :=
      lockstep3_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
  refine ⟨lmsg, EnumeratedNetwork.signMessages crypto ps src,
      by rw [hb]; rfl, hacc⟩

theorem vote_nextExtra_deadline_some {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (hr : retiring = false) (hc : ex.ctxok = true)
    (hc' : (AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep
      perturb send send' delivered' retiring latchbreak leaderHonest certok
        tr).ctxok = true)
    (hps : (AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep
      perturb send send' delivered' retiring latchbreak leaderHonest certok
        tr).pstable = true) (hs' : send'.isSome) (hd : delivered' = false)
    (hor : (send.isSome ∧ ex.deadline.isSome) ∨
      (send.isNone ∧ leaderHonest = true)) :
    (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
      ctxstep perturb send send' delivered' retiring latchbreak leaderHonest certok
        tr).deadline.isSome := by
  have heq : (AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep
      perturb send send' delivered' retiring latchbreak
        leaderHonest certok tr).deadline =
      if !(AbstractRelayedVote.nextExtra certx stable time delay ex
        validContext ctxstep
        perturb send send' delivered' retiring latchbreak leaderHonest certok
          tr).ctxok then none
      else if retiring then none
      else if !ex.ctxok then tr.deadline
      else if send'.isNone then none
      else AbstractRelayedVote.nextDeadline
        (AbstractRelayedVote.nextExtra certx stable time delay ex
            validContext ctxstep
          perturb send send' delivered' retiring latchbreak leaderHonest certok
            tr).pstable time delay ex.deadline send
        (send.isNone && send'.isSome && leaderHonest) delivered' tr := rfl
  rw [heq, hc', hps, hc, hr]
  have hn : send'.isNone = false := by cases send' <;> simp_all
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn]
  unfold AbstractRelayedVote.nextDeadline
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rcases hor with ⟨h1, h2⟩ | ⟨h1, hlh⟩
  · simp [h1, h2]
  · have : send.isSome = false := by cases send <;> simp_all
    simp [this, h1, hs', hlh]

section VV
variable {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)

theorem vote_nextNodeLocal_vproof_keep
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr) (h : node.vproof.isSome) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof = node.vproof := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk
    split
    · rintro ⟨-, h2, -⟩; cases hv : node.vproof <;> simp_all
    · exact id
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, ↓reduceIte]
  split_ifs <;> (repeat' split) <;> simp_all

theorem vote_nextNodeLocal_vproof_interrupt
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hns : ∀ v pf, ctx.interrupt () ≠ .send v pf) (h0 : node.vproof = none) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      match ctx.interrupt () with
      | .wake pf v o => some (pf, v, o)
      | _ => none := by
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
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

theorem vote_nextNodeLocal_vproof_send
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context) (v : ViewValue) (pf : ViewProof)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hi : ctx.interrupt () = .send v pf)
    (hs0 : node.send = none) (h0 : node.vproof = none)
    (hu : (ctx.unseal_ pf ()).isSome) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      some (pf, (ctx.unseal_ pf ()).get!.1, (ctx.unseal_ pf ()).get!.2) := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp [hi]
  have hs : AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp [hi, hs0]
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, ↓reduceIte]
  split
  next d' ctx' l' hb' =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    simp [hi, h0, hu]
  · rename_i hn; rw [hb] at hn; simp at hn

theorem vote_nextNodeLocal_vproof_timeout
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (t : Time) (hb : tr.base = .local_ d ctx (.timeout t)) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof = node.vproof := by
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
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, hmc, ↓reduceIte]

theorem vote_nextNodeLocal_vproof_msg_reject
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hn : ¬ AbstractRelayedVote.AcceptVoteHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (hnc : ¬ AbstractRelayedVote.AcceptCertificateMessageHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof = node.vproof := by
  have hw : ¬ AbstractRelayedVote.InterruptWakeOk node tr := by
    unfold AbstractRelayedVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractRelayedVote.InterruptSendOk node tr := by
    unfold AbstractRelayedVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractRelayedVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractRelayedVote.MessageVoteDormantOk; rw [hb]; exact hn
  have hmc : ¬ AbstractRelayedVote.MessageCertificateDormantOk vv crypto codec
      ex size node tr := by
    unfold AbstractRelayedVote.MessageCertificateDormantOk; rw [hb]; exact hnc
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, hmc, ↓reduceIte]

theorem vote_nextNodeLocal_vproof_msg_accept
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (ha : AbstractRelayedVote.AcceptVoteHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg
      (EnumeratedNetwork.signMessages crypto ps src)) (h0 : node.vproof = none)
    (hu : (ctx.unseal_
      (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps
          src)).get!.proof.get!
      ()).isSome) :
    let pf :=
      (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps
          src)).get!.proof.get!
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      some (pf, (ctx.unseal_ pf ()).get!.1, (ctx.unseal_ pf ()).get!.2) := by
  exfalso
  unfold AbstractRelayedVote.AcceptVoteHelper at ha
  simp [h0] at ha

theorem vote_nextNodeLocal_vproof_msg_cert
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hn : ¬ AbstractRelayedVote.AcceptVoteHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (ha : AbstractRelayedVote.AcceptCertificateMessageHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (h0 : node.vproof = none) :
    let pf :=
      (vv.decodeCert lmsg (EnumeratedNetwork.signMessages crypto ps
          src)).get!.2.2.get!
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      some (pf, (ctx.unseal_ pf ()).get!.1, (ctx.unseal_ pf ()).get!.2) := by
  intro pf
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
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk]
  unfold AbstractRelayedVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, hmc, ↓reduceIte]
  split
  next d' ctx' cr' src' lmsg' ps' msg sigs hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq,
        EnumeratedNetwork.LocalTransition.message.injEq] at hb'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [h0, pf]
  next hn' =>
    exact (hn' d ctx cr src lmsg ps lmsg
        (EnumeratedNetwork.signMessages crypto ps src) hb
      (by rw [hb]; rfl)).elim

theorem vote_nextNodeLocal_vproof_msg_entry
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (d : Nat) (ctx : RelayedVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hex : AbstractRelayedVote.DecodeExclusive vv)
    (ha : AbstractRelayedVote.AcceptVoteHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∨
      AbstractRelayedVote.AcceptCertificateMessageHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (h0 : node.vproof = none) :
    let pf := AbstractRelayedVote.messageProof vv lmsg
        (EnumeratedNetwork.signMessages crypto ps src)
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      some (pf, (ctx.unseal_ pf ()).get!.1, (ctx.unseal_ pf ()).get!.2) := by
  intro pf
  by_cases hv : AbstractRelayedVote.AcceptVoteHelper codec
      (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)
  ·
    exfalso; unfold AbstractRelayedVote.AcceptVoteHelper at hv; simp [h0] at hv
  · have hc : AbstractRelayedVote.AcceptCertificateMessageHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
      rcases ha with ha | ha
      · exact absurd ha hv
      · exact ha
    have hnd : (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps
        src)).isSome =
        false := by
      cases hh : (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps
          src)).isSome
      · rfl
      · have := hex _ _ hh
        have hdc := hc.2.1
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at hdc; cases hdc
    have hpf : pf = (vv.decodeCert lmsg
        (EnumeratedNetwork.signMessages crypto ps src)).get!.2.2.get! := by
      show AbstractRelayedVote.messageProof vv lmsg _ = _
      unfold AbstractRelayedVote.messageProof; simp [hnd]
    rw [hpf]
    exact vote_nextNodeLocal_vproof_msg_cert vv crypto codec send ex size time
      tr node hk hnr d ctx cr src lmsg ps hb hv hc h0

end VV

section Dest
variable {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)

theorem pp_send_spec
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hs : (q.first.nowSendableMessage c.unseal_ ()).isSome) :
    ∃ msg sigs m, EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg sigs ∧
      codec.dec msg = some (.first m) ∧
      (c.unseal_ ((pcall0.first (codecPP codec)).decode msg).get! ()).isSome ∧
      (q.first.nowSendableMessage c.unseal_ ()).get! = ((c.unseal_
         ((pcall0.first (codecPP codec)).decode msg).get! ()).get!.1, (c.unseal_
             ((pcall0.first (codecPP codec)).decode msg).get! ()).get!.2,
         ((pcall0.first (codecPP codec)).decode msg).get!) := by
  have h := AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)
  have hacc := (h.1.mp hs).2.2
  have hget := h.2 hs
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
      at hacc hget ⊢
  cases evt with
  | message msg sigs =>
    obtain ⟨m, hm⟩ := decode1_preprepare codec msg hacc.1
    exact ⟨msg, sigs, m, rfl, hm, hacc.2.2.2.1, hget⟩
  | _ => simp [_root_.AbstractPreprepare.AcceptMessage] at hacc

theorem p_view_spec (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp) :
    (q.second.pp.nowEnterView c.unseal_).isSome ↔
      (d < st.nodes.length ∧ st.nodes[d]!.isSome ∧
        st.nodes[d]!.get!.second.pp.vproof.isNone ∧
        match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg sigs =>
          AbstractRelayedVote.AcceptVoteHelper (codecP codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.pp (codecP codec))
            st.extra.second.pp.params st.extra.second.pp.priv
            st.nodes.length st.nodes[d]!.get!.second.pp d msg sigs ∨
          AbstractRelayedVote.AcceptCertificateMessageHelper (codecP codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.pp (codecP codec))
            st.extra.second.pp.params st.extra.second.pp.priv
            st.nodes.length st.nodes[d]!.get!.second.pp d msg sigs
        | _ => False) := by
  have h := (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).1
  rw [h]
  simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2, nodes2_get]
  simp only [← AbstractProtocol3.nodes1_spec,
    ← AbstractProtocol2Sum.nodes2_spec, getElem!_nodes1, getElem!_sumNodes2,
    Option.isSome_map]
  exact Iff.rfl

theorem pc_view_spec (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p) :
    (q.second.p.nowEnterView c.unseal_).isSome ↔
      (d < st.nodes.length ∧ st.nodes[d]!.isSome ∧
        st.nodes[d]!.get!.second.p.vproof.isNone ∧
        match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg sigs =>
          AbstractRelayedVote.AcceptVoteHelper (codecPC codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.p (codecPC codec))
            st.extra.second.p.params st.extra.second.p.priv
            st.nodes.length st.nodes[d]!.get!.second.p d msg sigs ∨
          AbstractRelayedVote.AcceptCertificateMessageHelper (codecPC codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.p (codecPC codec))
            st.extra.second.p.params st.extra.second.p.priv
            st.nodes.length st.nodes[d]!.get!.second.p d msg sigs
        | _ => False) := by
  have h := (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq3.2.1 c.unseal_)).1
  rw [h]
  simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2, nodes3_get]
  simp only [← AbstractProtocol3.nodes2_spec,
    ← AbstractProtocol2Sum.nodes2_spec, getElem!_nodes2, getElem!_sumNodes2,
    Option.isSome_map]
  exact Iff.rfl

theorem c_view_spec (hq4 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.c (codecC codec)) (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c) :
    (q.second.c.nowEnterView c.unseal_).isSome ↔
      (d < st.nodes.length ∧ st.nodes[d]!.isSome ∧
        st.nodes[d]!.get!.second.c.vproof.isNone ∧
        match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg sigs =>
          AbstractRelayedVote.AcceptVoteHelper (codecC codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.c (codecC codec))
            st.extra.second.c.params st.extra.second.c.priv
            st.nodes.length st.nodes[d]!.get!.second.c d msg sigs ∨
          AbstractRelayedVote.AcceptCertificateMessageHelper (codecC codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.c (codecC codec))
            st.extra.second.c.params st.extra.second.c.priv
            st.nodes.length st.nodes[d]!.get!.second.c d msg sigs
        | _ => False) := by
  have h := (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq4.2.1 c.unseal_)).1
  rw [h]
  simp only [AbstractProtocol3.state3, AbstractProtocol2Sum.state2, nodes4_get]
  simp only [← AbstractProtocol3.nodes3_spec,
    ← AbstractProtocol2Sum.nodes2_spec, getElem!_nodes3, getElem!_sumNodes2,
    Option.isSome_map]
  exact Iff.rfl

theorem v_proof_sync_dest
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.pp.ctxok)
    (hpcc : st.extra.second.p.ctxok)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (hq4 : AbstractRelayedVote.QueryValidHelper (pcall0.second.c (codecC codec))
        (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c)
    (h0pp : st.nodes[d]!.get!.second.pp.vproof = none)
    (h0p : st.nodes[d]!.get!.second.p.vproof = none)
    (h0c : st.nodes[d]!.get!.second.c.vproof = none)
    (hps0 : st.nodes[d]!.get!.second.p.send = none)
    (hcs0 : st.nodes[d]!.get!.second.c.send = none)
    (hk3 : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hk4 : ¬ AbstractRelayedVote.Broken st.extra.second.c
      st.nodes[d]!.get!.second.c (transition4 crypto codec tr ctx0 (some q)))
    (hnr4 : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true)
    (hpcr : ¬ st.nodes[d]!.get!.second.p.retired = true) :
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
      crypto (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).vproof =
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.c
      crypto (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
        st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.c).vproof := by
  have htr3 := transition3_local crypto codec tr ctx0 q d c l hb
  have htr4 := transition4_local crypto codec tr ctx0 q d c l hb
  have hn2 :
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes[d]!.get!
      = st.nodes[d]!.get!.second.pp := nodes2_get st.nodes d
  have hn3 :
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes[d]!.get!
      = st.nodes[d]!.get!.second.p := nodes3_get st.nodes d
  have hl2 : (AbstractProtocol3.state1
      (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
    show
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = _
    rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hl3 : (AbstractProtocol3.state2
      (AbstractProtocol2Sum.state2 st)).nodes.length = st.nodes.length := by
    show
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = _
    rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hpS := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv2_send pcall0 codec st d _ q hq2 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))
  have hpcS := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv3_send pcall0 codec st d _ q hq3 hpcc hpcr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))
  cases l with
  | timeout t =>
    have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
          (.timeout t) := by
      rw [htr3]; rfl
    have h4 : (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.c
          (.timeout t) := by
      rw [htr4]; rfl
    rw [vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ t h3,
      vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hk4 hnr4 d _
        t h4, h0p, h0c]
  | interrupt =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .interrupt := by rw [hb]; rfl
    have hpsN : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      cases hx : q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        have := (hpS.1.mp (by simp [hx])).2.2
        rw [he] at this; exact this.elim
    have hpcsN : q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      cases hx : q.second.p.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        have := (hpcS.1.mp (by simp [hx])).2.2
        rw [he] at this; exact this.elim
    have hcv : ∀ v pf, HotStuffRoundImplementation.precommitInterruptHelper
        q c .interrupt ≠ .send v pf := by
      intro v pf h
      have := (precommitInterruptHelper_send q c _ v pf h).1
      rw [hpsN] at this; simp at this
    have heq :
        HotStuffRoundImplementation.precommitInterruptHelper q c .interrupt =
        HotStuffRoundImplementation.commitInterruptHelper q c .interrupt := by
      unfold HotStuffRoundImplementation.precommitInterruptHelper
        HotStuffRoundImplementation.commitInterruptHelper
        HotStuffRoundImplementation.laterInterruptHelper
      simp [hpsN, hpcsN, HotStuffRoundImplementation.isMessage]
    have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c .interrupt)
          .interrupt := by
      rw [htr3, he]; rfl
    have h4 : (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.commitContext q c .interrupt)
          .interrupt := by
      rw [htr4, he]; rfl
    rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3
      d _ h3 hcv h0p,
      vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk4 hnr4 d _ h4
        (fun v pf h => hcv v pf (heq.trans h)) h0c]
    show (match HotStuffRoundImplementation.precommitInterruptHelper q c
        .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none) =
      (match HotStuffRoundImplementation.commitInterruptHelper q c
          .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none)
    rw [heq]
  | message cr src msg ps =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) :=
            by rw [hb]; rfl
    have hpv := p_view_spec pcall0 crypto codec st tr q d c hq2
    have hpcv := pc_view_spec pcall0 crypto codec st tr q d c hq3
    have hcv := c_view_spec pcall0 crypto codec st tr q d c hq4
    rw [he] at hpv hpcv hcv
    have hpvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).2
    have hcvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq4.2.1 c.unseal_)).2
    rw [he] at hpvs hcvs hpS hpcS
    have hpcvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq3.2.1 c.unseal_)).2
    rw [he] at hpcvs
    have hppsend : (∀ m, codec.dec msg ≠ some (.first m)) →
        q.first.nowSendableMessage c.unseal_ () = none := by
      intro hn
      cases hx : q.first.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg', sigs', m, he', hm, -⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, -⟩ := he'
        exact absurd hm (hn m)
    have hpview : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        q.second.pp.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.pp.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        rcases (hpv.mp (by simp [hx])).2.2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.1
          exact absurd hm (hn m)
    have hpcview : (∀ m, codec.dec msg ≠ some (.second (.prepare m))) →
        q.second.p.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.p.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        rcases (hpcv.mp (by simp [hx])).2.2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.1
          exact absurd hm (hn m)
    have hcview : (∀ m, codec.dec msg ≠ some (.second (.commit m))) →
        q.second.c.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.c.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        rcases (hcv.mp (by simp [hx])).2.2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode4_commit codec msg ha.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode4_commit codec msg ha.1
          exact absurd hm (hn m)
    have hpsend : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      intro hn
      cases hx : q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        rcases (hpS.1.mp (by simp [hx])).2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1.1
          exact absurd hm (hn m)
    have hpcsend : (∀ m, codec.dec msg ≠ some (.second (.prepare m))) →
        q.second.p.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      intro hn
      cases hx : q.second.p.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        rcases (hpcS.1.mp (by simp [hx])).2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.2.1.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.2.1.1
          exact absurd hm (hn m)
    have hA : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        (∀ m, codec.dec msg ≠ some (.second (.prepare m))) →
        (∀ m, codec.dec msg ≠ some (.second (.commit m))) →
        (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
                .interrupt →
        (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
                .interrupt →
        (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
          crypto (codecPC codec) (computePrecommitSend st.nodes)
            st.extra.second.p st.nodes.length st.time
            (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.p).vproof =
        (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.c
          crypto (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
            st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.c).vproof := by
      intro hn2 hn3 hn4 h3 h4
      have heq : HotStuffRoundImplementation.precommitInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) =
          HotStuffRoundImplementation.commitInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) := by
        unfold HotStuffRoundImplementation.precommitInterruptHelper
          HotStuffRoundImplementation.commitInterruptHelper
          HotStuffRoundImplementation.laterInterruptHelper
        simp [hpview hn2, hpcview hn3, hcview hn4, hpsend hn2, hpcsend hn3,
          HotStuffRoundImplementation.isWakeInterrupt,
          HotStuffRoundImplementation.isMessage,
          HotStuffRoundImplementation.enterEither]
      have hcv' : ∀ v pf, HotStuffRoundImplementation.precommitInterruptHelper
          q c (.message msg (EnumeratedNetwork.signMessages crypto ps src)) ≠
            .send v pf := by
        intro v pf h
        have := (precommitInterruptHelper_send q c _ v pf h).1
        rw [hpsend hn2] at this; simp at this
      rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3
        d _ h3 hcv' h0p,
        vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk4 hnr4 d _ h4
          (fun v pf h => hcv' v pf (heq.trans h)) h0c]
      show (match HotStuffRoundImplementation.precommitInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) with
        | .wake pf v o => some (pf, v, o) | _ => none) =
        (match HotStuffRoundImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) with
        | .wake pf v o => some (pf, v, o) | _ => none)
      rw [heq]
    rcases hdec : codec.dec msg with _ | m | (m | m | m)
    · apply hA (by simp [hdec]) (by simp [hdec]) (by simp [hdec])
      · rw [htr3, he]
        simp [AbstractProtocol2Sum.lockstep2, AbstractProtocol3.lockstep2, hdec]
        rfl
      · rw [htr4, he]
        simp [AbstractProtocol2Sum.lockstep2, AbstractProtocol3.lockstep3, hdec]
        rfl
    · apply hA (by simp [hdec]) (by simp [hdec]) (by simp [hdec])
      · rw [htr3, he,
          (lockstep_preprepare codec d _ cr src msg ps m hdec).2.2.1]; rfl
      · rw [htr4, he,
          (lockstep_preprepare codec d _ cr src msg ps m hdec).2.2.2]; rfl
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.second (.prepare m')) := by
        simp [hdec]
      have hn4 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      have h4 : (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr4, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.2.2]
        rfl
      by_cases hacc : AbstractRelayedVote.AcceptVoteHelper
          (codecP codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
          st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp d
          msg (EnumeratedNetwork.signMessages crypto ps src) ∨
        AbstractRelayedVote.AcceptCertificateMessageHelper
          (codecP codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
          st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp d
          msg (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.second.pp.nowEnterView c.unseal_).isSome :=
            hpv.mpr ⟨hd.1, hd.2, by rw [h0pp]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hpvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        have hC : (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt ()
            = .wake w.1 w.2.1 w.2.2 := by
          show HotStuffRoundImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.commitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hw, hpcsend hn3, HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk4 hnr4 d _
          h4 (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hC]
        by_cases hgo : ¬ c.stopped () ∧ (q.second.pp.nowSendableMessage
            (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome
        · obtain ⟨hto, hs⟩ := hgo
          obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
          have hv := (hpS.2 hs).2.1
          rw [hn2, h0pp, hsx, Option.get!_some] at hv
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
          have hP : (HotStuffRoundImplementation.precommitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .send s.1 s.2.1 := by
            show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.precommitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            simp [hto, hsx, HotStuffRoundImplementation.isWakeInterrupt]
          rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ s.1
            s.2.1 h3 hP hps0 h0p (by rw [hv]; exact e2), hv]
          dsimp only
          rw [e1, e3, e4]
          rfl
        · have hP : (HotStuffRoundImplementation.precommitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .wake w.1 w.2.1 w.2.2 := by
            show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.precommitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            rcases not_and_or.mp hgo with h | h
            · simp at h
              simp [hw, h, HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
            · simp at h
              simp [hw, h, HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
          rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h3 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP]
      · have hnone : q.second.pp.nowEnterView c.unseal_ = none := by
          cases hx : q.second.pp.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hpv.mp (by simp [hx])).2.2.2 hacc
        have hsN : q.second.pp.nowSendableMessage
            (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
          cases hx : q.second.pp.nowSendableMessage
              (HotStuffRoundAPI.checkViewProof c.unseal_) with
          | none => rfl
          | some _ =>
            rcases (hpS.1.mp (by simp [hx])).2.2 with ha | ha
            · rw [hn2, hl2] at ha; exact (hacc (Or.inl ha.2.1)).elim
            · rw [hn2, hl2] at ha; exact (hacc (Or.inr ha.2.1)).elim
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hnone, hcview hn4, hsN, hppsend hn1,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        have hC : (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.commitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hnone, hpcview hn3, hpcsend hn3, hppsend hn1,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _
            hk3 hnr3 d _ h3
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p,
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk4 hnr4 d _ h4
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hP, hC]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn2 : ∀ m', codec.dec msg ≠ some (.second (.preprepare m')) := by
        simp [hdec]
      have hn4 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr3, he, (lockstep_precommit codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      have h4 : (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr4, he, (lockstep_precommit codec d _ cr src msg ps m hdec).2.2.2]
        rfl
      by_cases hacc : AbstractRelayedVote.AcceptVoteHelper
          (codecPC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.p (codecPC codec)) st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length st.nodes[d]!.get!.second.p d
          msg (EnumeratedNetwork.signMessages crypto ps src) ∨
        AbstractRelayedVote.AcceptCertificateMessageHelper
          (codecPC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.p (codecPC codec)) st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length st.nodes[d]!.get!.second.p d
          msg (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.second.p.nowEnterView c.unseal_).isSome :=
            hpcv.mpr ⟨hd.1, hd.2, by rw [h0p]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hpcvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        rw [vote_nextNodeLocal_vproof_msg_entry
            (applyCodec pcall0 codec).second.p crypto (codecPC codec)
            (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.p hk3 hnr3 d _ cr src msg ps h3
            hq3.2.2.2.2.2.2.2.2.2.2.2.1 hacc h0p]
        by_cases hgo : ¬ c.stopped () ∧ (q.second.p.nowSendableMessage
            (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome
        · obtain ⟨hto, hs⟩ := hgo
          obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
          have hv := (hpcS.2 hs).2.1
          rw [hn3, h0p, hsx, Option.get!_some] at hv
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
          have hC : (HotStuffRoundImplementation.commitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .send s.1 s.2.1 := by
            show HotStuffRoundImplementation.commitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.commitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            simp [hto, hsx, HotStuffRoundImplementation.isWakeInterrupt]
          rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hk4 hnr4 d _ s.1
            s.2.1 h4 hC hcs0 h0c (by rw [hv]; exact e2), hv]
          rfl
        · have hC : (HotStuffRoundImplementation.commitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .wake w.1 w.2.1 w.2.2 := by
            show HotStuffRoundImplementation.commitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.commitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            rcases not_and_or.mp hgo with h | h
            · simp at h
              simp [hw, h, hpview hn2,
                  HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
            · simp at h
              simp [hw, h, hpview hn2,
                  HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
          rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk4 hnr4 d _
            h4 (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hC]
          dsimp only
          rw [e1, e3, e4]
          rfl
      · have hnone : q.second.p.nowEnterView c.unseal_ = none := by
          cases hx : q.second.p.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hpcv.mp (by simp [hx])).2.2.2 hacc
        have hsN : q.second.p.nowSendableMessage
            (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
          cases hx : q.second.p.nowSendableMessage
              (HotStuffRoundAPI.checkViewProof c.unseal_) with
          | none => rfl
          | some _ =>
            rcases (hpcS.1.mp (by simp [hx])).2.2 with ha | ha
            · rw [hn3, hl3] at ha; exact (hacc (Or.inl ha.2.1)).elim
            · rw [hn3, hl3] at ha; exact (hacc (Or.inr ha.2.1)).elim
        have hC : (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.commitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hnone, hpview hn2, hsN, hppsend hn1,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_msg_reject
            (applyCodec pcall0 codec).second.p crypto (codecPC codec)
            (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.p hk3 hnr3 d _ cr src msg ps h3
            (fun h => hacc (Or.inl h)) (fun h => hacc (Or.inr h)),
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk4 hnr4 d _ h4
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hC, h0p]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn2 : ∀ m', codec.dec msg ≠ some (.second (.preprepare m')) := by
        simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.second (.prepare m')) := by
        simp [hdec]
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      have h4 : (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr4, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.2.2]
        rfl
      by_cases hacc : AbstractRelayedVote.AcceptVoteHelper
          (codecC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.c (codecC codec)) st.extra.second.c.params
          st.extra.second.c.priv st.nodes.length st.nodes[d]!.get!.second.c d
          msg (EnumeratedNetwork.signMessages crypto ps src) ∨
        AbstractRelayedVote.AcceptCertificateMessageHelper
          (codecC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.c (codecC codec)) st.extra.second.c.params
          st.extra.second.c.priv st.nodes.length st.nodes[d]!.get!.second.c d
          msg (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.second.c.nowEnterView c.unseal_).isSome :=
            hcv.mpr ⟨hd.1, hd.2, by rw [h0c]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hcvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt ()
            = .wake w.1 w.2.1 w.2.2 := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hw, hpsend hn2, hpview hn2,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h3 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP,
          vote_nextNodeLocal_vproof_msg_entry
            (applyCodec pcall0 codec).second.c crypto (codecC codec)
            (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
            st.time (transition4 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.c hk4 hnr4 d _ cr src msg ps h4
            hq4.2.2.2.2.2.2.2.2.2.2.2.1 hacc h0c]
        dsimp only
        rw [e1, e3, e4]
        rfl
      · have hnone : q.second.c.nowEnterView c.unseal_ = none := by
          cases hx : q.second.c.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hcv.mp (by simp [hx])).2.2.2 hacc
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hnone, hpview hn2, hpsend hn2, hppsend hn1,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h3 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP,
          vote_nextNodeLocal_vproof_msg_reject
            (applyCodec pcall0 codec).second.c crypto (codecC codec)
            (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
            st.time (transition4 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.c hk4 hnr4 d _ cr src msg ps h4
            (fun h => hacc (Or.inl h)) (fun h => hacc (Or.inr h)), h0c]

theorem v_proof_sync_dest_p
    (hb : tr.base = .local_ d c l) (hpc : st.extra.second.pp.ctxok)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (hq4 : AbstractRelayedVote.QueryValidHelper (pcall0.second.c (codecC codec))
        (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c)
    (h0pp : st.nodes[d]!.get!.second.pp.vproof = none)
    (h0p : st.nodes[d]!.get!.second.p.vproof = none)
    (hps0 : st.nodes[d]!.get!.second.pp.send = none)
    (hpcs0 : st.nodes[d]!.get!.second.p.send = none)
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true)
    (hk2 : ¬ AbstractRelayedVote.Broken st.extra.second.pp
      st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 (some q)))
    (hnr2 : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hk3 : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q))) :
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.pp
      crypto (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp).vproof =
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
      crypto (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).vproof := by
  have htr2 := transition2_local crypto codec tr ctx0 q d c l hb
  have htr3 := transition3_local crypto codec tr ctx0 q d c l hb
  have hn2 :
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes[d]!.get!
      = st.nodes[d]!.get!.second.pp := nodes2_get st.nodes d
  have hpS := (AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv2_send pcall0 codec st d _ q hq2 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))
  cases l with
  | timeout t =>
    have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.pp
          (.timeout t) := by
      rw [htr2]; rfl
    have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
          (.timeout t) := by
      rw [htr3]; rfl
    rw [vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hk2 hnr2 d _ t h2,
      vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
        t h3, h0pp, h0p]
  | interrupt =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .interrupt := by rw [hb]; rfl
    have hpp : q.first.nowSendableMessage c.unseal_ () = none := by
      cases hx : q.first.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg, sigs, -, he', -⟩ :=
            pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'; cases he'
    have hpsN : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      cases hx : q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        have := (hpS.1.mp (by simp [hx])).2.2
        rw [he] at this; exact this.elim
    have hcv : ∀ v pf, HotStuffRoundImplementation.prepareInterruptHelper
        q c .interrupt ≠ .send v pf := by
      intro v pf h
      have := (prepareInterruptHelper_send q c _ v pf h).1
      rw [hpp] at this; simp at this
    have heq :
        HotStuffRoundImplementation.prepareInterruptHelper q c .interrupt =
        HotStuffRoundImplementation.precommitInterruptHelper q c
          .interrupt := by
      unfold HotStuffRoundImplementation.prepareInterruptHelper
        HotStuffRoundImplementation.precommitInterruptHelper
        HotStuffRoundImplementation.laterInterruptHelper
      simp [hpp, hpsN, HotStuffRoundImplementation.isMessage]
    have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.prepareContext q c .interrupt)
          .interrupt := by
      rw [htr2, he]; rfl
    have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c .interrupt)
          .interrupt := by
      rw [htr3, he]; rfl
    rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk2 hnr2
      d _ h2 hcv h0pp,
      vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ h3
        (fun v pf h => hcv v pf (heq.trans h)) h0p]
    show (match HotStuffRoundImplementation.prepareInterruptHelper q c
        .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none) =
      (match HotStuffRoundImplementation.precommitInterruptHelper q c
          .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none)
    rw [heq]
  | message cr src msg ps =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) :=
            by rw [hb]; rfl
    have hpv := p_view_spec pcall0 crypto codec st tr q d c hq2
    have hpcv := pc_view_spec pcall0 crypto codec st tr q d c hq3
    have hcv := c_view_spec pcall0 crypto codec st tr q d c hq4
    rw [he] at hpv hpcv hcv
    have hpvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).2
    have hpcvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq3.2.1 c.unseal_)).2
    rw [he] at hpvs hpcvs hpS
    have hpview : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        q.second.pp.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.pp.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        rcases (hpv.mp (by simp [hx])).2.2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.1
          exact absurd hm (hn m)
    have hpcview : (∀ m, codec.dec msg ≠ some (.second (.prepare m))) →
        q.second.p.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.p.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        rcases (hpcv.mp (by simp [hx])).2.2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode3_precommit codec msg ha.1
          exact absurd hm (hn m)
    have hcview : (∀ m, codec.dec msg ≠ some (.second (.commit m))) →
        q.second.c.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.c.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        rcases (hcv.mp (by simp [hx])).2.2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode4_commit codec msg ha.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode4_commit codec msg ha.1
          exact absurd hm (hn m)
    have hppsend : (∀ m, codec.dec msg ≠ some (.first m)) →
        q.first.nowSendableMessage c.unseal_ () = none := by
      intro hn
      cases hx : q.first.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg', sigs', m, he', hm, -⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, -⟩ := he'
        exact absurd hm (hn m)
    have hpsend : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      intro hn
      cases hx : q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        rcases (hpS.1.mp (by simp [hx])).2.2 with ha | ha
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1.2.1
          exact absurd hm (hn m)
        · obtain ⟨m, hm⟩ := decode2_prepare codec msg ha.2.1.1
          exact absurd hm (hn m)
    have hA : (∀ m, codec.dec msg ≠ some (.first m)) →
        (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        (∀ m, codec.dec msg ≠ some (.second (.prepare m))) →
        (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
                .interrupt →
        (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
                .interrupt →
        (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.pp
          crypto (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
            st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.pp).vproof =
        (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
          crypto (codecPC codec) (computePrecommitSend st.nodes)
            st.extra.second.p st.nodes.length st.time
            (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.p).vproof := by
      intro hn1 hn2 hn3 h2 h3
      have heq : HotStuffRoundImplementation.prepareInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) =
          HotStuffRoundImplementation.precommitInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) := by
        unfold HotStuffRoundImplementation.prepareInterruptHelper
          HotStuffRoundImplementation.precommitInterruptHelper
          HotStuffRoundImplementation.laterInterruptHelper
        simp [hpview hn2, hpcview hn3, hppsend hn1, hpsend hn2,
          HotStuffRoundImplementation.isWakeInterrupt,
          HotStuffRoundImplementation.isMessage,
          HotStuffRoundImplementation.enterEither]
      have hcv' : ∀ v pf, HotStuffRoundImplementation.prepareInterruptHelper
          q c (.message msg (EnumeratedNetwork.signMessages crypto ps src)) ≠
            .send v pf := by
        intro v pf h
        have := (prepareInterruptHelper_send q c _ v pf h).1
        rw [hppsend hn1] at this; simp at this
      rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk2 hnr2
        d _ h2 hcv' h0pp,
        vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ h3
          (fun v pf h => hcv' v pf (heq.trans h)) h0p]
      show (match HotStuffRoundImplementation.prepareInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) with
        | .wake pf v o => some (pf, v, o) | _ => none) =
        (match HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) with
        | .wake pf v o => some (pf, v, o) | _ => none)
      rw [heq]
    rcases hdec : codec.dec msg with _ | m | (m | m | m)
    · apply hA (by simp [hdec]) (by simp [hdec]) (by simp [hdec])
      · rw [htr2, he]
        simp [AbstractProtocol2Sum.lockstep2, AbstractProtocol3.lockstep1, hdec]
        rfl
      · rw [htr3, he]
        simp [AbstractProtocol2Sum.lockstep2, AbstractProtocol3.lockstep2, hdec]
        rfl
    ·
      have hn2 : ∀ m', codec.dec msg ≠ some (.second (.preprepare m')) := by
        simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.second (.prepare m')) := by
        simp [hdec]
      have hn4 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he, (lockstep_preprepare codec d _ cr src msg ps m hdec).2.1]
        rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he,
          (lockstep_preprepare codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      by_cases hgo : ¬ c.stopped () ∧
          (q.first.nowSendableMessage c.unseal_ ()).isSome
      · obtain ⟨hto, hs⟩ := hgo
        obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨msg', sigs', m', he', -, hu, hget⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 hs
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rw [hsx, Option.get!_some] at hget
        have hu' : (c.unseal_ s.2.2 ()).isSome := by rw [hget]; exact hu
        have hC : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
            .wake s.2.2 s.1 s.2.1 := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hpview hn2, hcview hn4, hpsend hn2, hto, hsx,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h3 (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0p, hC]
        by_cases hmv : c.mayVote s.2.2 = true
        · have hP : (HotStuffRoundImplementation.prepareContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .send s.1 s.2.2 := by
            show HotStuffRoundImplementation.prepareInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.prepareInterruptHelper
            simp [hpcview hn3, hcview hn4, hto, hsx, hmv,
              HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither]
          rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hk2 hnr2 d _ s.1
            s.2.2 h2 hP hps0 h0pp hu']
          dsimp only
          rw [hget]
          rfl
        · have hP : (HotStuffRoundImplementation.prepareContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .wake s.2.2 s.1 s.2.1 := by
            show HotStuffRoundImplementation.prepareInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.prepareInterruptHelper
            simp [hpcview hn3, hcview hn4, hto, hsx, hmv,
              HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither]
          rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk2 hnr2 d _
            h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0pp, hP]
      · have hP : (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.prepareInterruptHelper
          rcases not_and_or.mp hgo with h | h
          · simp at h
            simp [hpcview hn3, hcview hn4, h,
              HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither]
          · simp at h
            simp [hpcview hn3, hcview hn4, h,
              HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither]
        have hC : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          rcases not_and_or.mp hgo with h | h
          · simp at h
            simp [hpview hn2, hcview hn4, hpsend hn2, h,
              HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither]
          · simp at h
            simp [hpview hn2, hcview hn4, hpsend hn2, h,
              HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _
            hk2 hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0pp,
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ h3
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0p, hP, hC]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.second (.prepare m')) := by
        simp [hdec]
      have hn4 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr2, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.1]
        rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      by_cases hacc : AbstractRelayedVote.AcceptVoteHelper
          (codecP codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
          st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp d
          msg (EnumeratedNetwork.signMessages crypto ps src) ∨
        AbstractRelayedVote.AcceptCertificateMessageHelper
          (codecP codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
          st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp d
          msg (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.second.pp.nowEnterView c.unseal_).isSome :=
            hpv.mpr ⟨hd.1, hd.2, by rw [h0pp]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hpvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        rw [vote_nextNodeLocal_vproof_msg_entry
            (applyCodec pcall0 codec).second.pp crypto (codecP codec)
            (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.pp hk2 hnr2 d _ cr src msg ps h2
            hq2.2.2.2.2.2.2.2.2.2.2.2.1 hacc h0pp]
        by_cases hgo : ¬ c.stopped () ∧ (q.second.pp.nowSendableMessage
            (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome
        · obtain ⟨hto, hs⟩ := hgo
          obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
          have hv := (hpS.2 hs).2.1
          rw [hn2, h0pp, hsx, Option.get!_some] at hv
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
          have hC : (HotStuffRoundImplementation.precommitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .send s.1 s.2.1 := by
            show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.precommitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            simp [hto, hsx, HotStuffRoundImplementation.isWakeInterrupt]
          rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ s.1
            s.2.1 h3 hC hpcs0 h0p (by rw [hv]; exact e2), hv]
          rfl
        · have hC : (HotStuffRoundImplementation.precommitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
              = .wake w.1 w.2.1 w.2.2 := by
            show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.precommitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            rcases not_and_or.mp hgo with h | h
            · simp at h
              simp [hw, h, HotStuffRoundImplementation.isWakeInterrupt,
                HotStuffRoundImplementation.isMessage,
                HotStuffRoundImplementation.enterEither]
            · simp at h
              simp [hw, h, HotStuffRoundImplementation.isWakeInterrupt,
                HotStuffRoundImplementation.isMessage,
                HotStuffRoundImplementation.enterEither]
          rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h3 (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0p, hC]
          dsimp only
          rw [e1, e3, e4]
          rfl
      · have hnone : q.second.pp.nowEnterView c.unseal_ = none := by
          cases hx : q.second.pp.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hpv.mp (by simp [hx])).2.2.2 hacc
        have hsN : q.second.pp.nowSendableMessage
            (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
          cases hx : q.second.pp.nowSendableMessage
              (HotStuffRoundAPI.checkViewProof c.unseal_) with
          | none => rfl
          | some _ =>
            rcases (hpS.1.mp (by simp [hx])).2.2 with ha | ha
            · have hl2 : (AbstractProtocol3.state1
                  (AbstractProtocol2Sum.state2 st)).nodes.length =
                  st.nodes.length := by
                show (AbstractProtocol3.nodes1
                  (AbstractProtocol2Sum.nodes2 st.nodes)).length = _
                rw [← AbstractProtocol3.nodes1_spec,
                  ← AbstractProtocol2Sum.nodes2_spec]
              rw [hn2, hl2] at ha; exact (hacc (Or.inl ha.2.1)).elim
            · have hl2 : (AbstractProtocol3.state1
                  (AbstractProtocol2Sum.state2 st)).nodes.length =
                  st.nodes.length := by
                show (AbstractProtocol3.nodes1
                  (AbstractProtocol2Sum.nodes2 st.nodes)).length = _
                rw [← AbstractProtocol3.nodes1_spec,
                  ← AbstractProtocol2Sum.nodes2_spec]
              rw [hn2, hl2] at ha; exact (hacc (Or.inr ha.2.1)).elim
        have hC : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [hnone, hcview hn4, hsN, hppsend hn1,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_msg_reject
            (applyCodec pcall0 codec).second.pp crypto (codecP codec)
            (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.pp hk2 hnr2 d _ cr src msg ps h2
            (fun h => hacc (Or.inl h)) (fun h => hacc (Or.inr h)),
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ h3
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0p, hC, h0pp]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn2 : ∀ m', codec.dec msg ≠ some (.second (.preprepare m')) := by
        simp [hdec]
      have hn4 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he, (lockstep_precommit codec d _ cr src msg ps m hdec).2.1]
        rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr3, he, (lockstep_precommit codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      have hn3 : (AbstractProtocol3.state2
          (AbstractProtocol2Sum.state2 st)).nodes[d]!.get! =
            st.nodes[d]!.get!.second.p := nodes3_get st.nodes d
      by_cases hacc : AbstractRelayedVote.AcceptVoteHelper
          (codecPC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.p (codecPC codec)) st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length st.nodes[d]!.get!.second.p d
          msg (EnumeratedNetwork.signMessages crypto ps src) ∨
        AbstractRelayedVote.AcceptCertificateMessageHelper
          (codecPC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
          (pcall0.second.p (codecPC codec)) st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length st.nodes[d]!.get!.second.p d
          msg (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.second.p.nowEnterView c.unseal_).isSome :=
            hpcv.mpr ⟨hd.1, hd.2, by rw [h0p]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hpcvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        have hP : (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
            .wake w.1 w.2.1 w.2.2 := by
          show HotStuffRoundImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.prepareInterruptHelper
          simp [hw, HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _
            hk2 hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0pp, hP,
          vote_nextNodeLocal_vproof_msg_entry
            (applyCodec pcall0 codec).second.p crypto (codecPC codec)
            (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.p hk3 hnr3 d _ cr src msg ps h3
            hq3.2.2.2.2.2.2.2.2.2.2.2.1 hacc h0p]
        dsimp only
        rw [e1, e3, e4]
        rfl
      · have hnone : q.second.p.nowEnterView c.unseal_ = none := by
          cases hx : q.second.p.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hpcv.mp (by simp [hx])).2.2.2 hacc
        have hP : (HotStuffRoundImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.prepareInterruptHelper
          simp [hnone, hcview hn4, hppsend hn1,
            HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _
            hk2 hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0pp, hP,
          vote_nextNodeLocal_vproof_msg_reject
            (applyCodec pcall0 codec).second.p crypto (codecPC codec)
            (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.second.p hk3 hnr3 d _ cr src msg ps h3
            (fun h => hacc (Or.inl h)) (fun h => hacc (Or.inr h)), h0p]
    · apply hA (by simp [hdec]) (by simp [hdec]) (by simp [hdec])
      · rw [htr2, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.1]; rfl
      · rw [htr3, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.2.1]
        rfl

end Dest

theorem pp_send_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hlr : match tr.base with
      | .local_ d _ _ => ¬ (RetiringStep st tr ∧ d = leader st)
      | .global _ => True) :
    (st.extra.first.send.isSome →
      (next pcall crypto codec ctx0 st tr qy).extra.first.send =
        st.extra.first.send) ∧
    ((next pcall crypto codec ctx0 st tr qy).extra.first.send.isSome →
      st.extra.first.send.isSome ∨
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).2.1]
  by_cases h : (match tr.base with
      | .local_ d _ _ => d < st.nodes.length ∧ st.nodes[d]!.isSome
      | .global _ => False) ∧ qy.isSome
  · obtain ⟨hd, hq⟩ := h
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw [hb] at hd; exact hd.elim
    · rw [hb] at hd hlr
      obtain ⟨a1, a2, -⟩ := nextExtra_local_pp pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
        (fun ⟨h1, h2⟩ => hlr
            ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h1,
            h2⟩)
      exact ⟨a1, a2⟩
  · rw [nextExtra_noop pcall crypto codec ctx0 st tr qy _ h]
    exact ⟨fun _ => rfl, fun h => Or.inl h⟩

theorem leaderok_state1 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    decide (∃ n, HonestNode (AbstractProtocol2Sum.state1 st).nodes
        (_root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st)) n ∧
          n.retired = false) = decide (LeaderOkC st) := by
  have hl : (AbstractProtocol2Sum.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol2Sum.nodes1_spec st.nodes).symm
  have hL : _root_.AbstractPreprepare.leader (AbstractProtocol2Sum.state1 st) =
      leader st := by unfold _root_.AbstractPreprepare.leader
                       leader; rw [hl]; rfl
  rw [decide_eq_decide, exists_honestNode_iff_get!, hL, hl]
  unfold LeaderOkC LeaderOkNodes
  simp only [AbstractProtocol2Sum.state1, getElem!_sumNodes1, Option.isSome_map]
  by_cases h1 : leader st < st.nodes.length <;> cases h2 :
    st.nodes[leader st]! <;> simp_all

theorem acceptMessage_codec1 {M1 M2 M3 M4 Private : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (u : PreprepareAPI.UnsealQ)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (lok : Bool) (node : _root_.AbstractPreprepare.Node) (id : NodeID)
    (evt : Event) (h : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
        priv ex lok node id evt) :
    _root_.AbstractPreprepare.AcceptMessage codec u priv ex lok node id
      evt := by
  unfold _root_.AbstractPreprepare.AcceptMessage at h ⊢
  cases evt with
  | message msg sigs =>
    obtain ⟨m, hm⟩ := decode1_preprepare codec msg h.1
    exact ⟨by simp [hm], h.2⟩
  | _ => exact h

theorem preprepare_nextNodeLocal_accept {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node) (d : Nat)
    (ctx : PreprepareAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (ha : _root_.AbstractPreprepare.AcceptMessage codec ctx.unseal_ priv ex
      leaderok node d (.message lmsg
          (EnumeratedNetwork.signMessages crypto ps src)))
    (hr : ¬ _root_.AbstractPreprepare.Retiring time tr)
    (hl : _root_.AbstractPreprepare.RetireOk node tr) :
    (_root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node).recv =
        some ((ctx.unseal_ (priv.decode lmsg).get! ()).get!.1,
          (priv.decode lmsg).get!) := by
  have hm : _root_.AbstractPreprepare.MessageTransitionOk crypto codec priv ex
      leaderok node tr := by
    unfold _root_.AbstractPreprepare.MessageTransitionOk; rw [hb]; exact ha
  unfold _root_.AbstractPreprepare.nextNodeLocal
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [ite_eq_left hm]
  try dsimp only
  split
  next d' ctx' l' msg sigs hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  next hn =>
    exact (hn d ctx _ lmsg (EnumeratedNetwork.signMessages crypto ps src) hb
        (by rw [hb]; rfl)).elim

theorem prepareInterruptHelper_send_full (q : Query)
    (c : HotStuffRoundAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof) (h : HotStuffRoundImplementation.prepareInterruptHelper q c
        evt = .send v pf) : (q.first.nowSendableMessage c.unseal_ ()).isSome ∧
    v = (q.first.nowSendableMessage c.unseal_ ()).get!.1 ∧
    pf = (q.first.nowSendableMessage c.unseal_ ()).get!.2.2 := by
  unfold HotStuffRoundImplementation.prepareInterruptHelper at h
  split at h
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only at h
    split at h
    · simp at h
    · split at h
      · split at h
        · rename_i heq
          split at h
          · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
            rw [heq]; exact ⟨rfl, h.1.symm, h.2.symm⟩
          · simp at h
        · simp at h
      · simp at h

theorem vote_nextNodeLocal_send_fresh_vproof {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr)
    (hs : AbstractRelayedVote.ContextStepOk node tr) (h0 : node.send = none)
    (h : (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).send.isSome) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).vproof.isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨d, ctx, pf, hb, hi⟩ :=
    vote_nextNodeLocal_send_fresh vv crypto codec send ex size time
    tr node hk hnr v h0 hv
  by_cases hp : node.vproof.isSome
  · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk hnr hp]; exact hp
  · have hu : (ctx.unseal_ pf ()).isSome := by
      have hs1 := hs.1
      rw [hb] at hs1
      have hnr' : ¬ ctx.retire () = true := fun h => hnr (by
        unfold AbstractRelayedVote.Retiring; rw [hb]; exact ⟨h, trivial⟩)
      have := hs1 ⟨trivial, hnr'⟩
      unfold AbstractRelayedVote.ValidSendContext at this
      rw [hi] at this
      exact this
    rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hk hnr d ctx v pf hb hi
        h0 (by simpa using hp) hu]
    rfl

theorem leaderOkC_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) :
    let st' := next pcall crypto codec ctx0 st tr qy
    LeaderOkC st' → LeaderOkC st ∧ (st.extra.first.send.isSome →
        st'.extra.first.send = st.extra.first.send) := by
  intro st' ⟨hl1, hl2, hl3⟩
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  have hL : leader st' = leader st :=
      (leader_next pcall crypto codec ctx0 st tr qy).2.2.2.2.2
  have hlen := nextNodes_length pcall crypto codec ctx0 st tr qy
  have hsome := nextNodes_isSome pcall crypto codec ctx0 st tr qy
  rw [hL] at hl1 hl2 hl3
  have hl1' : leader st < st.nodes.length := by
    have : st'.nodes.length = st.nodes.length := by rw [hN, hlen]
    rw [this] at hl1; exact hl1
  have hl2' : st.nodes[leader st]!.isSome := by
    have : st'.nodes[leader st]!.isSome =
        st.nodes[leader st]!.isSome := by rw [hN, hsome]
    rw [this] at hl2; exact hl2
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨h1, h2⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    have : st'.nodes = st.nodes := h1
    rw [this] at hl3
    exact ⟨⟨hl1', hl2', hl3⟩,
        fun _ => by show st'.extra.first.send =
                     _; rw [show st'.extra = st.extra from h2]⟩
  · by_cases hdl : d = leader st ∧ d < st.nodes.length ∧ st.nodes[d]!.isSome
    · obtain ⟨rfl, hd⟩ := hdl
      obtain ⟨q, rfl⟩ := hq _ c l hb hd
      obtain ⟨hr, hnr, -, -, -⟩ :=
        nextNodes_dest_retired pcall crypto codec ctx0 st tr q _ c l hs hl hb hd
      have hl3' : ¬ ((nextNodes crypto codec ctx0 pcall st tr (some q))[leader
          st]!.get!.first.retired = true) := by rw [← hN]; exact hl3
      by_cases hrs : RetiringStep st tr
      · rw [(hr hrs).2.1] at hl3'
        simp only [decide_true, Bool.true_and, Bool.or_eq_true, not_or] at hl3'
        refine ⟨⟨hl1', hl2', hl3'.1⟩, fun h => absurd h hl3'.2⟩
      · rw [(hnr hrs).1] at hl3'
        refine ⟨⟨hl1', hl2', hl3'⟩, ?_⟩
        exact (pp_send_next pcall crypto codec ctx0 st tr (some q)
          (by rw [hb]; exact fun h => hrs h.1)).1
    · have hlr : match tr.base with
          | .local_ d _ _ => ¬ (RetiringStep st tr ∧ d = leader st)
          | .global _ => True := by
        rw [hb]; rintro ⟨-, rfl⟩
        exact hdl ⟨rfl, hl1', hl2'⟩
      have hsame : (nextNodes crypto codec ctx0 pcall st tr qy)[leader st]! =
          st.nodes[leader st]! := by
        by_cases hdl' : d = leader st
        · subst hdl'
          exact congrArg (·[leader st]!)
            (nextNodes_noop pcall crypto codec ctx0 st tr qy
            (by rw [hb]; exact fun hd => hdl ⟨rfl, hd⟩))
        · exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy _
              (by rw [hb]; exact hdl')
      have hl3' : ¬ st.nodes[leader st]!.get!.first.retired = true := by
        rw [← hsame, ← hN]; exact hl3
      exact ⟨⟨hl1', hl2', hl3'⟩,
          (pp_send_next pcall crypto codec ctx0 st tr qy hlr).1⟩

theorem retired_timeout {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : LatchStep st tr)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hr : RetiredAt st.nodes[d]!.get!)
    (hnr : ¬ RetiringStep st tr) : ∃ t, l = .timeout t := by
  have hc := latchStep_local st tr d c l hl hb hd hr
  unfold RetiringStep at hnr; rw [hb] at hnr
  cases l with
  | timeout t => exact ⟨t, rfl⟩
  | _ => exact absurd ⟨hc, trivial⟩ hnr

theorem vote_nextNodeActive_timeout {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (ctxok : Bool) (hnr : ¬ AbstractRelayedVote.Retiring time tr) (d : Nat)
    (ctx : RelayedVoteAPI.Context) (t : Time)
    (hb : tr.base = .local_ d ctx (.timeout t)) :
    AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time
      tr node ctxok =
      { node with recv := if ctxok then node.recv else tr.abs.recv } := by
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
  simp only [hnr, hw, hs, hm, hmc, ↓reduceIte]

theorem preprepare_nextNodeLocal_timeout {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : _root_.AbstractPreprepare.PrivateCall Private)
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : _root_.AbstractPreprepare.Transition Private Nonce)
    (node : _root_.AbstractPreprepare.Node)
    (hr : ¬ _root_.AbstractPreprepare.Retiring time tr)
    (hl : _root_.AbstractPreprepare.RetireOk node tr)
    (d : Nat) (ctx : PreprepareAPI.Context) (t : Time)
    (hb : tr.base = .local_ d ctx (.timeout t)) :
    _root_.AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node = node := by
  unfold _root_.AbstractPreprepare.nextNodeLocal
  unfold _root_.AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  refine ite_eq_right fun hm => ?_
  unfold _root_.AbstractPreprepare.MessageTransitionOk at hm
  rw [hb] at hm
  simp [EnumeratedNetwork.transitionEvent,
      _root_.AbstractPreprepare.AcceptMessage] at hm

theorem nextNodes_dest_timeout {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context) (t : Time)
    (hs : Sane st) (hl : LatchStep st tr)
    (hb : tr.base = .local_ d c (.timeout t))
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hnr : ¬ RetiringStep st tr)
    (hcs : AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.pp
      (transition2 crypto codec tr ctx0 (some q))) :
    let n := st.nodes[d]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get!
    n'.first = n.first ∧ n'.second.pp = n.second.pp ∧
      n'.second.p.vproof = n.second.p.vproof ∧
      n'.second.p.send = n.second.p.send ∧
      n'.second.p.retired = n.second.p.retired ∧
      n'.second.c.vproof = n.second.c.vproof ∧
      n'.second.c.send = n.second.c.send ∧
      n'.second.c.retired = n.second.c.retired := by
  intro n n'
  have e := nextNodes_dest pcall crypto codec ctx0 st tr q d c
      (.timeout t) hs hl hb hd
  simp only at e
  have hn' : n' = (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! :=
      rfl
  rw [e, Option.get!_some] at hn'
  have b1 : (transition1 crypto codec tr ctx0 (some q)).base = .local_ d
      (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).first
      (.timeout t) := by
        rw [transition1_local crypto codec tr ctx0 q d c _ hb]; rfl
  have b2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
      (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.pp
      (.timeout t) := by
        rw [transition2_local crypto codec tr ctx0 q d c _ hb]; rfl
  have b3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
      (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
      (.timeout t) := by
        rw [transition3_local crypto codec tr ctx0 q d c _ hb]; rfl
  have b4 : (transition4 crypto codec tr ctx0 (some q)).base = .local_ d
      (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.c
      (.timeout t) := by
        rw [transition4_local crypto codec tr ctx0 q d c _ hb]; rfl
  have h1 : ¬ _root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition1_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have h2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition2_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have h3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition3_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have h4 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition4_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have hl1 := (latchStep_children crypto codec st tr ctx0 q d c _ hl hb hd).1
  rw [hn', preprepare_nextNodeLocal_timeout _ _ _ _ _ _ _ _ _ h1 hl1 d _ t b1,
    vote_nextNodeActive_timeout _ _ _ _ _ _ _ _ _ _ h2 d _ t b2,
    vote_nextNodeActive_timeout _ _ _ _ _ _ _ _ _ _ h3 d _ t b3,
    vote_nextNodeActive_timeout _ _ _ _ _ _ _ _ _ _ h4 d _ t b4]
  have hok : (st.extra.second.pp.ctxok && ((st.extra.second.pp.ctxok &&
      decide (AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.pp
        (transition2 crypto codec tr ctx0 (some q))))
      || (transition2 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
    simp only [hs.2.2.2.2.1, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq];
        exact Or.inl hcs
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hok]
  rfl

theorem vote_nextExtra_basic {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private) :
    let ex' := AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep perturb send send' delivered' retiring latchbreak
      leaderHonest certok tr
    (ex.ctxok = true → ctxstep = true → ex'.ctxok = true) ∧
    (ex.broken = false → latchbreak = false → ex'.broken = false) ∧
    (retiring = true → ex'.deadline = none) ∧
    ex'.params = ex.params := by
  intro ex'
  have hex : ex' = AbstractRelayedVote.nextExtra certx stable time delay ex
      validContext ctxstep
      perturb send send' delivered' retiring latchbreak leaderHonest certok tr := rfl
  clear_value ex'
  subst hex
  unfold AbstractRelayedVote.nextExtra
  refine ⟨fun h1 h2 => by
      simp [h1, h2], fun h1 h2 => by simp [h1, h2], fun h1 => ?_, rfl⟩
  dsimp only
  simp only [h1, ↓reduceIte]
  split_ifs <;> rfl

theorem nextExtra_local_vote {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hl : LatchStep st tr)
    (hcs : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q))) :
    let ex' := nextExtra crypto codec ctx0 pcall st tr (some q) nodes'
    ex'.second.pp.ctxok = true ∧ ex'.second.pp.broken = false ∧
    ex'.second.p.broken = false ∧ ex'.second.c.broken = false ∧
    (RetiringStep st tr → ex'.second.pp.deadline = none) := by
  intro ex'
  have hex : ex' = _ :=
      nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd
  clear_value ex'
  subst hex
  obtain ⟨-, h2, h3, h4⟩ :=
      latchStep_children crypto codec st tr ctx0 q d c l hl h hd
  rw [← pNodeAt_local st tr d c l h hd] at h2
  rw [← pcNodeAt_local st tr d c l h hd] at h3
  rw [← cNodeAt_local st tr d c l h hd] at h4
  obtain ⟨-, hpb, hpcb, hcb, hpc, -⟩ := hs
  dsimp only
  refine ⟨(vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hpc
    (decide_eq_true hcs),
    (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1
      (by simpa using hpb) (by simpa using h2),
    (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1
      (by simpa using hpcb) (by simpa using h3),
    (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1
      (by simpa using hcb) (by simpa using h4),
    fun hr => (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1 ?_⟩
  exact decide_eq_true
      ((transition2_retiring crypto codec tr ctx0 q d c l st h).2 hr)

theorem nextExtra_local_vote_pc {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hcc : st.extra.second.p.ctxok)
    (hcs : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q))) :
    let ex' := nextExtra crypto codec ctx0 pcall st tr (some q) nodes'
    ex'.second.p.ctxok = true ∧
    (RetiringStep st tr → ex'.second.p.deadline = none) := by
  intro ex'
  have hex : ex' = _ :=
      nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd
  clear_value ex'
  subst hex
  dsimp only
  refine ⟨(vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hcc
    (decide_eq_true hcs),
    fun hr => (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1 ?_⟩
  exact decide_eq_true
      ((transition3_retiring crypto codec tr ctx0 q d c l st h).2 hr)

theorem nextExtra_local_vote_c {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hcc : st.extra.second.c.ctxok)
    (hcs : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q))) :
    let ex' := nextExtra crypto codec ctx0 pcall st tr (some q) nodes'
    ex'.second.c.ctxok = true ∧
    (RetiringStep st tr → ex'.second.c.deadline = none) := by
  intro ex'
  have hex : ex' = _ :=
      nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd
  clear_value ex'
  subst hex
  dsimp only
  refine ⟨(vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hcc
    (decide_eq_true hcs),
    fun hr => (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1 ?_⟩
  exact decide_eq_true
      ((transition4_retiring crypto codec tr ctx0 q d c l st h).2 hr)

theorem reachable_invar_nextNode_retiring {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h2 : Invar crypto codec st)
    (h3 : NodeInvar st id)
    (h4 : LatchStep st tr)
    (h5 : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False)
    (h6 : st.extra.second.pp.ctxok)
    (h7 :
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    NodeInvar st' id := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st'
  have hs : Sane st := h2
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h5; exact h5.elim
  rw [hb] at h5
  obtain ⟨rfl, hret, htime⟩ := h5
  have hrs :
      RetiringStep st tr := by unfold RetiringStep; rw [hb]; exact ⟨hret, htime⟩
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h7 d c l hb h1
  have hq := queryValidity_some crypto codec _ st tr.base (some q) h7
  obtain ⟨hpp1, hpp2, hp', hpc', hc'⟩ :=
    (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs h4 hb h1).1
      hrs
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr (some q)
    (nextNodes crypto codec ctx0 pcall st tr (some q)) := hE
  have hL : HotStuffRoundRestriction.leader st' =
      HotStuffRoundRestriction.leader st :=
      (leader_next pcall crypto codec ctx0 st tr (some q)).2.2.2.2.2
  have hlen := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  have hsome := nextNodes_isSome pcall crypto codec ctx0 st tr (some q)
  have hni := h3 h1
  set n := st.nodes[d]!.get! with hndef
  set n' :=
      (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! with hn'def
  have hstn : st'.nodes[d]!.get! = n' := by rw [hN]
  have ep : n'.second.pp.send = n.second.pp.send := by rw [hp']
  have epc : n'.second.p.send = n.second.p.send := by rw [hpc']
  have ec : n'.second.c.send = n.second.c.send := by rw [hc']
  have epr : n'.second.pp.retired =
      (n.second.pp.retired || n.second.pp.send.isSome) := by rw [hp']
  have epcr : n'.second.p.retired =
      (n.second.p.retired || n.second.p.send.isSome) := by rw [hpc']
  have ecr : n'.second.c.retired =
      (n.second.c.retired || n.second.c.send.isSome) := by rw [hc']
  have epv : n'.second.pp.vproof = none := by rw [hp']
  have epcv : n'.second.p.vproof = none := by rw [hpc']
  have ecv : n'.second.c.vproof = none := by rw [hc']
  have eprc : n'.second.pp.recv = none := by rw [hp']
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' =>
        (nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs h4 hq i
            ⟨hi, hn⟩).1 hs')
  have hlok : LeaderOkC st' → LeaderOkC st ∧
      st'.extra.first.send = st.extra.first.send := by
    intro ⟨hl1, hl2, hl3⟩
    rw [hL] at hl1 hl2 hl3
    have hl1' : HotStuffRoundRestriction.leader st < st.nodes.length := by
      rw [hN, hlen] at hl1; exact hl1
    have hl2' : st.nodes[HotStuffRoundRestriction.leader st]!.isSome := by
      rw [hN, hsome] at hl2; exact hl2
    obtain ⟨hx1, hx2⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb h1
    have hpe :
      st'.extra.first = (nextExtra crypto codec ctx0 pcall st tr (some q)
      (nextNodes crypto codec ctx0 pcall st tr (some q))).first := by rw [hE]
    by_cases hdl : d = HotStuffRoundRestriction.leader st
    · subst hdl
      rw [hN] at hl3
      change ¬ n'.first.retired = true at hl3
      rw [hpp2] at hl3
      simp only [decide_true, Bool.true_and, Bool.or_eq_true, not_or] at hl3
      obtain ⟨hl3a, hl3b⟩ := hl3
      have hnone : st.extra.first.send = none := by
        cases h : st.extra.first.send <;> simp_all
      refine ⟨⟨hl1', hl2', hl3a⟩, ?_⟩
      rw [hpe, (hx1
        ⟨(transition1_retiring crypto codec tr ctx0 q _ c l st hb).2 hrs,
        rfl⟩).1, hnone]
    · have hsame : st'.nodes[HotStuffRoundRestriction.leader st]! =
          st.nodes[HotStuffRoundRestriction.leader st]! := by
        rw [hN]
        exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr (some q) _
            (by rw [hb]; exact hdl)
      rw [hsame] at hl3
      exact ⟨⟨hl1', hl2', hl3⟩, by rw [hpe]; exact hx2 (Or.inl hdl)⟩
  have hret' : RetiredAt n' ↔ (n.first.retired ||
      (decide (d = HotStuffRoundRestriction.leader st) &&
      st.extra.first.send.isSome))
      = true ∨ (n.second.pp.retired || n.second.pp.send.isSome) = true ∨
        (n.second.p.retired || n.second.p.send.isSome) = true ∨
        (n.second.c.retired || n.second.c.send.isSome) = true := by
    unfold RetiredAt; rw [hpp2, epr, epcr, ecr]
  intro hid'
  dsimp only
  rw [hstn, hL]
  have hnp : n'.second.pp.send.isSome → RetiredAt n' :=
      fun h => hret'.2 (Or.inr (Or.inl (by rw [← ep, h, Bool.or_true])))
  have hnpc : n'.second.p.send.isSome → RetiredAt n' :=
      fun h => hret'.2 (Or.inr (Or.inr (Or.inl
        (by rw [← epc, h, Bool.or_true]))))
  refine ⟨by rw [epv, epcv],
    fun hn h => absurd (hnp h) hn,
    fun hn h => absurd (hnpc h) hn,
    fun _ => ⟨hpp1 ▸ rfl, by rw [epcv]; rfl, by rw [eprc]; rfl⟩,
    fun h => by rw [hpp1] at h; exact absurd h (by simp),
    fun h => by rw [hpp1] at h; exact absurd h (by simp),
    fun h => by rw [eprc] at h; exact absurd h (by simp),
    fun hn h => absurd (hnp h) hn, fun hn h => absurd (hnpc h) hn,
    fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  ·
    rw [epc] at h ⊢
    obtain ⟨h1', h2'⟩ := hni.2.2.2.2.2.2.2.2.2.1 h
    rw [hcps h1']
    exact ⟨h1', h2'⟩
  ·
    obtain ⟨hps, hlc⟩ := h
    obtain ⟨hlc', hpe⟩ := hlok hlc
    rw [hpe]
    exact hni.2.2.2.2.2.2.2.2.2.2.1 ⟨by rw [← ep]; exact hps, hlc'⟩
  · rw [hpp2] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, -⟩
    · exact hni.2.2.2.2.2.2.2.2.2.2.2.1 h
    · exact h
  · rw [epr] at h
    simp only [Bool.or_eq_true] at h
    rw [ep]
    rcases h with h | h
    · exact hni.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    · exact h
  · rw [epcr] at h
    simp only [Bool.or_eq_true] at h
    rw [epc]
    rcases h with h | h
    · exact hni.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    · exact h
  · rw [ecr] at h
    simp only [Bool.or_eq_true] at h
    rw [ec]
    rcases h with h | h
    · exact hni.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
    · exact h

theorem reachable_invar_nextNode {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (hinv : Invar crypto codec st)
    (h2 : NodeInvar st id)
    (hlatch : LatchStep st tr)
    (h3 : st.extra.second.pp.ctxok)
    (h4 :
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    NodeInvar st' id := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st'
  by_cases hret : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False
  · exact reachable_invar_nextNode_retiring pcall0 crypto cparams codec st tr qy
      id h1 hinv h2 hlatch hret h3 h4
  have hs : Sane st := hinv
  have hq := queryValidity_some crypto codec _ st tr.base qy h4
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  obtain ⟨-, -, -, -, hlen, hL⟩ := leader_next pcall crypto codec ctx0 st tr qy
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : leader st' = leader st := hL
  have hlok : LeaderOkC st' → LeaderOkC st ∧
      (st.extra.first.send.isSome →
        st'.extra.first.send = st.extra.first.send) :=
    leaderOkC_next pcall crypto codec ctx0 st tr qy hs hlatch hq
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr qy (fun i hi hn hs' =>
        (nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hlatch hq i
            ⟨hi, hn⟩).1 hs')
  obtain ⟨o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
    o16⟩ := h2 h1
  unfold NodeInvar
  dsimp only
  intro _
  rw [hL]
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      id with he | ⟨c, l, hb, hd, -, he⟩
  ·
    rw [← hN] at he
    rw [he]
    refine ⟨o2, o3, o4, o5, fun ⟨hr, hl⟩ => ?_, fun hr => ?_,
      fun hr => ?_, o9, o10, fun hc => ?_, fun ⟨hp, hl⟩ => ?_, o13, o14, o15,
      o16⟩
    · obtain ⟨hlc, hsnd⟩ := hlok hl
      have := o6 ⟨hr, hlc⟩
      rw [hsnd this]; exact this
    · have := o7 hr
      by_cases hs' : st'.extra.first.send.isSome
      · simp only [hs', ↓reduceIte]
      · simp only [hs', Bool.false_eq_true, ↓reduceIte]
        intro hl
        obtain ⟨hlc, hsnd⟩ := hlok hl
        have hs0 : ¬ st.extra.first.send.isSome :=
            fun h => hs' (by rw [hsnd h]; exact h)
        simp only [hs0, Bool.false_eq_true, ↓reduceIte] at this
        exact this hlc
    · obtain ⟨a, b⟩ := o8 hr
      rw [hcps a]; exact ⟨a, b⟩
    · obtain ⟨a, b⟩ := o11 hc
      rw [hcps a]; exact ⟨a, b⟩
    · obtain ⟨hlc, hsnd⟩ := hlok hl
      have := o12 ⟨hp, hlc⟩
      rw [hsnd this]; exact this
  ·
    obtain ⟨q, hq', hq1, hq2, hq3, hq4⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy id c l h4 hb h1
    subst hq'
    have hrs : ¬ RetiringStep st tr := fun h => hret (by
      rw [hb]; unfold RetiringStep at h; rw [hb] at h; exact ⟨rfl, h⟩)
    obtain ⟨hk2, hk3, hk4⟩ :=
        not_broken_children crypto codec st tr ctx0 q id c l hs hlatch hb h1
    obtain ⟨hl1, -, -, -⟩ :=
        latchStep_children crypto codec st tr ctx0 q id c l hlatch hb h1
    have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition2_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition3_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition4_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hcs2 :=
        (vote_contextStepOk_local pcall0 crypto cparams codec st tr q id c l h3
        hlatch h4 hb).1
    rw [pNodeAt_local st tr id c l hb h1] at hcs2
    have hok2 : (st.extra.second.pp.ctxok &&
        ((st.extra.second.pp.ctxok && decide (AbstractRelayedVote.ContextStepOk
          st.nodes[id]!.get!.second.pp
          (transition2 crypto codec tr ctx0 (some q)))) ||
        (transition2 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
      simp only [h3, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl hcs2
    have hrr :=
        (nextNodes_dest_retired pcall crypto codec ctx0 st tr q id c l hs
        hlatch hb h1).2.1 hrs
    have hTO : RetiredAt st.nodes[id]!.get! →
        (nextNodes crypto codec ctx0 pcall st tr (some q))[id]!.get!.first =
          st.nodes[id]!.get!.first ∧
        (nextNodes crypto codec ctx0 pcall st tr (some q))[id]!.get!.second.pp
          = st.nodes[id]!.get!.second.pp ∧
        (nextNodes crypto codec ctx0 pcall st tr
          (some q))[id]!.get!.second.p.vproof =
          st.nodes[id]!.get!.second.p.vproof ∧
        (nextNodes crypto codec ctx0 pcall st tr
          (some q))[id]!.get!.second.p.send =
          st.nodes[id]!.get!.second.p.send ∧
        (nextNodes crypto codec ctx0 pcall st tr
          (some q))[id]!.get!.second.c.vproof =
          st.nodes[id]!.get!.second.c.vproof ∧
        (nextNodes crypto codec ctx0 pcall st tr
          (some q))[id]!.get!.second.c.send =
          st.nodes[id]!.get!.second.c.send := by
      intro hr
      obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h1 hr hrs
      subst ht
      obtain ⟨e1, e2, e3, e4, -, e6, e7, -⟩ :=
        nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t hs
          hlatch hb h1 hrs hcs2
      exact ⟨e1, e2, e3, e4, e6, e7⟩
    have he' := he
    rw [he', Option.get!_some] at hrr hTO
    dsimp only at hrr hTO
    rw [← hN] at he
    rw [he]
    simp only [Option.get!_some]
    set node := st.nodes[id]!.get! with hnode
    set pp' := _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
      pcall.first st.extra.first
      (decide (LeaderOkC st)) (leader st) st.time
      (transition1 crypto codec tr ctx0 (some q)) node.first with hpp'
    set p' := AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
      (codecP codec)
      (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length st.time
      (transition2 crypto codec tr ctx0 (some q)) node.second.pp with hp'
    set pc' := AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
      (codecPC codec)
      (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length st.time
      (transition3 crypto codec tr ctx0 (some q)) node.second.p with hpc'
    set c' := AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
      (codecC codec)
      (computeCommitSend st.nodes) st.extra.second.c st.nodes.length st.time
      (transition4 crypto codec tr ctx0 (some q)) node.second.c with hc'
    obtain ⟨rpp, rp, rpc, rc⟩ := hrr
    have hretiff : RetiredAt (⟨pp', ⟨p', pc', c'⟩⟩ : Node) ↔
        RetiredAt node := by unfold RetiredAt; dsimp only; rw [rpp, rp, rpc, rc]
    have hpfresh : node.second.pp.send = none → p'.send.isSome →
        ¬ RetiredAt node := by
      intro h0 hs hr; rw [(hTO hr).2.1, h0] at hs; exact absurd hs (by simp)
    have hpcfresh0 : node.second.p.send = none → pc'.send.isSome →
        ¬ RetiredAt node := by
      intro h0 hs hr; rw [(hTO hr).2.2.2.1, h0] at hs; exact absurd hs (by simp)
    have hpcfresh : node.second.p.send = none → pc'.send.isSome →
        ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
            .message msg sigs ∧
          (AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
            (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
            st.extra.second.pp.priv (computePrepareSend st.nodes)
            st.nodes.length node.second.pp id msg sigs ∨
          AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
            (RelayedVoteAPI.checkViewProof c.unseal_)
            (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
            st.extra.second.pp.priv (computePrepareSend st.nodes)
            st.nodes.length node.second.pp id msg sigs) ∧
          pc'.send = some (computePrepareSend st.nodes).get! := by
      intro h0 hs
      have hnr0 := hpcfresh0 h0 hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨msg, sigs, he', hacc, hvv, -⟩ :=
        precommit_sendFresh_dest pcall0 crypto codec ctx0 st tr q
        id c l hb h3 hk3 hnr3 (fun h => hnr0 (Or.inr (Or.inl h))) hq2 v h0 hv
      exact ⟨msg, sigs, he', hacc, by rw [hv, hvv]⟩
    have c6 : pp'.recv.isSome ∧ LeaderOkC st' →
        st'.extra.first.send.isSome := by
      rintro ⟨hr, hl⟩
      obtain ⟨hlc, hsnd⟩ := hlok hl
      rcases preprepare_nextNodeLocal_cases crypto (codecPP codec) pcall.first
          st.extra.first _ _ _
          (transition1 crypto codec tr ctx0 (some q)) node.first hnr1 hl1 with
        hk | ⟨_, _, _, _, _, _, _, _, hacc, _⟩
      · rw [hpp', hk] at hr
        have := o6 ⟨hr, hlc⟩
        rw [hsnd this]; exact this
      · have := (hacc.2.2.2.2.2 (decide_eq_true hlc)).1
        rw [hsnd this]; exact this
    have c8 : p'.recv.isSome → (computePrepareSend st'.nodes).isSome ∧
        (computePrepareSend st'.nodes).get! = p'.recv.get!.2 := by
      intro hr
      rcases vote_nextNodeLocal_recv_cases pcall.second.pp crypto (codecP codec)
          (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
          st.time (transition2 crypto codec tr ctx0 (some q)) node.second.pp
            hk2 hnr2 h3 hcs2 with
        hk | ⟨-, hps, cert, hk⟩
      · rw [hp', hk] at hr ⊢
        obtain ⟨a, b⟩ := o8 hr
        rw [hcps a]; exact ⟨a, b⟩
      · rw [hp', hk, hcps hps]; exact ⟨hps, rfl⟩
    have c9 : ¬ RetiredAt node → p'.send.isSome →
        pp'.recv.isSome ∧ p'.send.get! = pp'.recv.get!.1 := by
      intro hnr0 hs
      by_cases h0 : node.second.pp.send.isSome
      · rw [hp', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk2 h0]
        obtain ⟨a, b⟩ := o9 hnr0 h0
        rw [hpp', preprepare_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ a hnr1 hl1]
        exact ⟨a, b⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨d', ctx2, pf, hb2, hi⟩ :=
          vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hk2 hnr2 v
          (by simpa using h0) hv
        rw [transition2_local crypto codec tr ctx0 q id c l hb] at hb2
        obtain ⟨l1, hl1', -⟩ := sumLockstep2_local codec id
          (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
        obtain ⟨l2, hl2, -⟩ :=
          lockstep1_local (AbstractProtocol2Sum.codec2 codec) id _ l1
        rw [hl1', hl2] at hb2
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb2
        obtain ⟨-, rfl, -⟩ := hb2
        obtain ⟨hps, hvv, -⟩ := prepareInterruptHelper_send_full q c _ v pf hi
        obtain ⟨msg, sigs, m, he', hm, hu, hget⟩ :=
            pp_send_spec pcall0 crypto codec st tr q id c hq1 hps
        have hacc :=
            ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp
            hps).2.2
        rw [he'] at hacc
        cases l with
        | message cr src lmsg ps =>
          have he'' := he'
          rw [hb] at he''
          simp only [EnumeratedNetwork.transitionEvent,
              Runtime.Event.message.injEq]
              at he''
          obtain ⟨rfl, rfl⟩ := he''
          have htr1 := transition1_local crypto codec tr ctx0 q id c _ hb
          rw [(lockstep_preprepare codec id _ cr src lmsg ps m hm).1] at htr1
          have hacc' := hacc
          rw [leaderok_state1] at hacc'
          have hrec :=
            preprepare_nextNodeLocal_accept crypto (codecPP codec) pcall.first
            st.extra.first _ (leader st) st.time
            (transition1 crypto codec tr ctx0 (some q)) node.first id _ cr src
              lmsg ps (by rw [htr1])
            (by simp only [AbstractProtocol2Sum.state1, nodes1_get]
                 at hacc'; exact hacc') hnr1 hl1
          rw [hpp', hrec, hv, hvv, hget]
          exact ⟨rfl, rfl⟩
        | _ =>
          rw [hb] at he'
          simp [EnumeratedNetwork.transitionEvent] at he'
    have c10 : ¬ RetiredAt node → pc'.send.isSome →
        p'.recv.isSome ∧ pc'.send.get! = p'.recv.get!.2 := by
      intro hnr0 hs
      by_cases h0 : node.second.p.send.isSome
      · rw [hpc', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk3 h0]
        obtain ⟨a, b⟩ := o10 hnr0 h0
        rcases vote_nextNodeLocal_recv_cases pcall.second.pp crypto
            (codecP codec)
            (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q)) node.second.pp
              hk2 hnr2 h3 hcs2 with
          hk | ⟨hk0, -, -⟩
        · rw [hp', hk]; exact ⟨a, b⟩
        · rw [hk0] at a; simp at a
      · obtain ⟨msg, sigs, he', hacc, hcv⟩ := hpcfresh (by simpa using h0) hs
        obtain ⟨cert, hrec⟩ :=
          prepare_receive_dest pcall0 crypto codec ctx0 st tr q id c l hb h3
          hk2 hnr2 hq2 msg sigs he' hacc
        rw [hp', hrec, hcv]
        exact ⟨rfl, rfl⟩
    have c2 : p'.vproof = pc'.vproof := by
      by_cases hr : RetiredAt node
      · obtain ⟨-, e2, e3, -⟩ := hTO hr
        show p'.vproof = pc'.vproof
        rw [e2, e3]; exact o2
      by_cases hv : node.second.pp.vproof.isSome
      · rw [hp', hpc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _
          _ _ hk2 hnr2 hv,
          vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk3 hnr3
            (by rw [← o2]; exact hv)]
        exact o2
      · have h0pp : node.second.pp.vproof = none := by simpa using hv
        have h0p : node.second.p.vproof = none := by rw [← o2]; exact h0pp
        have hps0 : node.second.pp.send = none := by
          cases hx : node.second.pp.send with
          | none => rfl
          | some _ => have := o3 hr (by simp [hx]); exact absurd this hv
        have hpcs0 : node.second.p.send = none := by
          cases hx : node.second.p.send with
          | none => rfl
          | some _ =>
            have := o4 hr (by simp [hx]); rw [h0p] at this; exact absurd this
              (by simp)
        exact v_proof_sync_dest_p pcall0 crypto codec ctx0 st tr q id c l hb h3
          h1 hq1 hq2 hq3 hq4 h0pp h0p hps0 hpcs0
          (fun h => hr (Or.inr (Or.inl h))) hk2 hnr2 hk3 hnr3
    refine ⟨c2, fun hnr hs => ?_, fun hnr hs => ?_, fun hr => ?_, c6,
      fun hr => ?_, c8, fun hnr => c9 (fun h => hnr (hretiff.2 h)), fun hnr =>
        c10 (fun h => hnr (hretiff.2 h)),
      fun hc => ?_, fun ⟨hp, hl⟩ => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_⟩
    ·
      have hnr0 : ¬ RetiredAt node := fun h => hnr (hretiff.2 h)
      by_cases h0 : node.second.pp.send.isSome
      · have hv := o3 hnr0 h0
        rw [hp', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk2 hnr2 hv]
        exact hv
      · exact vote_nextNodeLocal_send_fresh_vproof _ _ _ _ _ _ _ _
          _ hk2 hnr2 hcs2 (by simpa using h0) hs
    ·
      have hnr0 : ¬ RetiredAt node := fun h => hnr (hretiff.2 h)
      by_cases h0 : node.second.p.send.isSome
      · have hv := o4 hnr0 h0
        rw [hpc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk3 hnr3 hv]
        exact hv
      · show pc'.vproof.isSome
        rw [← c2]
        obtain ⟨msg, sigs, -, hacc, -⟩ := hpcfresh (by simpa using h0) hs
        have hr0 : node.second.pp.recv = none := by
          rcases hacc with hacc | hacc
          · simpa using hacc.2.2.2.1
          · simpa using hacc.2.2.1
        exact vote_nextNodeLocal_recv_fresh_vproof _ _ _ _ _ _ _ _ _ hk2 hnr2
          hok2 hr0 (c10 hnr0 hs).1
    ·
      have hr0 := hretiff.1 hr
      obtain ⟨e1, e2, e3, -⟩ := hTO hr0
      show pp'.recv.isNone ∧ pc'.vproof.isNone ∧ p'.recv.isNone
      rw [e1, e2, e3]; exact o5 hr0
    ·
      by_cases hs' : st'.extra.first.send.isSome
      · simp only [hs', ↓reduceIte]
      · simp only [hs', Bool.false_eq_true, ↓reduceIte]
        intro hl
        obtain ⟨hlc, hsnd⟩ := hlok hl
        have hs0 : ¬ st.extra.first.send.isSome :=
            fun h => hs' (by rw [hsnd h]; exact h)
        rcases preprepare_nextNodeLocal_cases crypto (codecPP codec)
            pcall.first st.extra.first _ _ _
            (transition1 crypto codec tr ctx0 (some q)) node.first hnr1 hl1 with
          hk | ⟨_, _, _, _, _, _, _, _, hacc, _⟩
        · rw [hpp', hk] at hr
          have := o7 hr
          simp only [hs0, Bool.false_eq_true, ↓reduceIte] at this
          exact this hlc
        · exact hs0 (hacc.2.2.2.2.2 (decide_eq_true hlc)).1
    ·
      by_cases h0 : node.second.p.send.isSome
      · have hcs : pc'.send = node.second.p.send :=
            vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk3 h0
        obtain ⟨a, b⟩ := o11 h0
        rw [hcps a, hcs]; exact ⟨a, b⟩
      · have hnr0 := hpcfresh0 (by simpa using h0) hc
        obtain ⟨a10, b10⟩ := c10 hnr0 hc
        obtain ⟨a8, b8⟩ := c8 a10
        exact ⟨a8, by rw [b10, b8]⟩
    ·
      obtain ⟨hlc, hsnd⟩ := hlok hl
      by_cases h0 : node.second.pp.send.isSome
      · have := o12 ⟨h0, hlc⟩
        rw [hsnd this]; exact this
      · have hnr0 := hpfresh (by simpa using h0) hp
        exact c6 ⟨(c9 hnr0 hp).1, hl⟩
    ·
      have h' : node.first.retired = true := by rw [← rpp]; exact h
      exact o13 h'
    ·
      have h' : node.second.pp.retired = true := by rw [← rp]; exact h
      have := o14 h'
      show p'.send.isSome
      rw [hp', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk2 this]; exact this
    ·
      have h' : node.second.p.retired = true := by rw [← rpc]; exact h
      have := o15 h'
      show pc'.send.isSome
      rw [hpc', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk3 this]; exact this
    ·
      have h' : node.second.c.retired = true := by rw [← rc]; exact h
      have := o16 h'
      show c'.send.isSome
      rw [hc', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk4 this]; exact this

theorem reachable_invar_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    Invar crypto codec st' := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st'
  have hinv := h1
  have hs : Sane st := h1
  obtain ⟨hni, hpb, hpcb, hcb, hpctx, hv1, hv2, hv3, hl1, hl2, hl3, hppl, hppd,
      hlr, hppdl, hsm, hpdl, hpdel, hppdel⟩ := h1
  obtain ⟨hN, hE, hD⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
    (nextNodes crypto codec ctx0 pcall st tr qy) := hE
  replace hD : st'.delay = st.delay := hD
  obtain ⟨hppP, hpP, hpcP, hcP, hlen, hL⟩ :=
      leader_next pcall crypto codec ctx0 st tr qy
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : HotStuffRoundRestriction.leader st' =
      HotStuffRoundRestriction.leader st := hL
  have hvalid : ∀ i, (i < st'.nodes.length ∧ st'.nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen, hN, nextNodes_isSome]
  have hq := queryValidity_some crypto codec _ st tr.base qy h2
  have hni' : NodesInvar st' := by
    intro id
    by_cases hid : id < st.nodes.length ∧ st.nodes[id]!.isSome
    · exact reachable_invar_nextNode pcall0 crypto cparams codec st tr qy id hid
        hinv (hni id) hlatch hpctx h2
    · intro hid'; exact absurd ((hvalid id).mp hid') hid
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨ht, hst⟩ := next_global_time pcall crypto codec ctx0 st tr qy g hb
    have hn0 : nextNodes crypto codec ctx0 pcall st tr qy = st.nodes := by
      unfold nextNodes; rw [hb]
    have he0 : nextExtra crypto codec ctx0 pcall st tr qy
        (nextNodes crypto codec ctx0 pcall st tr qy) = st.extra := by
      unfold nextExtra; rw [hb]
    exact invar_frame crypto codec st st' hinv (hN.trans hn0)
        (hE.trans he0) hD ht hst
  obtain ⟨ht, hst⟩ := next_local_time pcall crypto codec ctx0 st tr qy d c l hb
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · have hq :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
    subst hq
    have hn0 :=
        nextNodes_noop pcall crypto codec ctx0 st tr none (by rw [hb]; exact hd)
    have he0 := nextExtra_noop pcall crypto codec ctx0 st tr none
      (nextNodes crypto codec ctx0 pcall st tr none) (by simp)
    exact invar_frame crypto codec st st' hinv (hN.trans hn0)
      (hE.trans he0) hD (Or.inl ht) (Or.inl hst)
  obtain ⟨q, hq', _⟩ :=
      (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).1 hd
  subst hq'
  have hcs :=
    (vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
    hpctx hlatch h2 hb).1
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs hlatch hq
  obtain ⟨hdr, hdnr, -, -, -⟩ :=
    nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs hlatch hb hd
  obtain ⟨e1, e2, e2', e3, e4⟩ :=
    nextExtra_local_vote pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hs hlatch hcs
  obtain ⟨x1, x2⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at e1 e2 e2' e3 e4 x1 x2
  have hsm' := seqHonest_next pcall crypto codec ctx0 st tr (some q)
  replace hsm' : AbstractHotStuffRound.seqHonest st'.nodes =
    AbstractHotStuffRound.seqHonest st.nodes := hsm'
  replace hppP : st'.extra.first.params = st.extra.first.params := hppP
  replace hpP : st'.extra.second.pp.params = st.extra.second.pp.params := hpP
  replace hpcP : st'.extra.second.p.params = st.extra.second.p.params := hpcP
  replace hcP : st'.extra.second.c.params = st.extra.second.c.params := hcP
  replace ht : st'.time = st.time := ht
  replace hst : st'.stable = st.stable := hst
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' => (F i ⟨hi, hn⟩).1 hs')
  have hLRiff : _root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr :=
        transition1_retiring crypto codec tr ctx0 q d c l st hb
  have hppx : ¬ (RetiringStep st tr ∧ d = HotStuffRoundRestriction.leader st) →
      (st.extra.first.send.isSome → st'.extra.first.send =
          st.extra.first.send) ∧
      (st'.extra.first.send.isSome → st.extra.first.send.isSome ∨
        (HotStuffRoundRestriction.leader st < st.nodes.length ∧
            st.nodes[HotStuffRoundRestriction.leader st]!.isSome)) ∧
      (st'.extra.first.deadline.isSome →
        st.stable = true ∧ ¬ AllPreprepareDelivered st'.nodes ∧
        (st'.extra.first.deadline = st.extra.first.deadline ∨
          (st.time ≤ st'.extra.first.deadline.get! + 1 ∧
            st'.extra.first.deadline.get! ≤ st.time + st.delay))) ∧
      (st'.extra.first.send.isNone → st.extra.first.deadline.isNone →
          st'.extra.first.deadline.isNone) := by
    intro hLR
    obtain ⟨a1, a2, a3, a4, -⟩ :=
      nextExtra_local_pp pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
      (fun ⟨h1', h2'⟩ => hLR ⟨hLRiff.1 h1', h2'⟩)
    rw [← hE] at a1 a2 a3 a4
    rw [← hN] at a3
    exact ⟨a1, a2, a3, a4⟩
  have hppx' : RetiringStep st tr ∧ d = HotStuffRoundRestriction.leader st →
      st'.extra.first.send = none ∧ st'.extra.first.deadline = none :=
    fun ⟨h1', h2'⟩ => x1 ⟨hLRiff.2 h1', h2'⟩
  have hLnode : ∀ L, L < st.nodes.length ∧ st.nodes[L]!.isSome → L ≠ d →
      st'.nodes[L]! = st.nodes[L]! := fun L _ hne => by
    rw [hN]; exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr (some q)
        L (by rw [hb]; exact fun h => hne h.symm)
  have hlv := hvalid (HotStuffRoundRestriction.leader st)
  have hun : ∀ v, UnanimousPrepare st.nodes v →
      UnanimousPrepare st'.nodes v := by
    intro v hu i hi
    have hi' := (hvalid i).mp hi
    obtain ⟨h1', h2'⟩ := hu i hi'
    rw [hN, (F i hi').1 h1']
    exact ⟨h1', h2'⟩
  unfold Invar Sane
  dsimp only
  rw [hL, hlv, hppP, hpP, hpcP, hcP, hsm', hlen, hD, ht, hst]
  refine ⟨hni', by rw [e2]; simp, by rw [e2']; simp, by rw [e3]; simp, e1,
    hv1, hv2, hv3, hl1, hl2, hl3, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, hsm, fun h => ?_, fun h => ?_, fun h => ?_⟩
  ·
    by_cases hLR : RetiringStep st tr ∧ d = HotStuffRoundRestriction.leader st
    · rw [(hppx' hLR).1] at h; simp at h
    obtain ⟨a1, a2, -, -⟩ := hppx hLR
    have hhon : HotStuffRoundRestriction.leader st < st.nodes.length ∧
        st.nodes[HotStuffRoundRestriction.leader st]!.isSome := by
      rcases a2 h with h' | h'
      · exact ⟨(hppl h').1, (hppl h').2.1⟩
      · exact h'
    have hpr : RetiredAt st'.nodes[HotStuffRoundRestriction.leader st]!.get! ↔
        RetiredAt st.nodes[HotStuffRoundRestriction.leader st]!.get! := by
      by_cases hdl : d = HotStuffRoundRestriction.leader st
      · subst hdl
        have hrs : ¬ RetiringStep st tr := fun h' => hLR ⟨h', rfl⟩
        have := (F (HotStuffRoundRestriction.leader st) hd).2.2.2.2 hrs
        rw [← hN] at this
        exact this
      · rw [hLnode _ hhon (fun h' => hdl h'.symm)]
    refine
        ⟨by rw [hL, hlen]; exact hhon.1, by
             rw [hL, hN, nextNodes_isSome]; exact hhon.2, ?_⟩
    rw [hL, hpr]
    by_cases hs0 : st.extra.first.send.isSome
    · exact (hppl hs0).2.2
    ·
      intro hret
      have hdl : d = HotStuffRoundRestriction.leader st := by
        by_contra hne
        exact hs0 (by rw [← x2 (Or.inl hne)]; exact h)
      subst hdl
      have hrs : ¬ RetiringStep st tr := fun h' => hLR ⟨h', rfl⟩
      obtain ⟨t, ht'⟩ :=
        retired_timeout st tr (HotStuffRoundRestriction.leader st)
        c l hlatch hb hd hret hrs
      exact hs0 (by rw [← x2 (Or.inr ⟨⟨t, ht'⟩, hrs⟩)]; exact h)
  ·
    obtain ⟨hn, hl⟩ := h
    by_cases hLR : RetiringStep st tr ∧ d = HotStuffRoundRestriction.leader st
    · rw [(hppx' hLR).2]; rfl
    obtain ⟨a1, -, -, a4⟩ := hppx hLR
    have hold : st.extra.first.send.isNone := by
      cases hs0 : st.extra.first.send with
      | none => rfl
      | some _ => rw [a1 (by simp [hs0]), hs0] at hn; simp at hn
    exact a4 hn (hppd ⟨hold, hl⟩)
  ·
    obtain ⟨hl1, hl2, hr'⟩ := h
    replace hl2 : st.nodes[HotStuffRoundRestriction.leader st]!.isSome := by
      rw [hN, nextNodes_isSome] at hl2; exact hl2
    have hhon : HotStuffRoundRestriction.leader st < st.nodes.length ∧
        st.nodes[HotStuffRoundRestriction.leader st]!.isSome := ⟨hl1, hl2⟩
    by_cases hdl : d = HotStuffRoundRestriction.leader st
    · subst hdl
      by_cases hrs : RetiringStep st tr
      · obtain ⟨-, hpp2, hp', hpc', hc'⟩ := hdr hrs
        have e : st'.nodes[HotStuffRoundRestriction.leader
            st]!.get!.first.retired =
            (st.nodes[HotStuffRoundRestriction.leader
                st]!.get!.first.retired || (decide
                (HotStuffRoundRestriction.leader st =
                HotStuffRoundRestriction.leader st) &&
                st.extra.first.send.isSome)) := by
          rw [hN]; exact hpp2
        have ec : st'.nodes[HotStuffRoundRestriction.leader
            st]!.get!.second.c.retired =
            (st.nodes[HotStuffRoundRestriction.leader
                st]!.get!.second.c.retired ||
              st.nodes[HotStuffRoundRestriction.leader
                st]!.get!.second.c.send.isSome) := by
          rw [hN, hc']
        rw [e, ec]
        by_cases hr0 :
            RetiredAt st.nodes[HotStuffRoundRestriction.leader st]!.get!
        · rcases hlr ⟨hl1, hl2, hr0⟩ with h' | h'
          · exact Or.inl (by rw [h']; rfl)
          · exact Or.inr (by rw [h']; rfl)
        ·
          have hlc : LeaderOkC st := ⟨hl1, hl2, fun h' => hr0 (Or.inl h')⟩
          by_cases hsend : st.extra.first.send.isSome
          · left; rw [hsend]; simp
          by_cases hcs : st.nodes[HotStuffRoundRestriction.leader
              st]!.get!.second.c.send.isSome
          · right; rw [hcs]; simp
          exfalso
          have hr'' : RetiredAt ((nextNodes crypto codec ctx0 pcall st tr
              (some q))[HotStuffRoundRestriction.leader st]!.get!) := by
            rw [← hN]; exact hr'
          unfold RetiredAt at hr'' hr0
          rw [hpp2, hp', hpc', hc'] at hr''
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              not_or] at hr'' hr0
          obtain ⟨n1, n2, n3, n4⟩ := hr0
          have hni0 := hni (HotStuffRoundRestriction.leader st) hd
          rcases hr'' with (h' | ⟨-, h'⟩) | (h' | h') | (h' | h') | (h' | h')
          · exact n1 h'
          · exact hsend h'
          · exact n2 h'
          · exact hsend (hni0.2.2.2.2.2.2.2.2.2.2.1 ⟨h', hlc⟩)
          · exact n3 h'
          ·
            obtain ⟨hps, -⟩ := hni0.2.2.2.2.2.2.2.2.2.1 h'
            obtain ⟨k, hk, hkn, hks⟩ :=
                computePrepareSend_isSome_node st.nodes hps
            have hkp : st.nodes[k]!.get!.second.pp.send.isSome := by
              rw [hks]; exact hps
            exact hsend ((hni k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.2.1 ⟨hkp, hlc⟩)
          · exact n4 h'
          · exact hcs h'
      · obtain ⟨e1, -, -, e4⟩ := hdnr hrs
        rw [show st'.nodes[HotStuffRoundRestriction.leader
              st]!.get!.first.retired =
              st.nodes[HotStuffRoundRestriction.leader
              st]!.get!.first.retired by rw [hN]; exact e1,
          show st'.nodes[HotStuffRoundRestriction.leader
              st]!.get!.second.c.retired =
              st.nodes[HotStuffRoundRestriction.leader
              st]!.get!.second.c.retired by rw [hN]; exact e4]
        have hr0 : RetiredAt
            st.nodes[HotStuffRoundRestriction.leader st]!.get! := by
          have := (F (HotStuffRoundRestriction.leader st) hd).2.2.2.2 hrs
          rw [← hN] at this
          exact this.1 hr'
        exact hlr ⟨hl1, hl2, hr0⟩
    · rw [hLnode _ hhon (fun h' => hdl h'.symm)] at hr' ⊢
      exact hlr ⟨hl1, hl2, hr'⟩
  ·
    by_cases hLR : RetiringStep st tr ∧ d = HotStuffRoundRestriction.leader st
    · rw [(hppx' hLR).2] at h; simp at h
    obtain ⟨-, -, a3, -⟩ := hppx hLR
    obtain ⟨e1', e2', e3'⟩ := a3 h
    rcases e3' with e3' | e3'
    · rw [e3'] at h ⊢
      obtain ⟨f1, f2, -, -⟩ := hppdl h
      exact ⟨f1, f2, e1', e2'⟩
    · exact ⟨e3'.1, e3'.2, e1', e2'⟩
  ·
    by_cases hrs : RetiringStep st tr
    ·
      rw [e4 hrs] at h; simp at h
    · have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
          (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨-, -, b3, -⟩ := nextExtra_local_p pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb
          hd hpctx hcs hnr2
      rw [← hE, ← hN] at b3
      obtain ⟨g1, g2r, g3⟩ := b3 h
      refine ⟨?_, ?_, Or.inl ⟨g1, g2r⟩⟩
      · rcases g3 with ⟨f1, f2⟩ | ⟨f1, -⟩
        · rw [f2]; exact (hpdl f1).1
        · unfold Time at *; omega
      · rcases g3 with ⟨f1, f2⟩ | ⟨-, f2 | ⟨f3, f4⟩⟩
        · rw [f2]; exact (hpdl f1).2.1
        · exact f2
        · have := (hpdl f3).2.1; unfold Time at *; omega
  ·
    by_cases hrs : RetiringStep st tr
    · exfalso
      have := h d ((hvalid d).mpr hd)
      rw [hN, (hdr hrs).2.2.1] at this
      simp at this
    · have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
          (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨-, b2, -, -⟩ := nextExtra_local_p pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb
          hd hpctx hcs hnr2
      rw [← hE, ← hN] at b2
      simp [b2 h]
  ·
    by_cases hLR : RetiringStep st tr ∧ d = HotStuffRoundRestriction.leader st
    · rw [(hppx' hLR).2]; rfl
    obtain ⟨-, -, a3, -⟩ := hppx hLR
    cases hdl : st'.extra.first.deadline with
    | none => rfl
    | some _ => exact absurd h (a3 (by simp [hdl])).2.1

theorem nodesPrepareSends_unique (nodes : List (Option Node)) (j : NodeID)
    (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractHotStuffRound.seqHonest nodes))
      (nodesPrepareSends nodes))[j]!)
    (h3 : (nodesPrepareSends nodes)[j]!.isSome) :
    computePrepareSend nodes = (nodesPrepareSends nodes)[j]! :=
  sends_unique_by (·.second.pp.send) nodes j h1 h2 h3

theorem sends_durable {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 : LatchStep st tr) (h3 :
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length → st'.nodes[id]!.isSome =
        st.nodes[id]!.isSome) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.second.pp.send.isSome →
        st'.nodes[id]!.get!.second.pp.send =
          st.nodes[id]!.get!.second.pp.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.second.p.send.isSome →
        st'.nodes[id]!.get!.second.p.send = st.nodes[id]!.get!.second.p.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.second.c.send.isSome →
        st'.nodes[id]!.get!.second.c.send = st.nodes[id]!.get!.second.c.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      RetiredAt st.nodes[id]!.get! → RetiredAt st'.nodes[id]!.get!) ∧
    (¬ (match tr.base with
        | .local_ _ ctx l =>
          ctx.retire () = true ∧
              (match l with | .timeout t => t ≤ st.time | _ => True)
        | .global _ => False) →
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome →
        (RetiredAt st'.nodes[id]!.get! ↔ RetiredAt st.nodes[id]!.get!)) ∧
    (SomeRetired st.nodes → SomeRetired st'.nodes) ∧
    (¬ (match tr.base with
        | .local_ _ ctx l =>
          ctx.retire () = true ∧
              (match l with | .timeout t => t ≤ st.time | _ => True)
        | .global _ => False) →
      (SomeRetired st'.nodes ↔ SomeRetired st.nodes)) := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st'
  have hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q := fun d c l hb hd =>
    let ⟨q, hq, _⟩ :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h3).1 hd
    ⟨q, hq⟩
  exact sends_durable_core pcall crypto codec ctx0 st tr qy h1 h2 hq

theorem computePrepareSend_monotonic {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 : LatchStep st tr) (h3 :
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

    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    (computePrepareSend st.nodes).isSome →
      computePrepareSend st.nodes = computePrepareSend st'.nodes := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' h
  have hq := queryValidity_some crypto codec _ st tr.base qy h3
  exact (computePrepareSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs =>
      (nextNodes_node_facts pcall crypto codec ctx0 st tr qy h1 h2 hq i
          ⟨hi, hn⟩).1 hs) h).symm

theorem computeSendBy_set (f : Node → Option ViewValue)
    (nodes nodes' : List (Option Node)) (id : Nat)
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i ≠ id → nodes'[i]! = nodes[i]!)
    (h4 : computeSendBy f nodes = none)
    (h5 : id < nodes.length) (h6 : nodes[id]!.isSome)
    (h7 : f nodes[id]!.get! = none) (h8 : (computeSendBy f nodes').isSome) :
    computeSendBy f nodes' = f nodes'[id]!.get! := by
  have hhon : AbstractHotStuffRound.seqHonest nodes' =
      AbstractHotStuffRound.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractHotStuffRound.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractHotStuffRound.seqHonest,
            EnumeratedNetwork.honestNodes] using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractHotStuffRound.seqHonest,
          EnumeratedNetwork.honestNodes] using this
  set honest :=
      Partition.count (AbstractHotStuffRound.seqHonest nodes) with hhonest
  set sends := nodesSendsBy f nodes with hsends
  set sends' := nodesSendsBy f nodes' with hsends'
  have hlen : sends.length = nodes.length := nodesSendsBy_length f nodes
  have hlen' : sends'.length = nodes.length :=
      (nodesSendsBy_length f nodes').trans h1
  have hsame : ∀ i, i ≠ id → sends'[i]! = sends[i]! := by
    intro i hi
    by_cases hil : i < nodes.length
    · rw [hsends', hsends, nodesSendsBy_at f nodes' i (by omega),
        nodesSendsBy_at f nodes i hil, h3 i hi]
    · rw [getElem!_neg sends' i (by omega), getElem!_neg sends i (by omega)]
  set hm' := SpecLibrary.honestMajorities honest sends' with hhm'
  set k := SeqUtil.find hm' with hk
  have hcs' : computeSendBy f nodes' =
      if k < nodes'.length ∧
        nodes'[k]!.isSome then f nodes'[k]!.get! else none := by
    simp only [computeSendBy, hhon, ← hhonest, ← hsends', ← hhm', ← hk]
  rw [hcs'] at h8 ⊢
  split at h8
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have hkl : k < nodes.length := by rw [← h1]; exact hcond.1
    by_contra hne
    have hki : k ≠ id := by rintro rfl; exact hne rfl
    have hsk' : sends'[k]! = f nodes'[k]!.get! := by
      rw [hsends', nodesSendsBy_at f nodes' k hcond.1]; simp
          only [hcond.2, ↓reduceIte]
    have hmlen : hm'.length =
        nodes.length := by simp [hhm', SpecLibrary.honestMajorities, hlen']
    have hmk : hm'[k]! = true := by
      rw [getElem!_pos hm' k (by omega)]; exact
          (SeqUtil.find_spec hm').2 (by omega)
    have hmaj' := (honestMajorities_unpack _ sends' k (by omega) hmk).2
    have hsub : Partition.sub_ (SpecLibrary.seqMatch sends' sends'[k]!)
        (SpecLibrary.seqMatch sends sends[k]!) = true := by
      rw [Partition.sub_iff]
      refine ⟨by simp [SpecLibrary.seqMatch, hlen, hlen'], fun i h h' hi => ?_⟩
      have hil :
          i < nodes.length := by simpa [SpecLibrary.seqMatch, hlen'] using h
      simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, Fin.getElem_fin,
        decide_eq_true_eq] at hi ⊢
      rw [← getElem!_pos sends' i (by omega)] at hi
      rw [← getElem!_pos sends i (by omega), ← hsame k hki]
      have hii : i ≠ id := by
        rintro rfl
        apply hne
        rw [hsk'] at hi
        rw [hsends', nodesSendsBy_at f nodes' i (by omega), h2 i hil] at hi
        simp only [h6, ↓reduceIte] at hi
        exact hi.symm
      rw [← hsame i hii]; exact hi
    have hmaj : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[k]!)) = true := by
      have hle := Partition.less_eq _ _ hsub
      simp only [Quorum.majority, decide_eq_true_eq] at hmaj' ⊢
      omega
    have hsk : sends[k]!.isSome := by rw [← hsame k hki, hsk']; exact h8
    have hm : (SpecLibrary.honestMajorities honest sends)[k]! = true :=
      honestMajorities_pack _ _ k (by omega) hsk hmaj
    have := sends_unique_by f nodes k hkl hm hsk
    rw [h4] at this
    rw [← this] at hsk
    simp at hsk
  · simp at h8

theorem set_prepare_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : (computePrepareSend st.nodes).isNone)
    (h2 : id < st.nodes.length)
    (h3 : st.nodes[id]!.isSome)
    (h4 : st.nodes[id]!.get!.second.pp.send.isNone)
    (h5 :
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
      st'.nodes[id]!.get!.second.pp.send.isSome ∧
      (computePrepareSend st'.nodes).isSome) :
    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    computePrepareSend st'.nodes = st'.nodes[id]!.get!.second.pp.send := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st'
  obtain ⟨h5a, h5b⟩ := h5
  have hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy :=
    (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  rw [hN] at h5a h5b ⊢
  rw [computePrepareSend_by] at h1 h5b ⊢
  have hdest :
      match tr.base with | .local_ d _ _ => d = id | .global _ => False := by
    by_contra hc
    have := nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id (by
      rcases hb : tr.base with g | ⟨d, c, l⟩
      · trivial
      · rw [hb] at hc; exact hc)
    rw [this] at h5a
    cases hs : st.nodes[id]!.get!.second.pp.send <;> simp_all
  have hne : ∀ i, i ≠ id → (nextNodes crypto codec ctx0 pcall st tr qy)[i]! =
      st.nodes[i]! := by
    intro i hi
    apply nextNodes_getElem!_ne
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · trivial
    · rw [hb] at hdest; simp only at hdest; rw [hdest]; exact fun h => hi h.symm
  exact computeSendBy_set (·.second.pp.send) st.nodes _ id
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i) hne
    (Option.not_isSome_iff_eq_none.mp (by simpa using h1)) h2 h3
    (Option.not_isSome_iff_eq_none.mp (by simpa using h4)) h5b

theorem leaderOkA_to_c {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (ha : LeaderOkA st) : LeaderOkC st := by
  obtain ⟨h1, h2, h3⟩ := ha
  exact ⟨h1, h2, fun hp => h3 (Or.inl (by simpa using hp))⟩

theorem prepare_send_is_proposal {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)

    (h1 : InterpretContextOk st) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    (AbstractHotStuffRound.computePrepareSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computePrepareSend ast.nodes).get! =
        ast.extra.send.get!.1 := by
  intro ast hc
  obtain ⟨hs, -, -, -, h2, -⟩ := h1
  have hni := hs.1
  have hcs : AbstractHotStuffRound.computePrepareSend ast.nodes =
      computePrepareSend st.nodes := computePrepareSend_interpret codec st
  rw [hcs] at hc ⊢
  have hps := hc
  obtain ⟨k1, hk1l, hk1n, hk1s⟩ := computePrepareSend_isSome_node st.nodes hps
  have hk1i := hni k1 ⟨hk1l, hk1n⟩
  have hpsend : st.nodes[k1]!.get!.second.pp.send.isSome := by
    rw [hk1s]; exact hps
  have hval : (computePrepareSend st.nodes).get! =
      st.nodes[k1]!.get!.second.pp.send.get! := by rw [hk1s]
  have hsend : ast.extra.send = interpretSend st := rfl
  rw [hsend]
  unfold interpretSend
  dsimp only
  by_cases hpp : st.extra.first.send.isSome
  · simp only [hpp, ↓reduceIte, Option.isSome_some, Option.get!_some, true_and]
    rw [hval]
    exact (h2 k1 ⟨hk1l, hk1n⟩).2.2.2.2.2.2.2.2.1
      ⟨leaderOkA_to_c st (hs.2.2.2.2.2.2.2.2.2.2.2.1 hpp), hpp, hpsend⟩
  · have hl : ¬ LeaderOkA st := fun ha =>
      hpp (hk1i.2.2.2.2.2.2.2.2.2.2.1 ⟨hpsend, leaderOkA_to_c st ha⟩)
    simp only [hpp, Bool.false_eq_true, ↓reduceIte, hl,
      not_false_eq_true, hps, and_self,
      Option.isSome_some, Option.get!_some, true_and]

theorem precommit_send_is_proposal {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)

    (h1 : InterpretContextOk st) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    (AbstractHotStuffRound.computePrecommitSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computePrecommitSend ast.nodes).get! =
        ast.extra.send.get!.1 := by
  intro ast hc
  obtain ⟨hs, -, -, -, h2, -⟩ := h1
  have hni := hs.1
  have hcs : AbstractHotStuffRound.computePrecommitSend ast.nodes =
      computePrecommitSend st.nodes := computePrecommitSend_interpret codec st
  rw [hcs] at hc ⊢
  obtain ⟨k, hk, hkn, hks⟩ := computePrecommitSend_isSome_node st.nodes hc
  have hcsend : st.nodes[k]!.get!.second.p.send.isSome := by rw [hks]; exact hc
  obtain ⟨hps, hpv⟩ := (hni k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.1 hcsend
  obtain ⟨k1, hk1l, hk1n, hk1s⟩ := computePrepareSend_isSome_node st.nodes hps
  have hk1i := hni k1 ⟨hk1l, hk1n⟩
  have hpsend : st.nodes[k1]!.get!.second.pp.send.isSome := by
    rw [hk1s]; exact hps
  have hval : (computePrecommitSend st.nodes).get! =
      st.nodes[k1]!.get!.second.pp.send.get! := by rw [← hks, hpv, hk1s]
  have hsend : ast.extra.send = interpretSend st := rfl
  rw [hsend]
  unfold interpretSend
  dsimp only
  by_cases hpp : st.extra.first.send.isSome
  · simp only [hpp, ↓reduceIte, Option.isSome_some, Option.get!_some, true_and]
    rw [hval]
    exact (h2 k1 ⟨hk1l, hk1n⟩).2.2.2.2.2.2.2.2.1
      ⟨leaderOkA_to_c st (hs.2.2.2.2.2.2.2.2.2.2.2.1 hpp), hpp, hpsend⟩
  · have hl : ¬ LeaderOkA st := fun ha =>
      hpp (hk1i.2.2.2.2.2.2.2.2.2.2.1 ⟨hpsend, leaderOkA_to_c st ha⟩)
    simp only [hpp, Bool.false_eq_true, ↓reduceIte, hl,
      not_false_eq_true, hps, and_self,
      Option.isSome_some, Option.get!_some, true_and]
    rw [hval, hk1s]

theorem commit_send_is_proposal {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)

    (h1 : InterpretContextOk st) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    (AbstractHotStuffRound.computeCommitSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractHotStuffRound.computeCommitSend ast.nodes).get! =
        ast.extra.send.get!.1 := by
  intro ast hc
  obtain ⟨hs, -, -, -, h2, -⟩ := h1
  have hni := hs.1
  have hcs : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  rw [hcs] at hc ⊢
  obtain ⟨k, hk, hkn, hks⟩ := computeCommitSend_isSome_node st.nodes hc
  have hcsend : st.nodes[k]!.get!.second.c.send.isSome := by rw [hks]; exact hc
  obtain ⟨hps, hpv⟩ := (h2 k ⟨hk, hkn⟩).2.2.2.2.2.2.1 hcsend
  obtain ⟨k1, hk1l, hk1n, hk1s⟩ := computePrepareSend_isSome_node st.nodes hps
  have hk1i := hni k1 ⟨hk1l, hk1n⟩
  have hpsend : st.nodes[k1]!.get!.second.pp.send.isSome := by
    rw [hk1s]; exact hps
  have hval : (computeCommitSend st.nodes).get! =
      st.nodes[k1]!.get!.second.pp.send.get! := by rw [← hks, hpv, hk1s]
  have hsend : ast.extra.send = interpretSend st := rfl
  rw [hsend]
  unfold interpretSend
  dsimp only
  by_cases hpp : st.extra.first.send.isSome
  · simp only [hpp, ↓reduceIte, Option.isSome_some, Option.get!_some, true_and]
    rw [hval]
    exact (h2 k1 ⟨hk1l, hk1n⟩).2.2.2.2.2.2.2.2.1
      ⟨leaderOkA_to_c st (hs.2.2.2.2.2.2.2.2.2.2.2.1 hpp), hpp, hpsend⟩
  ·
    have hl : ¬ LeaderOkA st := fun ha =>
      hpp (hk1i.2.2.2.2.2.2.2.2.2.2.1 ⟨hpsend, leaderOkA_to_c st ha⟩)
    simp only [hpp, Bool.false_eq_true, ↓reduceIte, hl,
      not_false_eq_true, hps, and_self,
      Option.isSome_some, Option.get!_some, true_and]
    rw [hval, hk1s]

theorem concrete_validContext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Query) (evt : Event)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 :
      let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
      let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
      let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True)
    (hinv : Invar crypto codec st) :
    (match tr.base with
      | .local_ _ ctx _ => _root_.AbstractPreprepare.ValidContextHelper
          st.extra.first.send ctx.unseal_
      | .global _ => True) ∧
    (let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
     let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
       (Nonce := Nonce)
     let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
       (Nonce := Nonce)
     let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
       (Nonce := Nonce)
     let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
     let tr2 := transition2 crypto codec tr ctx0 (some qy)
     let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
     match tr.base with
     | .local_ _ ctx _ =>
       ValidPrepareContext st.nodes
           (HotStuffRoundImplementation.prepareContext qy ctx evt2)
     | .global _ => True) ∧
    (let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
     let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
       (Nonce := Nonce)
     let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
       (Nonce := Nonce)
     let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
       (Nonce := Nonce)
     let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
     let tr3 := transition3 crypto codec tr ctx0 (some qy)
     let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
     match tr.base with
     | .local_ _ ctx _ =>
       ValidPrecommitContext st.nodes
           (HotStuffRoundImplementation.precommitContext qy ctx evt3)
     | .global _ => True) := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h1; exact h1.elim
  rw [hb] at h2
  obtain ⟨hx, hn⟩ := h2
  have hvn : ∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome →
      st.nodes[id]!.get!.second.p.vproof.isSome →
      (c.unseal_ st.nodes[id]!.get!.second.p.vproof.get!.1 ()).isSome := by
    intro id hid hv
    have := ((AbstractHotStuffRound.validContextNodes_iff _ _).1 hn) id (by
      refine ⟨by simpa [ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec] using hid.1, ?_⟩
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.isSome
      rw [getElem!_interpretNodes]; simpa using hid.2)
    unfold AbstractHotStuffRound.ValidContextAt at this
    simp only [ProofBuilder.semiInterpretStateExtra] at this
    rw [getElem!_interpretNodes] at this
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp hid.2
    simp only [hn', Option.map_some, Option.get!_some, interpretNodeHelper]
        at this hv ⊢
    exact this hv
  refine ⟨fun hs => ?_, ?_, ?_⟩
  · have := hx
    simp only [AbstractHotStuffRound.ValidContextExtra,
               ProofBuilder.semiInterpretStateExtra,
      interpretExtraState, interpretSend, hs, ↓reduceIte, Option.get!_some,
        Option.isSome_some,
      and_true, forall_const] at this
    exact this
  · intro spec1 spec2 spec3 spec4 ctx0 tr2 evt2 id hid hv
    have he := (hinv.1 id hid).1
    show (c.unseal_ st.nodes[id]!.get!.second.pp.vproof.get!.1 ()).isSome
    rw [he] at hv ⊢
    exact hvn id hid hv
  · intro spec1 spec2 spec3 spec4 ctx0 tr3 evt3 id hid hv
    exact hvn id hid hv

theorem valid_prepare_commitContext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : HotStuffRoundImplementation.Query4) (evt : Event)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : Invar crypto codec st)
    (hico : InterpretContextOkNode st)
    (hlatch : LatchStep st tr)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      let tr3 := transition3 crypto codec tr ctx0 (some qy)
      let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
      match tr.base with
      | .local_ _ ctx _ =>
        ValidPrecommitContext st.nodes
            (HotStuffRoundImplementation.precommitContext qy ctx evt3)
      | .global _ => True) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let tr4 := transition4 crypto codec tr ctx0 (some qy)
    let evt4 := EnumeratedNetwork.transitionEvent crypto tr4.base
    match tr.base with
    | .local_ _ ctx _ =>
      ValidCommitContext st.nodes
          (HotStuffRoundImplementation.commitContext qy ctx evt4)
    | .global _ => True := by
  intro spec1 spec2 spec3 spec4 ctx0 tr4 evt4
  split
  next d c l hb =>
    simp only [hb] at h3
    intro id hid hv
    have hni := (hico id hid).2.2.2.2.2.2.2.1
    have := h3 id hid (by rw [hni]; exact hv)
    rw [hni] at this
    exact this
  · trivial

theorem vote_contextStepOk {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)

    (h1 : st.extra.second.pp.ctxok)
    (h2 : LatchStep st tr)
    (h3 :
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let tr2 := transition2 crypto codec tr ctx0 qy
    let tr3 := transition3 crypto codec tr ctx0 qy
    let tr4 := transition4 crypto codec tr ctx0 qy
    let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
    let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
    match qy, tr.base with
    | some q, .local_ _ ctx _ =>
      AbstractRelayedVote.ContextStepOk (pNodeAt st tr) tr2 ∧
      (ValidPrepareContext st.nodes
        (HotStuffRoundImplementation.prepareContext q ctx evt2)
        → AbstractRelayedVote.ContextStepOk (pcNodeAt st tr) tr3) ∧
      (st.extra.second.p.ctxok → ValidPrecommitContext st.nodes
        (HotStuffRoundImplementation.precommitContext q ctx evt3)
        → AbstractRelayedVote.ContextStepOk (cNodeAt st tr) tr4)
    | some _, .global _ => True
    | none, _ => True := by
  intro spec1 spec2 spec3 ctx0 tr2 tr3 evt2
  cases qy with
  | none => exact trivial
  | some q =>
  split
  next q' d c l _ hq hb _ =>
    cases hq
    exact vote_contextStepOk_local pcall0 crypto cparams codec st tr q d
        c l h1 h2 h3 hb
  · exact trivial
  · exact trivial

def RecvVproof {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome →
    (st.extra.second.p.ctxok = true →
      st.nodes[i]!.get!.second.p.recv.isSome →
      st.nodes[i]!.get!.second.p.vproof.isSome) ∧
    (st.extra.second.c.ctxok = true →
      st.nodes[i]!.get!.second.c.recv.isSome →
      st.nodes[i]!.get!.second.c.vproof.isSome)

theorem recvVproof_of_ok {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (h : InterpretContextOk st) : RecvVproof st := by
  intro i hi
  have := h.2.2.2.2.1 i hi
  exact ⟨fun _ => this.2.2.2.2.2.2.2.2.2.1, fun _ => this.2.2.2.2.2.2.2.2.2.2⟩

theorem and_last10 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Prop} (h10 : A10)
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9) :
    A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, h10⟩

theorem getElem!_set_same {A : Type} [Inhabited A] (l : List A)
    (i : Nat) (x : A) (h : i < l.length) : (l.set i x)[i]! = x := by
  simp only [getElem!_def, List.getElem?_set_self h]

theorem getElem!_set_other {A : Type} [Inhabited A] (l : List A)
    (j i : Nat) (x : A) (h : j ≠ i) : (l.set j x)[i]! = l[i]! := by
  simp only [getElem!_def, List.getElem?_set_ne h]

theorem pc_ctxok_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').second.p.ctxok =
      ((st.extra.second.p.ctxok &&
        decide (AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.p
          (transition3 crypto codec tr ctx0 (some q)))) ||
        (transition3 crypto codec tr ctx0 (some q)).abs.ctxok) := by
  rw [nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd,
    ← pcNodeAt_local st tr d c l h hd]
  dsimp only
  unfold AbstractRelayedVote.nextExtra
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold transition3; rw [h]

theorem c_ctxok_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').second.c.ctxok =
      ((st.extra.second.c.ctxok &&
        decide (AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.c
          (transition4 crypto codec tr ctx0 (some q)))) ||
        (transition4 crypto codec tr ctx0 (some q)).abs.ctxok) := by
  rw [nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd,
    ← cNodeAt_local st tr d c l h hd]
  dsimp only
  unfold AbstractRelayedVote.nextExtra
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold transition4; rw [h]

theorem recvVproof_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hrv : RecvVproof st)
    (hp : st.extra.second.p.ctxok = true) (hc : st.extra.second.c.ctxok = true)
    (hq : ∀ d c l, tr.base = .local_ d c l →
      d < st.nodes.length ∧ st.nodes[d]!.isSome → ∃ q, qy = some q) :
    RecvVproof (next pcall crypto codec ctx0 st tr qy) := by
  cases hb : tr.base with
  | global g =>
    obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    intro i hi
    rw [hn] at hi ⊢
    rw [he]
    exact hrv i hi
  | local_ d c l =>
    rw [next_local pcall crypto codec ctx0 st tr qy d c l hb]
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · obtain ⟨q, rfl⟩ := hq d c l hb hd
      have hpc := pc_ctxok_local pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
      have hcc := c_ctxok_local pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
      generalize nextExtra crypto codec ctx0 pcall st tr (some q)
        (nextNodes crypto codec ctx0 pcall st tr (some q)) = ex' at hpc hcc ⊢
      rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
      intro i ⟨hi, hs⟩
      simp only [List.length_set] at hi hs ⊢
      by_cases hid : i = d
      · subst hid
        rw [getElem!_set_same _ _ _ hi]
        simp only [Option.get!_some]
        refine ⟨fun hf => ?_, fun hf => ?_⟩
        · apply AbstractRelayedVote.nextNodeLocal_recvVproof
          · rw [hpc, hp] at hf
            rw [hp]
            simpa using hf
          · exact (hrv i hd).1 hp
        · apply AbstractRelayedVote.nextNodeLocal_recvVproof
          · rw [hcc, hc] at hf
            rw [hc]
            simpa using hf
          · exact (hrv i hd).2 hc
      · rw [getElem!_set_other _ _ _ _ (Ne.symm hid)] at hs ⊢
        exact ⟨fun _ => (hrv i ⟨hi, hs⟩).1 hp, fun _ => (hrv i ⟨hi, hs⟩).2 hc⟩
    · have hnn := nextNodes_noop pcall crypto codec ctx0 st tr qy
        (by rw [hb]; exact hd)
      rw [hnn, nextExtra_noop pcall crypto codec ctx0 st tr qy st.nodes
        (by rw [hb]; exact fun h => hd h.1)]
      exact hrv

theorem interpretContextOk_frame {P1 P2 P3 P4 : Type}
    (st st' : State P1 P2 P3 P4)
    (h : InterpretContextOk st) (hn : st'.nodes = st.nodes)
    (he : st'.extra = st.extra) (hd : st'.delay = st.delay)
    (ht : st'.time = st.time ∨ (TickOk st ∧ st'.time = st.time + 1))
    (hs : st'.stable = st.stable ∨ st'.stable = true) :
    InterpretContextOk st' := by
  obtain ⟨h0, h1, h2, h2', h3, h4⟩ := h
  refine ⟨sane_frame st st' h0 hn he hd ht hs, he ▸ h1, he ▸ h2, he ▸ h2', ?_,
    ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · intro id; have :=
               h3 id; unfold InterpretContextOkNodeAt LeaderOkC leader at this ⊢
    rw [hn, he]; exact this
  · rw [he] at hc
    obtain ⟨a, b, e⟩ := h4.1 hc
    rw [hn, he, hd]
    refine ⟨?_, ?_, e⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.2.2.1 hc; unfold Time at *; omega
    · rcases ht with ht | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega
  · rw [he] at hc
    obtain ⟨a, b, e⟩ := h4.2 hc
    rw [hn, he, hd]
    refine ⟨?_, ?_, e⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.2.2.2 hc; unfold Time at *; omega
    · rcases ht with ht | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega

theorem reachable_context_ok_next_aux {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 : InterpretContextOk st)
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
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
      match tr.base with
      | .local_ dest ctx _ =>
        dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome
        →
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True) :
    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    InterpretContextOk st' := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st'
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr qy h1 hlatch h3
  have hinv := h1
  have hs : Sane st := h1
  obtain ⟨hni, -, -, -, hpctx, -, -, -, -, -, -, hppl, -⟩ := hs
  have hs : Sane st := h1
  have hok := h2
  obtain ⟨-, -, hpcctx, hcctx, hnode, hdl⟩ := h2
  obtain ⟨hN, hE, hD⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
    (nextNodes crypto codec ctx0 pcall st tr qy) := hE
  replace hD : st'.delay = st.delay := hD
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨ht, hst⟩ := next_global_time pcall crypto codec ctx0 st tr qy g hb
    have hn0 : nextNodes crypto codec ctx0 pcall st tr qy = st.nodes := by
      unfold nextNodes; rw [hb]
    have he0 : nextExtra crypto codec ctx0 pcall st tr qy
        (nextNodes crypto codec ctx0 pcall st tr qy) = st.extra := by
      unfold nextExtra; rw [hb]
    exact interpretContextOk_frame st st' hok (hN.trans hn0)
        (hE.trans he0) hD ht hst
  obtain ⟨ht, hst⟩ := next_local_time pcall crypto codec ctx0 st tr qy d c l hb
  replace ht : st'.time = st.time := ht
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · have hq :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h3).2 hd
    subst hq
    have hn0 :=
        nextNodes_noop pcall crypto codec ctx0 st tr none (by rw [hb]; exact hd)
    have he0 := nextExtra_noop pcall crypto codec ctx0 st tr none
      (nextNodes crypto codec ctx0 pcall st tr none) (by simp)
    exact interpretContextOk_frame st st' hok (hN.trans hn0)
      (hE.trans he0) hD (Or.inl ht) (Or.inl hst)
  obtain ⟨q, hq, _⟩ :=
      (queryValidity_local crypto codec _ st tr.base qy d c l hb h3).1 hd
  subst hq
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h3
  obtain ⟨q', hq', hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr (some q) d c l h3 hb hd
  cases hq'
  have hctx : match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextExtra
          (ProofBuilder.semiInterpretStateExtra codec
            interpretExtraState interpretNode st).extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes
          (ProofBuilder.semiInterpretStateExtra codec
            interpretExtraState interpretNode st).nodes ctx.unseal_
      | .global _ => True := by
    rw [hb]
    have := h4
    simp only [hb] at this
    apply this
    refine ⟨by simpa [ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec] using hd.1, ?_⟩
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.isSome
    rw [getElem!_interpretNodes]; simpa using hd.2
  obtain ⟨hvpp, hvp, hvpc⟩ :=
    concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base)
        (by rw [hb]; trivial) hctx hinv
  simp only [hb] at hvpp hvp hvpc
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hpctx hlatch h3 hb
  have hcs3 := hcs.2.1 hvp
  have hcs3' := hcs3
  rw [pcNodeAt_local st tr d c l hb hd] at hcs3'
  have hcs4 := hcs.2.2 hpcctx hvpc
  have hcs4' := hcs4
  rw [cNodeAt_local st tr d c l hb hd] at hcs4'
  have hcs2 := hcs.1
  rw [pNodeAt_local st tr d c l hb hd] at hcs2
  obtain ⟨pc1, pc4⟩ := nextExtra_local_vote_pc pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hpcctx hcs3
  obtain ⟨c1, c4⟩ := nextExtra_local_vote_c pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hcctx hcs4
  rw [← hE] at pc1 pc4 c1 c4
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  obtain ⟨hdr, hdnr, -, -, -⟩ :=
    nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs hlatch hb hd
  have hlok :=
      leaderOkC_next pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' => (F i ⟨hi, hn⟩).1 hs')
  have hpccs : (computePrecommitSend st.nodes).isSome →
      computePrecommitSend st'.nodes = computePrecommitSend st.nodes :=
    computePrecommitSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' => (F i ⟨hi, hn⟩).2.1 hs')
  have hccs : (computeCommitSend st.nodes).isSome →
      computeCommitSend st'.nodes = computeCommitSend st.nodes :=
    computeCommitSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' => (F i ⟨hi, hn⟩).2.2.1 hs')
  have hpcpp : (computePrecommitSend st.nodes).isSome →
      (computePrepareSend st.nodes).isSome ∧
      (computePrecommitSend st.nodes).get! =
        (computePrepareSend st.nodes).get! := by
    intro h
    obtain ⟨k, hk, hkn, hks⟩ := computePrecommitSend_isSome_node st.nodes h
    have hksome : st.nodes[k]!.get!.second.p.send.isSome := by rw [hks]; exact h
    obtain ⟨a, b⟩ := (hni k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.1 hksome
    exact ⟨a, by rw [← hks, b]⟩
  have hsend' : st'.extra.first.send.isSome → LeaderOkC st ∧
      st.extra.first.send.isSome ∧
      st'.extra.first.send = st.extra.first.send ∨ LeaderOkC st ∧
        st.extra.first.send.isNone := by
    intro h
    obtain ⟨hlc, hsnd⟩ :=
      hlok (leaderOkA_to_c st' (hinv'.2.2.2.2.2.2.2.2.2.2.2.1 h))
    by_cases hs0 : st.extra.first.send.isSome
    · exact Or.inl ⟨hlc, hs0, hsnd hs0⟩
    · exact Or.inr ⟨hlc, by simpa using hs0⟩
  have hrv' : RecvVproof st' :=
    recvVproof_next pcall crypto codec ctx0 st tr (some q)
      (recvVproof_of_ok st hok) hpcctx hcctx (fun _ _ _ _ _ => ⟨q, rfl⟩)
  have hnode' : InterpretContextOkNode st' := by
    intro id hid
    refine and_last10 ⟨fun hr => (hrv' id hid).1 pc1 hr,
      fun hr => (hrv' id hid).2 c1 hr⟩ ?_
    have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
      rw [hN] at hid
      exact ⟨by rw [nextNodes_length] at hid; exact hid.1,
        by rw [nextNodes_isSome] at hid; exact hid.2⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8e, k8, -⟩ := hnode id hid'
    have hniid := hni id hid'
    have hni'id := hinv'.1 id hid
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        id with he | ⟨c', l', hb', -, -, he⟩
    ·
      rw [← hN] at he
      rw [he] at hni'id ⊢
      refine ⟨fun ⟨hs', hr⟩ => ?_, fun hr => ?_, fun hr => ?_, k4, k5, k6,
          fun hc => ?_, k8e, fun ⟨hl, hs', hp⟩ => ?_⟩
      · rcases hsend' hs' with ⟨-, hs0, hsnd⟩ | ⟨hlc, hs0⟩
        · rw [hsnd]; exact k1 ⟨hs0, hr⟩
        · have := hniid.2.2.2.2.1 ⟨hr, hlc⟩
          rw [Option.isNone_iff_eq_none] at hs0; rw [hs0] at this; simp at this
      · obtain ⟨o1, o2⟩ := k2 hr
        rw [hpccs o1]; exact ⟨o1, o2⟩
      · obtain ⟨o1, o2⟩ := k3 hr
        rw [hccs o1]; exact ⟨o1, o2⟩
      · obtain ⟨o1, o2⟩ := k7 hc
        rw [hcps o1]; exact ⟨o1, o2⟩
      · obtain ⟨hlc, hsnd⟩ := hlok hl
        have hs0 := hniid.2.2.2.2.2.2.2.2.2.2.1 ⟨hp, hlc⟩
        rw [hsnd hs0]; exact k8 ⟨hlc, hs0, hp⟩
    ·
      rw [hb] at hb'
      cases hb'
      have he' := he
      rw [← hN] at he
      by_cases hrs : RetiringStep st tr
      ·
        obtain ⟨hpp1, -, hp', hpc', hc'⟩ := hdr hrs
        have hn' : st'.nodes[d]!.get! =
            (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
          rw [hN]
        rw [hn']
        have hcr : (nextNodes crypto codec ctx0 pcall st tr
            (some q))[d]!.get!.second.c.send.isSome →
            RetiredAt (nextNodes crypto codec ctx0 pcall st tr
              (some q))[d]!.get! := by
          intro h
          unfold RetiredAt
          rw [hc'] at h ⊢
          exact Or.inr (Or.inr (Or.inr (by
            show (_ || _) = true; rw [h, Bool.or_true])))
        refine ⟨fun ⟨_, hr⟩ => ?_, fun hr => ?_, fun hr => ?_,
            fun _ => by rw [hpc', hc']; exact ⟨rfl, rfl⟩,
            fun hnr h => absurd (hcr h) hnr, fun hnr h => absurd (hcr h) hnr,
            fun hc => ?_, by rw [hpc', hc'], fun ⟨hl, hs', hp⟩ => ?_⟩
        · rw [hpp1] at hr; simp at hr
        · rw [hpc'] at hr; simp at hr
        · rw [hc'] at hr; simp at hr
        · rw [hc'] at hc ⊢
          obtain ⟨o1, o2⟩ := k7 hc
          rw [hcps o1]; exact ⟨o1, o2⟩
        · rw [hp'] at hp ⊢
          obtain ⟨hlc, hsnd⟩ := hlok hl
          have hs0 := hniid.2.2.2.2.2.2.2.2.2.2.1 ⟨hp, hlc⟩
          rw [hsnd hs0]; exact k8 ⟨hlc, hs0, hp⟩
      have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
          (transition1 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
          (transition2 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
          (transition3 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
          (transition4 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      obtain ⟨hk2, hk3, hk4⟩ :=
          not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
      obtain ⟨hl1, -, -, -⟩ :=
          latchStep_children crypto codec st tr ctx0 q d c l hlatch hb hd
      have hretiff := (F d hd).2.2.2.2 hrs
      have hTO : RetiredAt st.nodes[d]!.get! →
          (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get!.second.pp
            = st.nodes[d]!.get!.second.pp ∧
          (nextNodes crypto codec ctx0 pcall st tr
            (some q))[d]!.get!.second.c.send =
            st.nodes[d]!.get!.second.c.send ∧
          ∃ t, l = .timeout t ∧
          (nextNodes crypto codec ctx0 pcall st tr
            (some q))[d]!.get!.second.p.vproof =
            st.nodes[d]!.get!.second.p.vproof ∧
          (nextNodes crypto codec ctx0 pcall st tr
            (some q))[d]!.get!.second.c.vproof =
            st.nodes[d]!.get!.second.c.vproof := by
        intro hr
        obtain ⟨t, ht'⟩ := retired_timeout st tr d c l hlatch hb hd hr hrs
        subst ht'
        obtain ⟨-, e2, e3, -, -, e6, e7, -⟩ :=
          nextNodes_dest_timeout pcall crypto codec ctx0 st tr q d c t hs
            hlatch hb hd hrs hcs2
        exact ⟨e2, e7, t, rfl, e3, e6⟩
      rw [he', Option.get!_some] at hretiff hTO
      dsimp only at hTO
      rw [he] at hni'id ⊢
      simp only [Option.get!_some] at hni'id ⊢
      set node := st.nodes[d]!.get! with hnode0
      set pc' := AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
        (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q)) node.second.p
        with hpc'
      set c' := AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
        (codecC codec)
        (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
        st.time (transition4 crypto codec tr ctx0 (some q)) node.second.c
        with hc'
      have ca : st'.extra.first.send.isSome ∧
          (_root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
          pcall.first st.extra.first (decide (LeaderOkC st)) (leader st)
          st.time (transition1 crypto codec tr ctx0 (some q))
            node.first).recv.isSome →
          st'.extra.first.send.get!.1 =
            (_root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
          pcall.first st.extra.first (decide (LeaderOkC st)) (leader st)
          st.time (transition1 crypto codec tr ctx0 (some q))
            node.first).recv.get!.1 := by
        rintro ⟨hs', hr⟩
        rcases preprepare_nextNodeLocal_cases crypto (codecPP codec)
          pcall.first st.extra.first (decide (LeaderOkC st)) (leader st)
          st.time (transition1 crypto codec tr ctx0 (some q))
            node.first hnr1 hl1 with
          hpp | ⟨hr0, d1, ctx1, l1, msg, sigs, hb1, -, hacc, hrec⟩
        · rw [hpp] at hr ⊢
          rcases hsend' hs' with ⟨-, hs0, hsnd⟩ | ⟨hlc, hs0⟩
          · rw [hsnd]; exact k1 ⟨hs0, hr⟩
          · have := hniid.2.2.2.2.1 ⟨hr, hlc⟩
            rw [Option.isNone_iff_eq_none]
                at hs0; rw [hs0] at this; simp at this
        · have hlokc := hacc.2.2.2.2.2
          rcases hsend' hs' with ⟨hlc, hs0, hsnd⟩ | ⟨hlc, hs0⟩
          · obtain ⟨-, hdec⟩ := hlokc (decide_eq_true hlc)
            rw [hrec, hsnd]
            simp only [Option.get!_some]
            rw [transition1_local crypto codec tr ctx0 q d c l hb] at hb1
            obtain ⟨l2, hl2, -⟩ :=
              sumLockstep1_local codec d (HotStuffRoundImplementation.context
              codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
            rw [hl2] at hb1
            simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
            obtain ⟨-, rfl, -⟩ := hb1
            rw [hdec]
            exact (hvpp hs0).2
          · obtain ⟨hx, -⟩ := hlokc (decide_eq_true hlc)
            rw [Option.isNone_iff_eq_none] at hs0; rw [hs0] at hx; simp at hx
      have hok3 : (st.extra.second.p.ctxok && ((st.extra.second.p.ctxok &&
          decide (AbstractRelayedVote.ContextStepOk node.second.p
            (transition3 crypto codec tr ctx0 (some q)))) ||
          (transition3 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
        simp only [hpcctx, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hcs3'
      have hok4 : (st.extra.second.c.ctxok && ((st.extra.second.c.ctxok &&
          decide (AbstractRelayedVote.ContextStepOk node.second.c
            (transition4 crypto codec tr ctx0 (some q)))) ||
          (transition4 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
        simp only [hcctx, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hcs4'
      have hcfresh : ¬ RetiredAt node → node.second.c.send = none →
          c'.send.isSome →
          ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
              .message msg sigs ∧
            (AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
              (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.p (codecPC codec)) st.extra.second.p.params
              st.extra.second.p.priv (computePrecommitSend st.nodes)
                st.nodes.length node.second.p d msg sigs ∨
             AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
              (RelayedVoteAPI.checkViewProof c.unseal_)
              (pcall0.second.p (codecPC codec)) st.extra.second.p.params
              st.extra.second.p.priv (computePrecommitSend st.nodes)
                st.nodes.length node.second.p d msg sigs) ∧
            c'.send = some (computePrecommitSend st.nodes).get! := by
        intro hnr0 h0 hs
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨msg, sigs, he'', hacc, hvv, -⟩ :=
          commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q
          d c l hb hpcctx hk4 hnr4
          (fun h => hnr0 (Or.inr (Or.inr (Or.inl h)))) hq3 v h0 hv
        exact ⟨msg, sigs, he'', hacc, by rw [hv, hvv]⟩
      have c6 : ¬ RetiredAt node → c'.send.isSome →
          pc'.recv.isSome ∧ c'.send.get! = pc'.recv.get!.2 := by
        intro hnr0 hs
        by_cases h0 : node.second.c.send.isSome
        · rw [hc', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk4 h0]
          obtain ⟨a, b⟩ := k6 hnr0 h0
          rcases vote_nextNodeLocal_recv_cases pcall.second.p crypto
              (codecPC codec)
              (computePrecommitSend st.nodes) st.extra.second.p
              st.nodes.length st.time
              (transition3 crypto codec tr ctx0 (some q)) node.second.p
                hk3 hnr3 hpcctx hcs3' with
            hk | ⟨hk0, -, -⟩
          · rw [hpc', hk]; exact ⟨a, b⟩
          · rw [hk0] at a; simp at a
        · obtain ⟨msg, sigs, he'', hacc, hcv⟩ :=
            hcfresh hnr0 (by simpa using h0) hs
          obtain ⟨cert, hrec⟩ :=
            precommit_receive_dest pcall0 crypto codec ctx0 st tr q d c l hb
            hpcctx hk3 hnr3 hq3 msg sigs he'' hacc
          rw [hpc', hrec, hcv]
          exact ⟨rfl, rfl⟩
      have c8 : pc'.vproof = c'.vproof := by
        by_cases hr : RetiredAt node
        · obtain ⟨-, -, -, -, e3, e6⟩ := hTO hr
          show pc'.vproof = c'.vproof
          rw [e3, e6]; exact k8e
        by_cases hv : node.second.p.vproof.isSome
        · rw [hpc', hc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _
            _ _ hk3 hnr3 hv,
            vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk4 hnr4
              (by rw [← k8e]; exact hv)]
          exact k8e
        · have h0p : node.second.p.vproof = none := by simpa using hv
          have h0c : node.second.c.vproof = none := by rw [← k8e]; exact h0p
          have hps0 : node.second.p.send = none := by
            cases hx : node.second.p.send with
            | none => rfl
            | some _ =>
              have := hniid.2.2.1 hr (by simp [hx]); exact absurd this hv
          have h0pp : node.second.pp.vproof = none := by rw [hniid.1]; exact h0p
          have hcs0 : node.second.c.send = none := by
            cases hx : node.second.c.send with
            | none => rfl
            | some _ =>
              have := k5 hr (by simp [hx]); rw [h0c] at this
              exact absurd this (by simp)
          exact v_proof_sync_dest pcall0 crypto codec ctx0 st tr q d c l hb
            hpctx hpcctx hd hq1 hq2 hq3 hq4 h0pp h0p h0c hps0 hcs0 hk3 hnr3
            hk4 hnr4 (fun h => hr (Or.inr (Or.inl h)))
            (fun h => hr (Or.inr (Or.inr (Or.inl h))))
      refine ⟨ca, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hnr hs => ?_,
        fun hnr => c6 (fun h => hnr (hretiff.2 h)), fun hc => ?_, ?_,
        fun ⟨hl, hs', hp⟩ => ?_⟩
      ·
        rcases vote_nextNodeLocal_recv_cases pcall.second.p crypto
          (codecPC codec)
          (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
          st.time (transition3 crypto codec tr ctx0 (some q)) node.second.p
            hk3 hnr3 hpcctx hcs3' with
          hrc | ⟨-, hcs0, cert, hrc⟩
        · rw [hrc] at hr ⊢
          obtain ⟨o1, o2⟩ := k2 hr
          rw [hpccs o1]; exact ⟨o1, o2⟩
        · rw [hrc, hpccs hcs0]
          exact ⟨hcs0, rfl⟩
      ·
        rcases vote_nextNodeLocal_recv_cases pcall.second.c crypto
          (codecC codec)
          (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
          st.time (transition4 crypto codec tr ctx0 (some q)) node.second.c
            hk4 hnr4 hcctx hcs4' with
          hrc | ⟨-, hcs0, cert, hrc⟩
        · rw [hrc] at hr ⊢
          obtain ⟨o1, o2⟩ := k3 hr
          rw [hccs o1]; exact ⟨o1, o2⟩
        · rw [hrc, hccs hcs0]
          exact ⟨hcs0, rfl⟩
      ·
        have hr0 := hretiff.1 hr
        obtain ⟨-, -, t, ht', -⟩ := hTO hr0
        subst ht'
        have hkeep : ∀ (P M : Type) (vv : AbstractRelayedVote.PrivateCall P)
            (cd : Codec.Bytes M) (send : Option ViewValue)
            (ex : AbstractRelayedVote.ExtraState P)
            (tr' : AbstractRelayedVote.Transition P Nonce)
            (n : AbstractRelayedVote.Node),
            ¬ AbstractRelayedVote.Broken ex n tr' →
            ¬ AbstractRelayedVote.Retiring st.time tr' →
            (ex.ctxok && ((ex.ctxok &&
              decide (AbstractRelayedVote.ContextStepOk n tr')) ||
              tr'.abs.ctxok)) = true →
            (∀ d' ctx' cr src lmsg ps, tr'.base ≠
              .local_ d' ctx' (.message cr src lmsg ps)) →
            (AbstractRelayedVote.nextNodeLocal vv crypto cd send ex
              st.nodes.length st.time tr' n).recv = n.recv := by
          intro P M vv cd send ex tr' n hk' hnr' hok' hnm
          rcases vote_nextNodeLocal_recv_char vv crypto cd send ex
            st.nodes.length st.time tr' n hk' hnr' hok' with
            hrc | ⟨-, d', ctx', cr, src, lmsg, ps, hb3, -⟩ |
              ⟨-, d', ctx', cr, src, lmsg, ps, hb3, -⟩
          · exact hrc
          · exact absurd hb3 (hnm _ _ _ _ _ _)
          · exact absurd hb3 (hnm _ _ _ _ _ _)
        have hnm3 : ∀ d' ctx' cr src lmsg ps,
            (transition3 crypto codec tr ctx0 (some q)).base ≠
              .local_ d' ctx' (.message cr src lmsg ps) := by
          intro d' ctx' cr src lmsg ps h'
          rw [transition3_local crypto codec tr ctx0 q d c _ hb] at h'
          simp [AbstractProtocol2Sum.lockstep2, AbstractProtocol3.lockstep2]
            at h'
        have hnm4 : ∀ d' ctx' cr src lmsg ps,
            (transition4 crypto codec tr ctx0 (some q)).base ≠
              .local_ d' ctx' (.message cr src lmsg ps) := by
          intro d' ctx' cr src lmsg ps h'
          rw [transition4_local crypto codec tr ctx0 q d c _ hb] at h'
          simp [AbstractProtocol2Sum.lockstep2, AbstractProtocol3.lockstep3]
            at h'
        rw [hkeep _ _ _ _ _ _ _ _ hk3 hnr3 hok3 hnm3,
          hkeep _ _ _ _ _ _ _ _ hk4 hnr4 hok4 hnm4]
        exact k4 hr0
      ·
        have hnr0 : ¬ RetiredAt node := fun h => hnr (hretiff.2 h)
        by_cases h0 : node.second.c.send.isSome
        · have hv := k5 hnr0 h0
          rw [hc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk4 hnr4 hv]
          exact hv
        · show c'.vproof.isSome
          rw [← c8]
          obtain ⟨msg, sigs, -, hacc, -⟩ := hcfresh hnr0 (by simpa using h0) hs
          have hr0 : node.second.p.recv = none := by
            rcases hacc with hacc | hacc
            · simpa using hacc.2.2.2.1
            · simpa using hacc.2.2.1
          exact vote_nextNodeLocal_recv_fresh_vproof _ _ _ _ _ _ _ _ _ hk3
            hnr3 hok3 hr0 (c6 hnr0 hs).1
      ·
        by_cases h0 : node.second.c.send.isSome
        · have hcs' : c'.send = node.second.c.send :=
              vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk4 h0
          obtain ⟨a, b⟩ := k7 h0
          rw [hcps a, hcs']; exact ⟨a, b⟩
        · have hnr0 : ¬ RetiredAt node := by
            intro hr; rw [(hTO hr).2.1] at hc; exact h0 hc
          obtain ⟨_m, _s, -, -, hcv⟩ := hcfresh hnr0 (by simpa using h0) hc
          have hpcs : (computePrecommitSend st.nodes).isSome := by
            cases hx : computePrecommitSend st.nodes with
            | none =>
              rw [hx] at hcv
              obtain ⟨_m, _s, -, hacc, -⟩ := hcfresh hnr0 (by simpa using h0) hc
              rcases hacc with hacc | hacc
              · have := hacc.1; rw [hx] at this; simp at this
              · have := hacc.1; rw [hx] at this; simp at this
            | some _ => rfl
          obtain ⟨a, b⟩ := hpcpp hpcs
          rw [hcps a, hcv]
          exact ⟨a, by rw [Option.get!_some, b]⟩
      · exact c8
      ·
        obtain ⟨hlc, hsnd⟩ := hlok hl
        by_cases h0 : node.second.pp.send.isSome
        · have hps := vote_nextNodeLocal_send pcall.second.pp crypto
            (codecP codec)
            (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
              st.time _ _ hk2 h0
          rw [hps] at hp ⊢
          have hs0 := hniid.2.2.2.2.2.2.2.2.2.2.1 ⟨hp, hlc⟩
          rw [hsnd hs0]; exact k8 ⟨hlc, hs0, hp⟩
        · have hnr0 : ¬ RetiredAt node := by
            intro hr; rw [(hTO hr).1] at hp; exact h0 hp
          have hnr'' : ¬ RetiredAt (⟨_, ⟨_, _, _⟩⟩ : Node) :=
              fun h => hnr0 (hretiff.1 h)
          obtain ⟨hpr, hpv⟩ := hni'id.2.2.2.2.2.2.2.1 hnr'' hp
          rw [hpv, ca ⟨hs', hpr⟩]
  obtain ⟨-, -, hpcP, hcP, -, -⟩ := leader_next pcall crypto codec ctx0 st tr (some q)
  replace hpcP : st'.extra.second.p.params = st.extra.second.p.params := hpcP
  replace hcP : st'.extra.second.c.params = st.extra.second.c.params := hcP
  unfold InterpretContextOk
  refine ⟨hinv', hinv'.2.2.2.2.1, pc1, c1, hnode', fun hcd => ?_, fun hcd => ?_⟩
  ·
    by_cases hrs : RetiringStep st tr
    · rw [pc4 hrs] at hcd; simp at hcd
    · have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
          (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨-, -, c3, -⟩ := nextExtra_local_pc pcall crypto codec ctx0 st tr
        q (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
          hpcctx hcs3 hnr3
      rw [← hE, ← hN] at c3
      obtain ⟨e1, e2r, e3⟩ := c3 hcd
      refine ⟨?_, ?_, by rw [hpcP]; exact Or.inl ⟨e1, e2r⟩⟩
      · rw [ht]
        rcases e3 with ⟨f1, f2⟩ | ⟨f1, -⟩
        · rw [f2]; exact (hdl.1 f1).1
        · unfold Time at *; omega
      · rw [ht, hD]
        rcases e3 with ⟨f1, f2⟩ | ⟨-, f2 | ⟨f3, f4⟩⟩
        · rw [f2]; exact (hdl.1 f1).2.1
        · exact f2
        · have := (hdl.1 f3).2.1; unfold Time at *; omega
  ·
    by_cases hrs : RetiringStep st tr
    · rw [c4 hrs] at hcd; simp at hcd
    · have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
          (transition4 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨-, -, c3, -⟩ := nextExtra_local_c pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
          hcctx hcs4 hnr4
      rw [← hE, ← hN] at c3
      obtain ⟨e1, e2r, e3⟩ := c3 hcd
      refine ⟨?_, ?_, by rw [hcP]; exact Or.inl ⟨e1, e2r⟩⟩
      · rw [ht]
        rcases e3 with ⟨f1, f2⟩ | ⟨f1, -⟩
        · rw [f2]; exact (hdl.2 f1).1
        · unfold Time at *; omega
      · rw [ht, hD]
        rcases e3 with ⟨f1, f2⟩ | ⟨-, f2 | ⟨f3, f4⟩⟩
        · rw [f2]; exact (hdl.2 f1).2.1
        · exact f2
        · have := (hdl.2 f3).2.1; unfold Time at *; omega

theorem commitContext_ok_localizes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 :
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := HotStuffRoundRestriction.next pcall crypto codec ctx0 st tr qy

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    match tr.base with
    | .local_ dest ctx _ =>
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      →
      let ctxstep : Prop :=
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      let actxok : Prop :=
          ast.extra.ctxok ∧ ((ast.extra.ctxok ∧ ctxstep) ∨ atr.abs.ctxok)
      actxok → st.extra.second.c.ctxok ∧ st'.extra.second.c.ctxok
    | .global _ => True := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st' ast atr
  split
  next d c l hb =>
    intro hd ctxstep actxok hact
    obtain ⟨hA, hB⟩ := hact
    have hok : InterpretContextOk st := of_decide_eq_true hA
    refine ⟨hok.2.2.2.1, ?_⟩
    rcases hB with ⟨-, hstep⟩ | hw
    · have := reachable_context_ok_next_aux pcall0 crypto cparams codec st tr qy
        h1 hlatch hok h2 (by rw [hb]; exact fun _ => hstep)
      exact this.2.2.2.1
    · have : InterpretContextOk st' := of_decide_eq_true hw
      exact this.2.2.2.1
  · trivial

theorem precommitContext_ok_localizes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 :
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
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let pcall := applyCodec pcall0 codec
    let st' := HotStuffRoundRestriction.next pcall crypto codec ctx0 st tr qy

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    match tr.base with
    | .local_ dest ctx _ =>
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      →
      let ctxstep : Prop :=
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      let actxok : Prop :=
          ast.extra.ctxok ∧ ((ast.extra.ctxok ∧ ctxstep) ∨ atr.abs.ctxok)
      actxok → st.extra.second.p.ctxok ∧ st'.extra.second.p.ctxok
    | .global _ => True := by
  intro spec1 spec2 spec3 spec4 ctx0 pcall st' ast atr
  split
  next d c l hb =>
    intro hd ctxstep actxok hact
    obtain ⟨hA, hB⟩ := hact
    have hok : InterpretContextOk st := of_decide_eq_true hA
    refine ⟨hok.2.2.1, ?_⟩
    rcases hB with ⟨-, hstep⟩ | hw
    · have := reachable_context_ok_next_aux pcall0 crypto cparams codec st tr qy
        h1 hlatch hok h2 (by rw [hb]; exact fun _ => hstep)
      exact this.2.2.1
    · have : InterpretContextOk st' := of_decide_eq_true hw
      exact this.2.2.1
  · trivial

theorem computeSendBy_unanimous (f : Node → Option ViewValue)
    (nodes : List (Option Node)) (v : ViewValue)
    (hall : ∀ i, i < nodes.length → nodes[i]!.isSome →
        f nodes[i]!.get! = some v)
    (hpos : Partition.count (AbstractHotStuffRound.seqHonest nodes) > 0) :
    computeSendBy f nodes = some v := by
  set sends := nodesSendsBy f nodes with hsends
  have hlen : sends.length = nodes.length := nodesSendsBy_length f nodes
  have hsat : ∀ i, i < nodes.length →
      sends[i]! = if nodes[i]!.isSome then some v else none := by
    intro i hi
    rw [hsends, nodesSendsBy_at f nodes i hi]
    by_cases hn : nodes[i]!.isSome
    · simp only [hn, ↓reduceIte]; exact hall i hi hn
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
  have hmatch : SpecLibrary.seqMatch sends (some v) =
      AbstractHotStuffRound.seqHonest nodes := by
    apply List.ext_getElem
    · simp [SpecLibrary.seqMatch, hlen, AbstractHotStuffRound.seqHonest,
          EnumeratedNetwork.honestNodes]
    · intro i h1 h2
      have hi :
          i < nodes.length := by simpa [SpecLibrary.seqMatch, hlen] using h1
      have := hsat i hi
      rw [getElem!_pos sends i (by omega)] at this
      simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen,
        Fin.getElem_fin, this, seqHonest_eq_gen]
      rw [getElem!_pos nodes i hi]
      cases nodes[i] <;> simp
  obtain ⟨id0, hid0, hh⟩ := (Partition.count1 _).1 hpos
  have hid0' : id0 < nodes.length := by
    simpa [AbstractHotStuffRound.seqHonest,
        EnumeratedNetwork.honestNodes] using hid0
  have hn0 : nodes[id0]!.isSome := by
    simp only [seqHonest_eq_gen, Dafny.Seq.getElem_gen, Fin.getElem_fin] at hh
    rw [getElem!_pos nodes id0 hid0']; exact hh
  have hs0 : sends[id0]! =
      some v := by rw [hsat id0 hid0']; simp only [hn0, ↓reduceIte]
  set hm := SpecLibrary.honestMajorities
    (Partition.count (AbstractHotStuffRound.seqHonest nodes)) sends with hhm
  have hmlen : hm.length =
      nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
  have hm0 : hm[id0]! = true := by
    apply honestMajorities_pack _ _ id0 (by omega) (by rw [hs0]; rfl)
    rw [hs0, hmatch]
    simp only [Quorum.majority, decide_eq_true_eq]; omega
  have hk := SeqUtil.find_le_of_getElem! hm id0 (by omega) hm0
  set k := SeqUtil.find hm with hkdef
  have hkl : k < nodes.length := by omega
  have hmk : hm[k]! = true := by
    rw [getElem!_pos hm k (by omega)]; exact (SeqUtil.find_spec hm).2 (by omega)
  have hsk := (honestMajorities_unpack _ sends k (by omega) hmk).1
  rw [hsat k hkl] at hsk
  have hnk : nodes[k]!.isSome := by
    by_contra hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hsk
  show
      (if k < nodes.length ∧ nodes[k]!.isSome then f nodes[k]!.get! else none) =
      some v
  simp only [hkl, hnk, and_self, ↓reduceIte]
  exact hall k hkl hnk

def LeaderHoldsPrepare {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
  st.nodes[leader st]!.get!.second.pp.recv.isSome

theorem laterCert_holds_precommit {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hni : NodesInvar st) (hctx : InterpretContextOkNode st)
    (hnr : ¬ SomeRetired st.nodes) (i : NodeID)
    (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome)
    (hr : st.nodes[i]!.get!.second.p.recv.isSome) :
    ∃ k, k < st.nodes.length ∧ st.nodes[k]!.isSome ∧
      st.nodes[k]!.get!.second.pp.recv.isSome := by
  obtain ⟨hps, -⟩ := (hctx i hi).2.1 hr
  obtain ⟨k, hk, hkn, hks⟩ := computePrecommitSend_isSome_node st.nodes hps
  have hkp : st.nodes[k]!.get!.second.p.send.isSome := by rw [hks]; exact hps
  exact ⟨k, hk, hkn, ((hni k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.1
    (fun hr' => hnr ⟨k, hk, hkn, hr'⟩) hkp).1⟩

theorem laterCert_holds_commit {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hctx : InterpretContextOkNode st)
    (hnr : ¬ SomeRetired st.nodes) (i : NodeID)
    (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome)
    (hr : st.nodes[i]!.get!.second.c.recv.isSome) :
    ∃ k, k < st.nodes.length ∧ st.nodes[k]!.isSome ∧
      st.nodes[k]!.get!.second.p.recv.isSome := by
  obtain ⟨hcs, -⟩ := (hctx i hi).2.2.1 hr
  obtain ⟨k, hk, hkn, hks⟩ := computeCommitSend_isSome_node st.nodes hcs
  have hkc : st.nodes[k]!.get!.second.c.send.isSome := by rw [hks]; exact hcs
  exact ⟨k, hk, hkn, ((hctx k ⟨hk, hkn⟩).2.2.2.2.2.1
    (fun hr' => hnr ⟨k, hk, hkn, hr'⟩) hkc).1⟩

theorem laterCert_holds_prepare {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hni : NodesInvar st) (hctx : InterpretContextOkNode st)
    (hnr : ¬ SomeRetired st.nodes)
    (hex : ∃ i, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
      (st.nodes[i]!.get!.second.p.recv.isSome ∨
        st.nodes[i]!.get!.second.c.recv.isSome)) :
    ∃ k, k < st.nodes.length ∧ st.nodes[k]!.isSome ∧
      st.nodes[k]!.get!.second.pp.recv.isSome := by
  obtain ⟨i, hi, hin, hir | hir⟩ := hex
  · exact laterCert_holds_precommit st hni hctx hnr i ⟨hi, hin⟩ hir
  · obtain ⟨j, hj, hjn, hjr⟩ := laterCert_holds_commit st hctx hnr i ⟨hi, hin⟩ hir
    exact laterCert_holds_precommit st hni hctx hnr j ⟨hj, hjn⟩ hjr

theorem allPreprepareDelivered_unanimous {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)

    (h1 : Invar crypto codec st)
    (h2 : InterpretProtocolStableNodes st.extra.second.p.ctxok st.nodes)
    (h3 : InterpretContextOkNode st)
    (h4 : AllPreprepareDelivered st.nodes)
    (h5 : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hcert : CertAtLeaderPrepare st)
    (hnr0 : ¬ SomeRetired st.nodes) :
    let psend := computePrepareSend st.nodes
    (psend.isSome ∧ UnanimousPrepare st.nodes psend.get!) ∨
      LeaderHoldsPrepare st := by
  intro psend
  obtain ⟨hni, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := h1
  by_cases hex : ∃ i, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
      (st.nodes[i]!.get!.second.p.recv.isSome ∨
        st.nodes[i]!.get!.second.c.recv.isSome)
  · right
    obtain ⟨k, hk, hkn, hkr⟩ := laterCert_holds_prepare st hni h3 hnr0 hex
    exact hcert k ⟨hk, hkn, hkr⟩
  left
  have hpos :
      Partition.count (AbstractHotStuffRound.seqHonest st.nodes) > 0 := by
    exact hsm
  have hlok : LeaderOkC st := by
    refine ⟨h5.1, h5.2, fun hr => ?_⟩
    have := ((hni _ h5).2.2.2.1
        (by unfold RetiredAt; exact Or.inl (by simpa using hr))).1
    have h4' := h4 _ h5
    simp_all
  have hsend : st.extra.first.send.isSome :=
    (hni _ h5).2.2.2.2.1 ⟨h4 _ h5, hlok⟩
  have hall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.pp.send = some st.extra.first.send.get!.1 := by
    intro i hi hn
    have hr := h4 i ⟨hi, hn⟩
    have hpn : st.nodes[i]!.get!.second.p.recv.isNone := by
      cases hx : st.nodes[i]!.get!.second.p.recv
      · rfl
      · exact (hex ⟨i, hi, hn, Or.inl (by rw [hx]; rfl)⟩).elim
    have hcn : st.nodes[i]!.get!.second.c.recv.isNone := by
      cases hx : st.nodes[i]!.get!.second.c.recv
      · rfl
      · exact (hex ⟨i, hi, hn, Or.inr (by rw [hx]; rfl)⟩).elim
    rw [(h2 i ⟨hi, hn⟩).1 hpn hcn hr, (h3 i ⟨hi, hn⟩).1 ⟨hsend, hr⟩]
  have hps : psend = some st.extra.first.send.get!.1 :=
    computeSendBy_unanimous (·.second.pp.send) st.nodes _ hall hpos
  rw [hps]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [hall i hi.1 hi.2]
  exact ⟨rfl, rfl⟩

theorem leaderHonest_state2 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) :
    AbstractRelayedVote.LeaderHonest
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) := by
  obtain ⟨-, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes2
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  refine ⟨(AbstractProtocol3.nodes2
    (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!, ?_⟩
  show HonestNode
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes))
    (AbstractRelayedVote.leaderOf st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length)
        _
  rw [hld, honestNode_iff_get!]
  refine ⟨by rw [hlen]; exact hL.1, ?_, rfl⟩
  rw [getElem!_nodes2, getElem!_sumNodes2]
  cases hx : st.nodes[leader st]! with
  | none => rw [hx] at hL; exact absurd hL.2 (by simp)
  | some _ => rfl

theorem leaderHonest_state3 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) :
    AbstractRelayedVote.LeaderHonest
      (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) := by
  obtain ⟨-, -, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes3
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  refine ⟨(AbstractProtocol3.nodes3
    (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!, ?_⟩
  show HonestNode
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))
    (AbstractRelayedVote.leaderOf st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length)
        _
  rw [hld, honestNode_iff_get!]
  refine ⟨by rw [hlen]; exact hL.1, ?_, rfl⟩
  rw [getElem!_nodes3, getElem!_sumNodes2]
  cases hx : st.nodes[leader st]! with
  | none => rw [hx] at hL; exact absurd hL.2 (by simp)
  | some _ => rfl

theorem unanimousSend_p_of_all (nodes : List (Option Node))
    (v : ProtocolDefinitions.ViewValue)
    (hall : ∀ i, i < nodes.length → nodes[i]!.isSome →
      nodes[i]!.get!.second.p.send = some v) :
    AbstractRelayedVote.UnanimousSend
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)) (some v) := by
  intro id node hn
  obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hn
  subst e
  have hl0 : id < nodes.length := by
    simpa [AbstractProtocol3.nodes2, Dafny.Seq.gen] using hl
  rw [getElem!_nodes2, getElem!_sumNodes2] at hs ⊢
  have hs0 : nodes[id]!.isSome := by
    cases hx : nodes[id]! with
    | none => rw [hx] at hs; simp at hs
    | some _ => rfl
  have := hall id hl0 hs0
  cases hx : nodes[id]! with
  | none => rw [hx] at hs0; simp at hs0
  | some n => rw [hx] at this; simpa using this

theorem unanimousSend_c_of_all (nodes : List (Option Node))
    (v : ProtocolDefinitions.ViewValue)
    (hall : ∀ i, i < nodes.length → nodes[i]!.isSome →
      nodes[i]!.get!.second.c.send = some v) :
    AbstractRelayedVote.UnanimousSend
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes)) (some v) := by
  intro id node hn
  obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hn
  subst e
  have hl0 : id < nodes.length := by
    simpa [AbstractProtocol3.nodes3, Dafny.Seq.gen] using hl
  rw [getElem!_nodes3, getElem!_sumNodes2] at hs ⊢
  have hs0 : nodes[id]!.isSome := by
    cases hx : nodes[id]! with
    | none => rw [hx] at hs; simp at hs
    | some _ => rfl
  have := hall id hl0 hs0
  cases hx : nodes[id]! with
  | none => rw [hx] at hs0; simp at hs0
  | some n => rw [hx] at this; simpa using this

theorem leaderHolds_p_of {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
      st.nodes[leader st]!.get!.second.p.recv.isSome)
    (hvp : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.p.vproof.isSome) :
    AbstractRelayedVote.LeaderHolds st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)) := by
  obtain ⟨-, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes2
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  refine ⟨⟨(AbstractProtocol3.nodes2
    (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!, ?_, ?_⟩, ?_⟩
  · rw [hld, honestNode_iff_get!]
    refine ⟨by rw [hlen]; exact hL.1, ?_, rfl⟩
    rw [getElem!_nodes2, getElem!_sumNodes2]
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hL; exact absurd hL.2.1 (by simp)
    | some _ => rfl
  · rw [getElem!_nodes2, getElem!_sumNodes2]
    have := hL.2.2
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hL; exact absurd hL.2.1 (by simp)
    | some n => rw [hx] at this; simpa using this
  · intro id node hn
    obtain ⟨hl', hs', e⟩ := honestNode_iff_get!.1 hn
    subst e
    have hl0 : id < st.nodes.length := by rw [← hlen]; exact hl'
    rw [getElem!_nodes2, getElem!_sumNodes2] at hs' ⊢
    have hs0 : st.nodes[id]!.isSome := by
      cases hx : st.nodes[id]! with
      | none => rw [hx] at hs'; simp at hs'
      | some _ => rfl
    have := hvp id hl0 hs0
    cases hx : st.nodes[id]! with
    | none => rw [hx] at hs0; simp at hs0
    | some n => rw [hx] at this; simpa using this

theorem leaderHolds_pp_of {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
      st.nodes[leader st]!.get!.second.pp.recv.isSome)
    (hvp : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.pp.vproof.isSome) :
    AbstractRelayedVote.LeaderHolds st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)) := by
  obtain ⟨-, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes1
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  refine ⟨⟨(AbstractProtocol3.nodes1
    (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!, ?_, ?_⟩, ?_⟩
  · rw [hld, honestNode_iff_get!]
    refine ⟨by rw [hlen]; exact hL.1, ?_, rfl⟩
    rw [getElem!_nodes1, getElem!_sumNodes2]
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hL; exact absurd hL.2.1 (by simp)
    | some _ => rfl
  · rw [getElem!_nodes1, getElem!_sumNodes2]
    have := hL.2.2
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hL; exact absurd hL.2.1 (by simp)
    | some n => rw [hx] at this; simpa using this
  · intro id node hn
    obtain ⟨hl', hs', e⟩ := honestNode_iff_get!.1 hn
    subst e
    have hl0 : id < st.nodes.length := by rw [← hlen]; exact hl'
    rw [getElem!_nodes1, getElem!_sumNodes2] at hs' ⊢
    have hs0 : st.nodes[id]!.isSome := by
      cases hx : st.nodes[id]! with
      | none => rw [hx] at hs'; simp at hs'
      | some _ => rfl
    have := hvp id hl0 hs0
    cases hx : st.nodes[id]! with
    | none => rw [hx] at hs0; simp at hs0
    | some n => rw [hx] at this; simpa using this

theorem leaderHolds_c_of {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
      st.nodes[leader st]!.get!.second.c.recv.isSome)
    (hvp : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.second.c.vproof.isSome) :
    AbstractRelayedVote.LeaderHolds st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)) := by
  obtain ⟨-, -, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes3
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  refine ⟨⟨(AbstractProtocol3.nodes3
    (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!, ?_, ?_⟩, ?_⟩
  · rw [hld, honestNode_iff_get!]
    refine ⟨by rw [hlen]; exact hL.1, ?_, rfl⟩
    rw [getElem!_nodes3, getElem!_sumNodes2]
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hL; exact absurd hL.2.1 (by simp)
    | some _ => rfl
  · rw [getElem!_nodes3, getElem!_sumNodes2]
    have := hL.2.2
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hL; exact absurd hL.2.1 (by simp)
    | some n => rw [hx] at this; simpa using this
  · intro id node hn
    obtain ⟨hl', hs', e⟩ := honestNode_iff_get!.1 hn
    subst e
    have hl0 : id < st.nodes.length := by rw [← hlen]; exact hl'
    rw [getElem!_nodes3, getElem!_sumNodes2] at hs' ⊢
    have hs0 : st.nodes[id]!.isSome := by
      cases hx : st.nodes[id]! with
      | none => rw [hx] at hs'; simp at hs'
      | some _ => rfl
    have := hvp id hl0 hs0
    cases hx : st.nodes[id]! with
    | none => rw [hx] at hs0; simp at hs0
    | some n => rw [hx] at this; simpa using this

theorem unanimousSend_pp_of_all (nodes : List (Option Node))
    (v : ProtocolDefinitions.ViewValue)
    (hall : ∀ i, i < nodes.length → nodes[i]!.isSome →
      nodes[i]!.get!.second.pp.send = some v) :
    AbstractRelayedVote.UnanimousSend
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)) (some v) := by
  intro id node hn
  obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hn
  subst e
  have hl0 : id < nodes.length := by
    simpa [AbstractProtocol3.nodes1, Dafny.Seq.gen] using hl
  rw [getElem!_nodes1, getElem!_sumNodes2] at hs ⊢
  have hs0 : nodes[id]!.isSome := by
    cases hx : nodes[id]! with
    | none => rw [hx] at hs; simp at hs
    | some _ => rfl
  have := hall id hl0 hs0
  cases hx : nodes[id]! with
  | none => rw [hx] at hs0; simp at hs0
  | some n => rw [hx] at this; simpa using this

theorem readyPrepare_of_all {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (h1 : Invar crypto codec st) (hok : InterpretContextOk st)
    (hlive : InterpretProtocolStableLive st) (hnr : ¬ SomeRetired st.nodes)
    (hla : LeaderOkA st) (hrv : RecvVproof st)
    (hall : AllPreprepareDelivered st.nodes) :
    ReadyPrepare st.extra.second.pp.params st.nodes := by
  have hs : Sane st := h1
  have hni : NodesInvar st := hs.1
  have hctx : InterpretContextOkNode st := hok.2.2.2.2.1
  obtain ⟨-, -, -, -, hstab, -, -, -, hC1, -, -⟩ := hlive
  have hnret : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := fun i hi hn hr => hnr ⟨i, hi, hn, hr⟩
  rcases allPreprepareDelivered_unanimous crypto codec st h1 hstab hctx hall
      ⟨hla.1, hla.2.1⟩ hC1 hnr with ⟨hps, hu⟩ | hL
  · refine ⟨hps, Or.inl ?_⟩
    have e := Option.some_get! _ hps
    rw [← e]
    refine unanimousSend_pp_of_all st.nodes _ (fun i hi hn => ?_)
    have := hu i ⟨hi, hn⟩
    rw [← this.2]; exact (Option.some_get! _ this.1).symm
  · refine ⟨((hni _ ⟨hL.1, hL.2.1⟩).2.2.2.2.2.2.1 hL.2.2).1,
      Or.inr (leaderHolds_pp_of st hs hL ?_)⟩
    intro j hj hjn
    rw [(hni j ⟨hj, hjn⟩).1]
    by_cases hp : st.nodes[j]!.get!.second.p.recv.isSome
    · exact (hrv j ⟨hj, hjn⟩).1 hok.2.2.1 hp
    by_cases hc : st.nodes[j]!.get!.second.c.recv.isSome
    · rw [(hctx j ⟨hj, hjn⟩).2.2.2.2.2.2.2.1]; exact (hrv j ⟨hj, hjn⟩).2 hok.2.2.2.1 hc
    have hpp := (hstab j ⟨hj, hjn⟩).1 (by simpa using hp) (by simpa using hc)
      (hall j ⟨hj, hjn⟩)
    rw [← (hni j ⟨hj, hjn⟩).1]
    exact (hni j ⟨hj, hjn⟩).2.1 (hnret j hj hjn) (by rw [hpp]; rfl)

theorem readyPrecommit_of_all {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (h1 : Invar crypto codec st) (hok : InterpretContextOk st)
    (hlive : InterpretProtocolStableLive st) (hnr : ¬ SomeRetired st.nodes)
    (hrv : RecvVproof st) (hall : AllPrepareDelivered st.nodes) :
    ReadyPrecommit st.extra.second.p.params st.nodes := by
  have hs : Sane st := h1
  obtain ⟨hni, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := h1
  have hctx : InterpretContextOkNode st := hok.2.2.2.2.1
  obtain ⟨-, -, -, -, hstab, -, -, -, -, hC2, -⟩ := hlive
  have hnret : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := fun i hi hn hr => hnr ⟨i, hi, hn, hr⟩
  by_cases hex : ∃ i, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
      st.nodes[i]!.get!.second.c.recv.isSome
  · obtain ⟨i, hi, hin, hir⟩ := hex
    obtain ⟨k, hk, hkn, hkr⟩ := laterCert_holds_commit st hctx hnr i ⟨hi, hin⟩ hir
    have hL := hC2 k ⟨hk, hkn, hkr⟩
    refine ⟨((hctx k ⟨hk, hkn⟩).2.1 hkr).1, Or.inr (leaderHolds_p_of st hs hL ?_)⟩
    intro j hj hjn
    by_cases hc : st.nodes[j]!.get!.second.c.recv.isSome
    · rw [(hctx j ⟨hj, hjn⟩).2.2.2.2.2.2.2.1]; exact (hrv j ⟨hj, hjn⟩).2 hok.2.2.2.1 hc
    · have hps := (hstab j ⟨hj, hjn⟩).2.1 (by simpa using hc) (hall j ⟨hj, hjn⟩)
      exact (hni j ⟨hj, hjn⟩).2.2.1 (hnret j hj hjn) (by rw [hps]; rfl)
  · have hv : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
        st.nodes[i]!.get!.second.p.send =
          some (computePrepareSend st.nodes).get! := by
      intro i hi hn
      have hc' : st.nodes[i]!.get!.second.c.recv.isNone := by
        cases hx : st.nodes[i]!.get!.second.c.recv
        · rfl
        · exact (hex ⟨i, hi, hn, by rw [hx]; rfl⟩).elim
      have hr := hall i ⟨hi, hn⟩
      rw [(hstab i ⟨hi, hn⟩).2.1 hc' hr, ((hni i ⟨hi, hn⟩).2.2.2.2.2.2.1 hr).2]
    have hcv : computePrecommitSend st.nodes =
        some (computePrepareSend st.nodes).get! := by
      rw [computePrecommitSend_by]
      exact computeSendBy_unanimous (·.second.p.send) st.nodes _ hv hsm
    refine ⟨by rw [hcv]; rfl, Or.inl ?_⟩
    rw [hcv]; exact unanimousSend_p_of_all st.nodes _ hv

theorem readyCommit_of_all {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (h1 : Invar crypto codec st) (hok : InterpretContextOk st)
    (hlive : InterpretProtocolStableLive st) (hnr : ¬ SomeRetired st.nodes)
    (hrv : RecvVproof st) (hall : AllPrecommitDelivered st.nodes) :
    ReadyCommit st.extra.second.c.params st.nodes := by
  have hs : Sane st := h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := h1
  have hctx : InterpretContextOkNode st := hok.2.2.2.2.1
  have hpcok : st.extra.second.p.ctxok = true := hok.2.2.1
  obtain ⟨-, -, -, -, hstab, -, -, -, -, -, hC3⟩ := hlive
  have hnret : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := fun i hi hn hr => hnr ⟨i, hi, hn, hr⟩
  by_cases hex : ∃ i, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
      st.nodes[i]!.get!.second.c.recv.isSome
  · obtain ⟨i, hi, hin, hir⟩ := hex
    have hL := hC3 i ⟨hi, hin, hir⟩
    refine ⟨((hctx i ⟨hi, hin⟩).2.2.1 hir).1,
      Or.inr (leaderHolds_c_of st hs hL ?_)⟩
    intro j hj hjn
    by_cases hc : st.nodes[j]!.get!.second.c.recv.isSome
    · exact (hrv j ⟨hj, hjn⟩).2 hok.2.2.2.1 hc
    · have hcs := (hstab j ⟨hj, hjn⟩).2.2 hpcok (by simpa using hc)
        (hall j ⟨hj, hjn⟩)
      exact (hctx j ⟨hj, hjn⟩).2.2.2.2.1 (hnret j hj hjn) (by rw [hcs]; rfl)
  · have hv : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
        st.nodes[i]!.get!.second.c.send =
          some (computePrecommitSend st.nodes).get! := by
      intro i hi hn
      have hc' : st.nodes[i]!.get!.second.c.recv.isNone := by
        cases hx : st.nodes[i]!.get!.second.c.recv
        · rfl
        · exact (hex ⟨i, hi, hn, by rw [hx]; rfl⟩).elim
      have hr := hall i ⟨hi, hn⟩
      rw [(hstab i ⟨hi, hn⟩).2.2 hpcok hc' hr, ((hctx i ⟨hi, hn⟩).2.1 hr).2]
    have hcv : computeCommitSend st.nodes =
        some (computePrecommitSend st.nodes).get! := by
      rw [computeCommitSend_by]
      exact computeSendBy_unanimous (·.second.c.send) st.nodes _ hv hsm
    refine ⟨by rw [hcv]; rfl, Or.inl ?_⟩
    rw [hcv]; exact unanimousSend_c_of_all st.nodes _ hv

def NoCommitCert (nodes : List (Option Node)) : Prop :=
  ∀ i, i < nodes.length ∧ nodes[i]!.isSome →
    nodes[i]!.get!.second.c.recv.isNone

theorem nextPrecommitDeadline_some {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 :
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

    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match tr.base with
      | .local_ _ ctx _ => ¬ ctx.stopped () | .global _ => True)
    (h5 : InterpretContextOk st)
    (h6 : InterpretProtocolStable st)

    (h7 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True)

    (h8 :
      let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
      let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
      let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True)
    (hnc : NoCommitCert st.nodes) :

    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    st'.extra.second.p.pstable ∧
    InterpretProtocolStableNodes st'.extra.second.p.ctxok st'.nodes ∧
    LeaderOkA st' ∧
    AllPrepareDelivered st'.nodes ∧
    ¬ AllPrecommitDelivered st'.nodes
    →
    st'.extra.second.p.deadline.isSome := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' hpre
  obtain ⟨hps', hstab', hla', hpd', hncd'⟩ := hpre
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h3; exact h3.elim
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
    have := h7; rw [hb] at this; exact this
  have hto : ¬ c.stopped () := by have := h4; rw [hb] at this; exact this
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hinv := h1
  have hs : Sane st := h1
  obtain ⟨hni, -, -, -, hpctx, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := h1
  have hok := h5
  obtain ⟨-, -, hpcctx, hcctx, hnode, hdl⟩ := h5
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr (some q)
    hinv hlatch h2
  have hok' :=
    reachable_context_ok_next_aux pcall0 crypto cparams codec st tr (some q)
    hinv hlatch hok h2
    (by rw [hb]; have := h8; rw [hb] at this; exact fun _ => this)
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hlen' : st'.nodes.length = st.nodes.length := by rw [hN]; exact hlenN
  have hvalid : ∀ i, (i < st'.nodes.length ∧ st'.nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen', hN, nextNodes_isSome]
  have hnrs : ¬ RetiringStep st tr := by
    intro hr
    have hp := hpd' d ((hvalid d).mpr hd)
    have e :=
        ((nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs hlatch
        hb hd).1 hr).2.2.1
    have h0 : st'.nodes[d]!.get!.second.pp.recv = none := by rw [hN, e]
    rw [h0] at hp; exact absurd hp (by simp)
  have hnret : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := by
    intro i hi hr
    have hi'' := (hvalid i).mpr hi
    have hr' : RetiredAt st'.nodes[i]!.get! := by
      rw [hN]; exact (F i hi).2.2.2.1 hr
    have := ((hinv'.1 i hi'').2.2.2.1 hr').2.2
    have h' := hpd' i hi''
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at h'; simp at h'
  obtain ⟨-, -, -, -, -, hL⟩ :=
    leader_next pcall crypto codec ctx0 st tr (some q)
  have hla : LeaderOkA st := by
    obtain ⟨a1, a2, a3⟩ := hla'
    rw [hL] at a1 a2 a3
    have hh := (hvalid (leader st)).mp ⟨a1, a2⟩
    exact ⟨hh.1, hh.2, hnret _ hh⟩
  have hlive : InterpretProtocolStableLive st := by
    rcases h6 with ⟨i, hi1, hi2, hi3⟩ | h6 | h6
    · exact absurd hi3 (hnret i ⟨hi1, hi2⟩)
    · exact absurd hla h6
    · exact h6
  obtain ⟨-, -, -, -, hstab, -, hL2, hL3, -⟩ := hlive
  have hcok' : st'.extra.second.p.ctxok = true := hok'.2.2.1
  obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  obtain ⟨-, hvp, hvpc⟩ := concrete_validContext pcall0 crypto cparams codec st
    tr q (EnumeratedNetwork.transitionEvent crypto tr.base)
        (by rw [hb]; trivial) h8 hinv
  simp only [hb] at hvp hvpc
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hpctx hlatch h2 hb
  have hcs2 := hcs.1
  have hcs3 := hcs.2.1 hvp
  rw [pNodeAt_local st tr d c l hb hd] at hcs2
  rw [pcNodeAt_local st tr d c l hb hd] at hcs3
  have hEc :=
    congrArg (fun x => JoinProgram3.X3.p (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd)
  rw [← hE] at hEc
  dsimp only at hEc
  rw [← hN] at hEc
  show st'.extra.second.p.deadline.isSome
  rw [hEc] at hps' hcok' ⊢
  have hsend' : ∀ v, (∀ i, i < st'.nodes.length → st'.nodes[i]!.isSome →
      st'.nodes[i]!.get!.second.p.send = some v) →
      (if ReadyPrecommit st.extra.second.p.params st'.nodes
        then computePrecommitSend st'.nodes else none).isSome := by
    intro v hall
    have hpos : Partition.count (AbstractHotStuffRound.seqHonest st'.nodes) >
        0 := by
      rw [show AbstractHotStuffRound.seqHonest st'.nodes =
        AbstractHotStuffRound.seqHonest st.nodes from
          seqHonest_next pcall crypto codec ctx0 st tr (some q)]
      exact hsm
    have hcv : computePrecommitSend st'.nodes = some v := by
      rw [computePrecommitSend_by]
      exact computeSendBy_unanimous (·.second.p.send) st'.nodes v hall hpos
    have hu :
        UnanimousPrecommit st'.nodes (computePrecommitSend st'.nodes).get! := by
      intro i hi
      rw [hall i hi.1 hi.2, hcv]
      exact ⟨rfl, rfl⟩
    rw [if_pos ⟨by rw [hcv]; rfl, Or.inl (by rw [hcv]; exact unanimousSend_p_of_all st'.nodes v hall)⟩, hcv]; rfl
  have hdel : decide (AllPrecommitDelivered st'.nodes) =
      false := by simpa using hncd'
  have hgoal1 := hsend' (computePrepareSend st.nodes).get! (by
    intro i hi hn
    have hi' := (hvalid i).mp ⟨hi, hn⟩
    have hpr' := hpd' i ⟨hi, hn⟩
    have hold : st.nodes[i]!.get!.second.pp.recv.isSome →
        st.nodes[i]!.get!.second.p.send =
          some (computePrepareSend st.nodes).get! := by
      intro hr
      rw [(hstab i hi').2.1 (hnc i hi') hr, ← ((hni i hi').2.2.2.2.2.2.1 hr).2]
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        i with he | ⟨c', l', hb', -, -, he⟩
    · rw [hN, he] at hpr' ⊢
      exact hold hpr'
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨hdi, -, -⟩ := hb'
      subst d
      rw [hN, he] at hpr' ⊢
      simp only [Option.get!_some] at hpr' ⊢
      by_cases hr : st.nodes[i]!.get!.second.pp.recv.isSome
      · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk3
            (by rw [hold hr]; rfl)]
        exact hold hr
      · have hr0 : st.nodes[i]!.get!.second.pp.recv = none := by
          simpa using hr
        obtain ⟨msg, sigs, he', hacc⟩ :=
          prepare_receive_fresh_dest pcall0 crypto codec ctx0 st tr q
          i c l hb hpctx hk2 hnr2 hcs2 hr0 hpr'
        have hc0 : st.nodes[i]!.get!.second.p.send = none := by
          cases hcx : st.nodes[i]!.get!.second.p.send with
          | none => rfl
          | some _ =>
            have := ((hni i hi').2.2.2.2.2.2.2.2.1 (hnret i hi')
                (by rw [hcx]; rfl)).1
            rw [hr0] at this; exact absurd this (by simp)
        exact precommit_send_dest pcall0 crypto codec ctx0 st tr q i c l
          hb hpctx hk3 hnr3
          (fun h' => hnret i hi' (Or.inr (Or.inl h'))) hd hq1 hq2
          msg sigs he' hacc hto hc0
    )
  have hlh := decide_eq_true (leaderHonest_state2 st hs ⟨hla.1, hla.2.1⟩)
  by_cases hR : ReadyPrecommit st.extra.second.p.params st.nodes
  · have hcd : st.extra.second.p.deadline.isSome := by
      have hncd : ¬ AllPrecommitDelivered st.nodes := by
          intro hall
          apply hncd'
          intro i hi
          have hi' := (hvalid i).mp hi
          rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
              i with he | ⟨c', l', hb', -, -, he⟩
          · rw [hN, he]; exact hall i hi'
          · rw [hN, he]
            rw [hb] at hb'; cases hb'
            exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk3 hnr3 hpcctx
                hcs3 (hall _ hi')
      exact hL2 ⟨hR, hncd⟩
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr3) hpcctx hcok' hps' hgoal1 hdel ?_
    left; rw [if_pos hR]; exact ⟨hR.1, hcd⟩
  · refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr3) hpcctx hcok' hps' hgoal1 hdel ?_
    right; rw [if_neg hR]; exact ⟨rfl, hlh⟩

theorem nextCommitDeadline_some {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 :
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

    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match tr.base with
      | .local_ _ ctx _ => ¬ ctx.stopped () | .global _ => True)
    (h5 : InterpretContextOk st)
    (h6 : InterpretProtocolStable st)

    (h7 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True)

    (h8 :
      let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
      let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
      let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True)
    (hnc : NoCommitCert st.nodes) :

    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    st'.extra.second.c.pstable ∧
    InterpretProtocolStableNodes st'.extra.second.p.ctxok st'.nodes ∧
    LeaderOkA st' ∧
    AllPrecommitDelivered st'.nodes ∧
    ¬ AllCommitDelivered st'.nodes
    →
    st'.extra.second.c.deadline.isSome := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' hpre
  obtain ⟨hps', hstab', hla', hpd', hncd'⟩ := hpre
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h3; exact h3.elim
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
    have := h7; rw [hb] at this; exact this
  have hto : ¬ c.stopped () := by have := h4; rw [hb] at this; exact this
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hinv := h1
  have hs : Sane st := h1
  obtain ⟨hni, -, -, -, hpctx, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := h1
  have hok := h5
  obtain ⟨-, -, hpcctx, hcctx, hnode, hdl⟩ := h5
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr (some q)
    hinv hlatch h2
  have hok' :=
    reachable_context_ok_next_aux pcall0 crypto cparams codec st tr (some q)
    hinv hlatch hok h2
    (by rw [hb]; have := h8; rw [hb] at this; exact fun _ => this)
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hlen' : st'.nodes.length = st.nodes.length := by rw [hN]; exact hlenN
  have hvalid : ∀ i, (i < st'.nodes.length ∧ st'.nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen', hN, nextNodes_isSome]
  have hnrs : ¬ RetiringStep st tr := by
    intro hr
    have hp := hpd' d ((hvalid d).mpr hd)
    have e :=
        ((nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs hlatch
        hb hd).1 hr).2.2.2.1
    have h0 : st'.nodes[d]!.get!.second.p.recv = none := by rw [hN, e]
    rw [h0] at hp; exact absurd hp (by simp)
  have hnret : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := by
    intro i hi hr
    have hi'' := (hvalid i).mpr hi
    have hr' : RetiredAt st'.nodes[i]!.get! := by
      rw [hN]; exact (F i hi).2.2.2.1 hr
    have := ((hok'.2.2.2.2.1 i hi'').2.2.2.1 hr').1
    have h' := hpd' i hi''
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at h'; simp at h'
  obtain ⟨-, -, -, -, -, hL⟩ :=
    leader_next pcall crypto codec ctx0 st tr (some q)
  have hla : LeaderOkA st := by
    obtain ⟨a1, a2, a3⟩ := hla'
    rw [hL] at a1 a2 a3
    have hh := (hvalid (leader st)).mp ⟨a1, a2⟩
    exact ⟨hh.1, hh.2, hnret _ hh⟩
  have hlive : InterpretProtocolStableLive st := by
    rcases h6 with ⟨i, hi1, hi2, hi3⟩ | h6 | h6
    · exact absurd hi3 (hnret i ⟨hi1, hi2⟩)
    · exact absurd hla h6
    · exact h6
  obtain ⟨-, -, -, -, hstab, -, hL2, hL3, -⟩ := hlive
  have hcok' : st'.extra.second.c.ctxok = true := hok'.2.2.2.1
  obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  obtain ⟨-, hvp, hvpc⟩ := concrete_validContext pcall0 crypto cparams codec st
    tr q (EnumeratedNetwork.transitionEvent crypto tr.base)
        (by rw [hb]; trivial) h8 hinv
  simp only [hb] at hvp hvpc
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hpctx hlatch h2 hb
  have hcs3 := hcs.2.1 hvp
  have hcs4 := hcs.2.2 hpcctx hvpc
  rw [pcNodeAt_local st tr d c l hb hd] at hcs3
  rw [cNodeAt_local st tr d c l hb hd] at hcs4
  have hEc :=
    congrArg (fun x => JoinProgram3.X3.c (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd)
  rw [← hE] at hEc
  dsimp only at hEc
  rw [← hN] at hEc
  show st'.extra.second.c.deadline.isSome
  rw [hEc] at hps' hcok' ⊢
  have hsend' : ∀ v, (∀ i, i < st'.nodes.length → st'.nodes[i]!.isSome →
      st'.nodes[i]!.get!.second.c.send = some v) →
      (if ReadyCommit st.extra.second.c.params st'.nodes
        then computeCommitSend st'.nodes else none).isSome := by
    intro v hall
    have hpos : Partition.count (AbstractHotStuffRound.seqHonest st'.nodes) >
        0 := by
      rw [show AbstractHotStuffRound.seqHonest st'.nodes =
        AbstractHotStuffRound.seqHonest st.nodes from
          seqHonest_next pcall crypto codec ctx0 st tr (some q)]
      exact hsm
    have hcv : computeCommitSend st'.nodes = some v := by
      rw [computeCommitSend_by]
      exact computeSendBy_unanimous (·.second.c.send) st'.nodes v hall hpos
    have hu : UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get! := by
      intro i hi
      rw [hall i hi.1 hi.2, hcv]
      exact ⟨rfl, rfl⟩
    rw [if_pos ⟨by rw [hcv]; rfl, Or.inl (by rw [hcv]; exact unanimousSend_c_of_all st'.nodes v hall)⟩, hcv]; rfl
  have hdel : decide (AllCommitDelivered st'.nodes) =
      false := by simpa using hncd'
  have hgoal1 := hsend' (computePrecommitSend st.nodes).get! (by
    intro i hi hn
    have hi' := (hvalid i).mp ⟨hi, hn⟩
    have hpr' := hpd' i ⟨hi, hn⟩
    have hold : st.nodes[i]!.get!.second.p.recv.isSome →
        st.nodes[i]!.get!.second.c.send =
          some (computePrecommitSend st.nodes).get! := by
      intro hr
      rw [(hstab i hi').2.2 hpcctx (hnc i hi') hr, ← ((hnode i hi').2.1 hr).2]
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        i with he | ⟨c', l', hb', -, -, he⟩
    · rw [hN, he] at hpr' ⊢
      exact hold hpr'
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨hdi, -, -⟩ := hb'
      subst d
      rw [hN, he] at hpr' ⊢
      simp only [Option.get!_some] at hpr' ⊢
      by_cases hr : st.nodes[i]!.get!.second.p.recv.isSome
      · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk4
            (by rw [hold hr]; rfl)]
        exact hold hr
      · have hr0 : st.nodes[i]!.get!.second.p.recv = none := by simpa using hr
        obtain ⟨msg, sigs, he', hacc⟩ :=
          precommit_receive_fresh_dest pcall0 crypto codec ctx0 st tr q
          i c l hb hpcctx hk3 hnr3 hcs3 hr0 hpr'
        have hc0 : st.nodes[i]!.get!.second.c.send = none := by
          cases hcx : st.nodes[i]!.get!.second.c.send with
          | none => rfl
          | some _ =>
            have := ((hnode i hi').2.2.2.2.2.1 (hnret i hi')
                (by rw [hcx]; rfl)).1
            rw [hr0] at this; exact absurd this (by simp)
        exact commit_send_dest pcall0 crypto codec ctx0 st tr q i c l
          hb hpcctx hk4 hnr4
          (fun h' => hnret i hi' (Or.inr (Or.inr (Or.inl h')))) hd hq1 hq3
          msg sigs he' hacc hto hc0
    )
  have hlh := decide_eq_true (leaderHonest_state3 st hs ⟨hla.1, hla.2.1⟩)
  by_cases hR : ReadyCommit st.extra.second.c.params st.nodes
  · have hcd : st.extra.second.c.deadline.isSome := by
      have hncd : ¬ AllCommitDelivered st.nodes := by
          intro hall
          apply hncd'
          intro i hi
          have hi' := (hvalid i).mp hi
          rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
              i with he | ⟨c', l', hb', -, -, he⟩
          · rw [hN, he]; exact hall i hi'
          · rw [hN, he]
            rw [hb] at hb'; cases hb'
            exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk4 hnr4 hcctx
                hcs4 (hall _ hi')
      exact hL3 ⟨hR, hncd⟩
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr4) hcctx hcok' hps' hgoal1 hdel ?_
    left; rw [if_pos hR]; exact ⟨hR.1, hcd⟩
  · refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr4) hcctx hcok' hps' hgoal1 hdel ?_
    right; rw [if_neg hR]; exact ⟨rfl, hlh⟩

theorem certAtLeaderPrepare_of_stable {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4) (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hsc : AbstractRelayedVote.StableCertAtLeader
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)))
    (hps : st.extra.second.pp.pstable = true) : CertAtLeaderPrepare st := by
  have hca : AbstractRelayedVote.CertAtLeader st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)) :=
    hsc hps
  obtain ⟨-, -, -, -, -, hv, -, -, hl, -, -, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes1
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  have hget : ∀ j : Nat, (AbstractProtocol3.nodes1
      (AbstractProtocol2Sum.nodes2 st.nodes))[j]! =
      Option.map (fun n : Node => n.second.pp) st.nodes[j]! := by
    intro j; rw [getElem!_nodes1, getElem!_sumNodes2]; cases st.nodes[j]! <;> rfl
  have hon : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      HonestNode (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))
        j (AbstractProtocol3.nodes1
          (AbstractProtocol2Sum.nodes2 st.nodes))[j]!.get! := by
    intro j hj hn
    rw [honestNode_iff_get!]
    refine ⟨by rw [hlen]; exact hj, ?_, rfl⟩
    rw [hget]; cases hx : st.nodes[j]! with
    | none => rw [hx] at hn; exact absurd hn (by simp)
    | some _ => rfl
  intro i ⟨hi, hn, hr⟩
  refine ⟨hL.1, hL.2, ?_⟩
  have key := hca _ (by rw [hld]; exact hon _ hL.1 hL.2) i _ (hon i hi hn)
    (by rw [hget]; cases hx : st.nodes[i]! with
        | none => rw [hx] at hn; exact absurd hn (by simp)
        | some _ => rw [hx] at hr; simpa using hr)
  rw [hget] at key
  cases hx : st.nodes[leader st]! with
  | none => rw [hx] at hL; exact absurd hL.2 (by simp)
  | some _ => rw [hx] at key; simpa using key

theorem certAtLeaderPrecommit_of_stable {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4) (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hsc : AbstractRelayedVote.StableCertAtLeader
      (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)))
    (hps : st.extra.second.p.pstable = true) : CertAtLeaderPrecommit st := by
  have hca : AbstractRelayedVote.CertAtLeader st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)) :=
    hsc hps
  obtain ⟨-, -, -, -, -, -, hv, -, -, hl, -, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes2
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  have hget : ∀ j : Nat, (AbstractProtocol3.nodes2
      (AbstractProtocol2Sum.nodes2 st.nodes))[j]! =
      Option.map (fun n : Node => n.second.p) st.nodes[j]! := by
    intro j; rw [getElem!_nodes2, getElem!_sumNodes2]; cases st.nodes[j]! <;> rfl
  have hon : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      HonestNode (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes))
        j (AbstractProtocol3.nodes2
          (AbstractProtocol2Sum.nodes2 st.nodes))[j]!.get! := by
    intro j hj hn
    rw [honestNode_iff_get!]
    refine ⟨by rw [hlen]; exact hj, ?_, rfl⟩
    rw [hget]; cases hx : st.nodes[j]! with
    | none => rw [hx] at hn; exact absurd hn (by simp)
    | some _ => rfl
  intro i ⟨hi, hn, hr⟩
  refine ⟨hL.1, hL.2, ?_⟩
  have key := hca _ (by rw [hld]; exact hon _ hL.1 hL.2) i _ (hon i hi hn)
    (by rw [hget]; cases hx : st.nodes[i]! with
        | none => rw [hx] at hn; exact absurd hn (by simp)
        | some _ => rw [hx] at hr; simpa using hr)
  rw [hget] at key
  cases hx : st.nodes[leader st]! with
  | none => rw [hx] at hL; exact absurd hL.2 (by simp)
  | some _ => rw [hx] at key; simpa using key

theorem certAtLeaderCommit_of_stable {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4) (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hsc : AbstractRelayedVote.StableCertAtLeader
      (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)))
    (hps : st.extra.second.c.pstable = true) : CertAtLeaderCommit st := by
  have hca : AbstractRelayedVote.CertAtLeader st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)) :=
    hsc hps
  obtain ⟨-, -, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes3
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  have hget : ∀ j : Nat, (AbstractProtocol3.nodes3
      (AbstractProtocol2Sum.nodes2 st.nodes))[j]! =
      Option.map (fun n : Node => n.second.c) st.nodes[j]! := by
    intro j; rw [getElem!_nodes3, getElem!_sumNodes2]; cases st.nodes[j]! <;> rfl
  have hon : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      HonestNode (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))
        j (AbstractProtocol3.nodes3
          (AbstractProtocol2Sum.nodes2 st.nodes))[j]!.get! := by
    intro j hj hn
    rw [honestNode_iff_get!]
    refine ⟨by rw [hlen]; exact hj, ?_, rfl⟩
    rw [hget]; cases hx : st.nodes[j]! with
    | none => rw [hx] at hn; exact absurd hn (by simp)
    | some _ => rfl
  intro i ⟨hi, hn, hr⟩
  refine ⟨hL.1, hL.2, ?_⟩
  have key := hca _ (by rw [hld]; exact hon _ hL.1 hL.2) i _ (hon i hi hn)
    (by rw [hget]; cases hx : st.nodes[i]! with
        | none => rw [hx] at hn; exact absurd hn (by simp)
        | some _ => rw [hx] at hr; simpa using hr)
  rw [hget] at key
  cases hx : st.nodes[leader st]! with
  | none => rw [hx] at hL; exact absurd hL.2 (by simp)
  | some _ => rw [hx] at key; simpa using key

end HotStuffRoundRestriction
